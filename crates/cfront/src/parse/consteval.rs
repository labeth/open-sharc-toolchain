// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Constant evaluation over the typed AST (6.6): integer constant
//! expressions, arithmetic constants and address constants.

use super::Parser;
use crate::ast::*;
use crate::types::*;

/// The value of a constant expression.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum ConstVal {
    /// Integer (or null/integer pointer) value as a 64-bit pattern
    /// normalised to the expression's type.
    Int(i64),
    /// Floating value.
    Float(f64),
    /// Fixed-point raw bits.
    Fixed(i128),
    /// Address constant.
    Addr(AddrTarget, i64),
}

// TRLC-LINKS: REQ-TC-051
/// Truncates/extends `v` to integer kind `k`.
pub(crate) fn norm_int(v: i128, k: IntKind) -> i64 {
    match k {
        IntKind::Bool => (v != 0) as i64,
        _ => {
            let bits = k.bits();
            let m = v as u128 & ((1u128 << bits) - 1);
            if k.is_signed() && (m >> (bits - 1)) & 1 == 1 {
                (m as i128 - (1i128 << bits)) as i64
            } else {
                m as i64
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-051
/// Value of an `IntConst`-style pattern as i128 per signedness.
fn ival(v: i64, k: IntKind) -> i128 {
    if k.is_signed() || k == IntKind::Bool {
        v as i128
    } else if k.bits() == 64 {
        v as u64 as i128
    } else {
        (v as u64 & 0xffff_ffff) as i128
    }
}

impl Parser<'_> {
    // TRLC-LINKS: REQ-TC-051
    /// Reports signed overflow found while folding a constant.
    pub(super) fn diag_overflow(&self, loc: crate::diag::Loc) {
        self.pending_overflow.borrow_mut().push(loc);
    }

    // TRLC-LINKS: REQ-TC-051
    fn round_float(&self, v: f64, k: FloatKind) -> f64 {
        match self.target.float_bits(k) {
            32 => v as f32 as f64,
            40 => f40_bits_to_f64(f64_to_f40_bits(v)),
            _ => v,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Evaluates an integer constant expression: value and signedness of
    /// its type.
    pub(super) fn eval_int(&self, e: &Expr) -> Option<(i64, bool)> {
        let k = e.ty.int_kind()?;
        match self.eval(e)? {
            ConstVal::Int(v) => Some((v, k.is_signed())),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Evaluates a constant expression of any kind.
    pub(crate) fn eval(&self, e: &Expr) -> Option<ConstVal> {
        match &e.kind {
            ExprKind::IntConst(v) => Some(C::Int(*v)),
            ExprKind::FloatConst(v) => Some(C::Float(*v)),
            ExprKind::FixedConst(v) => Some(C::Fixed(*v)),
            ExprKind::AddrOf(lv) => self.addr_of(lv),
            _ => self.eval_op(e),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::eval`] of an operator expression.
    fn eval_op(&self, e: &Expr) -> Option<ConstVal> {
        match &e.kind {
            ExprKind::Cast(kind, inner) => self.eval_cast(*kind, inner, &e.ty),
            ExprKind::Unary(op, x) => self.eval_unary(*op, x, &e.ty),
            ExprKind::Binary(op, a, b) => self.eval_binary(*op, (a, b), &e.ty),
            ExprKind::Cond(c, a, b) => {
                if truthy(self.eval(c)?)? {
                    self.eval(a)
                } else {
                    self.eval(b)
                }
            }
            _ => self.eval_pointer_op(e),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::eval`] of pointer arithmetic and `__builtin_expect`.
    fn eval_pointer_op(&self, e: &Expr) -> Option<ConstVal> {
        match &e.kind {
            ExprKind::PtrAdd(p, i) => self.eval_ptr_add(e, p, i),
            ExprKind::PtrDiff(a, b) => {
                let sz = self.size_of(a.ty.pointee()?).unwrap_or(1).max(1) as i64;
                match (self.eval(a)?, self.eval(b)?) {
                    (C::Addr(t1, o1), C::Addr(t2, o2)) if t1 == t2 => Some(C::Int((o1 - o2) / sz)),
                    (C::Int(x), C::Int(y)) => {
                        Some(C::Int(((x as u32 as i64) - (y as u32 as i64)) / sz))
                    }
                    _ => None,
                }
            }
            ExprKind::Builtin(Builtin::Expect, args, _) => self.eval(&args[0]),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A cast of `inner` to `to`.
    fn eval_cast(&self, kind: CastKind, inner: &Expr, to: &Type) -> Option<ConstVal> {
        match kind {
            CastKind::ArrayToPointer | CastKind::FunctionToPointer => self.addr_of(inner),
            CastKind::LValueToRValue | CastKind::ToVoid => None,
            _ => {
                let v = self.eval(inner)?;
                self.convert(v, &inner.ty, to)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A unary operator of result type `ty` on `x`.
    fn eval_unary(&self, op: UnaryOp, x: &Expr, ty: &Type) -> Option<ConstVal> {
        let v = self.eval(x)?;
        match (op, v) {
            (UnaryOp::LogNot, v) => Some(C::Int(!truthy(v)? as i64)),
            (UnaryOp::Neg, v) => self.eval_neg(v, ty),
            (UnaryOp::BitNot, C::Int(i)) => Some(C::Int(norm_int(!(i as i128), ty.int_kind()?))),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `-v` of type `ty`.
    fn eval_neg(&self, v: ConstVal, ty: &Type) -> Option<ConstVal> {
        match v {
            C::Int(i) => self.eval_neg_int(i, ty),
            C::Float(f) => Some(C::Float(-f)),
            C::Fixed(b) => {
                let k = ty.fixed_kind()?;
                Some(C::Fixed((-b).clamp(k.min_bits(), k.max_bits())))
            }
            C::Addr(..) => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `-i` of integer type `ty` (the minimum of a signed type overflows and stays).
    fn eval_neg_int(&self, i: i64, ty: &Type) -> Option<ConstVal> {
        let k = ty.int_kind()?;
        if k.is_signed() && ival(i, k) == k.min() {
            self.overflow.set(true);
            return Some(C::Int(i));
        }
        Some(C::Int(norm_int(-ival(i, k), k)))
    }

    // TRLC-LINKS: REQ-TC-051
    /// `p + i` (the type of `e` is the pointer type).
    fn eval_ptr_add(&self, e: &Expr, p: &Expr, i: &Expr) -> Option<ConstVal> {
        let pv = self.eval(p)?;
        let iv = match self.eval(i)? {
            C::Int(v) => ival(v, i.ty.int_kind()?) as i64,
            _ => return None,
        };
        let sz = self.size_of(e.ty.pointee()?).unwrap_or(1) as i64;
        match pv {
            C::Addr(t, o) => Some(C::Addr(t, o + iv * sz)),
            C::Int(v) => Some(C::Int(norm_int(
                v as i128 + (iv * sz) as i128,
                IntKind::UInt,
            ))),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Address of a constant lvalue.
    fn addr_of(&self, lv: &Expr) -> Option<ConstVal> {
        match &lv.kind {
            ExprKind::Var(id) => self.symbol_addr(*id),
            ExprKind::StringLit(id) => Some(C::Addr(AddrTarget::String(*id), 0)),
            ExprKind::CompoundLit(id, None) => Some(C::Addr(AddrTarget::Symbol(*id), 0)),
            ExprKind::Member {
                base,
                offset,
                bitfield: None,
                ..
            } => self.member_addr(base, *offset),
            ExprKind::Deref(p) => self
                .eval(p)
                .filter(|v| matches!(v, C::Addr(..) | C::Int(_))),
            ExprKind::Cast(CastKind::NoOp, x) => self.addr_of(x),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The address of a static object or a function.
    fn symbol_addr(&self, id: SymbolId) -> Option<ConstVal> {
        let s = self.sym(id);
        if s.storage == Storage::Static || s.kind == SymbolKind::Function {
            Some(C::Addr(AddrTarget::Symbol(id), 0))
        } else {
            None
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The address of a (non-bit-field) member at `offset` in `base`.
    fn member_addr(&self, base: &Expr, offset: u64) -> Option<ConstVal> {
        match self.addr_of(base)? {
            C::Addr(t, o) => Some(C::Addr(t, o + offset as i64)),
            C::Int(v) => Some(C::Int(v + offset as i64)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-051, REQ-TC-1464
    /// `v` (of type `from`) converted to floating kind `k`, rounded once: an integer or
    /// fixed-point value straight from its bits (not through binary64, which rounds a 64-bit
    /// integer or an `_Accum` first).
    fn to_float(&self, v: ConstVal, from: &Type, k: FloatKind) -> Option<f64> {
        let bits = self.target.float_bits(k);
        match v {
            C::Int(i) if bits == 40 => {
                return Some(crate::fpconst::f40_of_scaled(ival(i, from.int_kind()?), 0))
            }
            C::Int(i) if bits == 32 => return Some(ival(i, from.int_kind()?) as f32 as f64),
            C::Fixed(b) if bits == 40 => {
                let scale = -(from.fixed_kind()?.fbits() as i32);
                return Some(crate::fpconst::f40_of_scaled(b, scale));
            }
            _ => {}
        }
        Some(self.round_float(float_value(v, from)?, k))
    }

    // TRLC-LINKS: REQ-TC-051
    /// Converts a constant between types.
    pub(crate) fn convert(&self, v: ConstVal, from: &Type, to: &Type) -> Option<ConstVal> {
        if to.is_void() {
            return None;
        }
        if let Some(k) = to.int_kind() {
            return convert_to_int(v, from, k);
        }
        if let TypeKind::Float(k) = to.kind {
            return self.to_float(v, from, k).map(C::Float);
        }
        if let Some(k) = to.fixed_kind() {
            return convert_to_fixed(v, from, k);
        }
        if to.is_pointer() {
            return convert_to_pointer(v);
        }
        None
    }

    // TRLC-LINKS: REQ-TC-051
    fn eval_binary(&self, op: BinOp, (a, b): (&Expr, &Expr), ty: &Type) -> Option<ConstVal> {
        if matches!(op, BinOp::LogAnd | BinOp::LogOr) {
            return self.eval_logical(op, a, b);
        }
        let x = self.eval(a)?;
        let y = self.eval(b)?;
        if op.is_comparison() {
            return compare(op, (x, y), (a, b));
        }
        match (x, y) {
            (C::Int(p), C::Int(q)) => self.int_arith(op, (p, q), (a, b, ty)),
            (C::Float(p), C::Float(q)) => self.float_arith(op, (p, q), ty),
            _ => fixed_arith(op, (x, y), (a, b, ty)),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `a && b` or `a || b` (`b` evaluated only when it decides).
    fn eval_logical(&self, op: BinOp, a: &Expr, b: &Expr) -> Option<ConstVal> {
        let x = truthy(self.eval(a)?)?;
        let r = if op == BinOp::LogAnd {
            x && truthy(self.eval(b)?)?
        } else {
            x || truthy(self.eval(b)?)?
        };
        Some(C::Int(r as i64))
    }

    // TRLC-LINKS: REQ-TC-051
    /// An integer operation of result type `ty` (signed overflow flagged).
    fn int_arith(
        &self,
        op: BinOp,
        (p, q): (i64, i64),
        (a, b, ty): (&Expr, &Expr, &Type),
    ) -> Option<ConstVal> {
        let k = ty.int_kind()?;
        let ka = a.ty.int_kind()?;
        let kb = b.ty.int_kind()?;
        let r = int_op(op, (ival(p, ka), ival(q, kb)), k.bits())?;
        // Shifting into the sign bit (`1 << 31`) is common and not flagged.
        let into_sign = op == BinOp::Shl && (0..1i128 << k.bits()).contains(&r);
        let out_of_range = r < k.min() || r > k.max();
        if k.is_signed() && !into_sign && out_of_range {
            self.overflow.set(true);
        }
        Some(C::Int(norm_int(r, k)))
    }

    // TRLC-LINKS: REQ-TC-051, REQ-TC-1463
    /// A floating operation of result type `ty`.
    fn float_arith(&self, op: BinOp, (p, q): (f64, f64), ty: &Type) -> Option<ConstVal> {
        let k = match ty.kind {
            TypeKind::Float(k) => k,
            _ => return None,
        };
        let c = arith_char(op)?;
        // The 40-bit format: the bits the SHARC computes (RND32 clear), rounded once.
        if self.target.float_bits(k) == 40 {
            return crate::fpconst::f40_op(c, p, q).map(C::Float);
        }
        Some(C::Float(self.round_float(binary64_op(c, p, q), k)))
    }
}

// TRLC-LINKS: REQ-TC-051
/// The operator character of the arithmetic `op` (`* / + -`).
fn arith_char(op: BinOp) -> Option<char> {
    match op {
        BinOp::Mul => Some('*'),
        BinOp::Div => Some('/'),
        BinOp::Add => Some('+'),
        BinOp::Sub => Some('-'),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-051
/// `p c q` in binary64 (`c` one of `* / + -`).
fn binary64_op(c: char, p: f64, q: f64) -> f64 {
    match c {
        '*' => p * q,
        '/' => p / q,
        '+' => p + q,
        _ => p - q,
    }
}

use ConstVal as C;

// TRLC-LINKS: REQ-TC-051
/// A comparison of the values `x` and `y` of `a` and `b`.
fn compare(op: BinOp, (x, y): (ConstVal, ConstVal), (a, b): (&Expr, &Expr)) -> Option<ConstVal> {
    let null_cmp = matches!((x, y), (C::Addr(..), C::Int(0)) | (C::Int(0), C::Addr(..)));
    if null_cmp && matches!(op, BinOp::Eq | BinOp::Ne) {
        return Some(C::Int((op == BinOp::Ne) as i64));
    }
    let ord = ordering((x, y), (a, b))?;
    Some(C::Int(holds(op, ord) as i64))
}

// TRLC-LINKS: REQ-TC-051
/// Whether comparison `op` holds for operands in order `ord`.
fn holds(op: BinOp, ord: std::cmp::Ordering) -> bool {
    match op {
        BinOp::Lt => ord.is_lt(),
        BinOp::Gt => ord.is_gt(),
        BinOp::Le => ord.is_le(),
        BinOp::Ge => ord.is_ge(),
        BinOp::Eq => ord.is_eq(),
        _ => ord.is_ne(),
    }
}

// TRLC-LINKS: REQ-TC-051
/// The order of the values `x` and `y` of `a` and `b` (`None`: not comparable).
fn ordering((x, y): (ConstVal, ConstVal), (a, b): (&Expr, &Expr)) -> Option<std::cmp::Ordering> {
    match (x, y) {
        (C::Int(p), C::Int(q)) => match (a.ty.int_kind(), b.ty.int_kind()) {
            (Some(ka), Some(kb)) => Some(ival(p, ka).cmp(&ival(q, kb))),
            _ => Some((p as u32).cmp(&(q as u32))),
        },
        (C::Float(p), C::Float(q)) => p.partial_cmp(&q),
        (C::Addr(t1, o1), C::Addr(t2, o2)) if t1 == t2 => Some(o1.cmp(&o2)),
        _ => fixed_ordering((x, y), (a, b)),
    }
}

// TRLC-LINKS: REQ-TC-051
/// [`ordering`] when one side is fixed-point.
fn fixed_ordering(
    (x, y): (ConstVal, ConstVal),
    (a, b): (&Expr, &Expr),
) -> Option<std::cmp::Ordering> {
    match (x, y) {
        (C::Fixed(p), C::Fixed(q)) => {
            let (fa, fb) = (a.ty.fixed_kind()?, b.ty.fixed_kind()?);
            Some((p << (64 - fa.fbits())).cmp(&(q << (64 - fb.fbits()))))
        }
        (C::Fixed(p), C::Int(q)) => {
            let fa = a.ty.fixed_kind()?;
            Some(p.cmp(&shl_sat(ival(q, b.ty.int_kind()?), fa.fbits())))
        }
        (C::Int(p), C::Fixed(q)) => {
            let fb = b.ty.fixed_kind()?;
            Some(shl_sat(ival(p, a.ty.int_kind()?), fb.fbits()).cmp(&q))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-051
/// `p op q` on integers of `bits` bits (`None`: division by zero, a shift out of range or not an
/// integer operator).
fn int_op(op: BinOp, (p, q): (i128, i128), bits: u32) -> Option<i128> {
    match op {
        BinOp::Div | BinOp::Rem if q == 0 => None,
        BinOp::Div => Some(p / q),
        BinOp::Rem => Some(p % q),
        BinOp::Shl | BinOp::Shr => int_shift(op, (p, q), bits),
        _ => int_plain(op, (p, q)),
    }
}

// TRLC-LINKS: REQ-TC-051
/// `p << q` or `p >> q` (`None` unless `0 <= q < bits`).
fn int_shift(op: BinOp, (p, q): (i128, i128), bits: u32) -> Option<i128> {
    if !(0..bits as i128).contains(&q) {
        return None;
    }
    Some(if op == BinOp::Shl { p << q } else { p >> q })
}

// TRLC-LINKS: REQ-TC-051
/// The integer operators that cannot fail.
fn int_plain(op: BinOp, (p, q): (i128, i128)) -> Option<i128> {
    match op {
        BinOp::Mul => Some(p.wrapping_mul(q)),
        BinOp::Add => Some(p + q),
        BinOp::Sub => Some(p - q),
        BinOp::BitAnd => Some(p & q),
        BinOp::BitOr => Some(p | q),
        BinOp::BitXor => Some(p ^ q),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-051
/// An operation with a fixed-point operand, of result type `ty`, saturated to its range.
fn fixed_arith(
    op: BinOp,
    (x, y): (ConstVal, ConstVal),
    (a, b, ty): (&Expr, &Expr, &Type),
) -> Option<ConstVal> {
    let r = match (x, y) {
        (C::Fixed(p), C::Fixed(q)) => fixed_fixed(op, (p, q), ty.fixed_kind()?)?,
        (C::Fixed(p), C::Int(q)) => {
            fixed_int(op, (p, ival(q, b.ty.int_kind()?)), ty.fixed_kind()?)?
        }
        (C::Int(p), C::Fixed(q)) => {
            let k = ty.fixed_kind()?;
            int_fixed(op, (ival(p, a.ty.int_kind()?), q), k)?
        }
        _ => return None,
    };
    let k = ty.fixed_kind()?;
    Some(C::Fixed(r.clamp(k.min_bits(), k.max_bits())))
}

// TRLC-LINKS: REQ-TC-051
/// Fixed `p op q`.
fn fixed_fixed(op: BinOp, (p, q): (i128, i128), k: FixedKind) -> Option<i128> {
    match op {
        BinOp::Add => Some(p + q),
        BinOp::Sub => Some(p - q),
        BinOp::Mul => Some(fx_mul(p, q, k.fbits())),
        BinOp::Div if q == 0 => None,
        BinOp::Div => Some(fx_div(p, q, k.fbits())),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-051
/// Fixed `p` op integer `q`.
fn fixed_int(op: BinOp, (p, q): (i128, i128), k: FixedKind) -> Option<i128> {
    match op {
        BinOp::Mul => Some(sat_mul(p, q)),
        BinOp::Div if q == 0 => None,
        BinOp::Div => Some(p / q),
        BinOp::Add => Some(p.saturating_add(shl_sat(q, k.fbits()))),
        BinOp::Sub => Some(p.saturating_sub(shl_sat(q, k.fbits()))),
        _ => fixed_shift(op, (p, q)),
    }
}

// TRLC-LINKS: REQ-TC-051
/// Fixed `p` shifted by integer `q`.
fn fixed_shift(op: BinOp, (p, q): (i128, i128)) -> Option<i128> {
    match op {
        BinOp::Shl => Some(shl_sat(p, q.clamp(0, 120) as u32)),
        BinOp::Shr => Some(p >> q.clamp(0, 120)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-051
/// Integer `p` op fixed `q`.
fn int_fixed(op: BinOp, (p, q): (i128, i128), k: FixedKind) -> Option<i128> {
    match op {
        BinOp::Mul => Some(sat_mul(p, q)),
        BinOp::Add => Some(shl_sat(p, k.fbits()).saturating_add(q)),
        BinOp::Sub => Some(shl_sat(p, k.fbits()).saturating_sub(q)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-051
/// `v` converted to a pointer (an integer keeps its low 32 bits).
fn convert_to_pointer(v: ConstVal) -> Option<ConstVal> {
    match v {
        C::Int(i) => Some(C::Int(i as u32 as i64)),
        C::Addr(..) => Some(v),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-051
/// `v` (of type `from`) converted to integer kind `k`.
fn convert_to_int(v: ConstVal, from: &Type, k: IntKind) -> Option<ConstVal> {
    match v {
        C::Int(i) => {
            let fv = match from.int_kind() {
                Some(fk) => ival(i, fk),
                None => i as u32 as i128, // pointer value
            };
            Some(C::Int(norm_int(fv, k)))
        }
        C::Float(f) => float_to_int(f, k),
        C::Fixed(b) => {
            let fk = from.fixed_kind()?;
            Some(fixed_to_int(b, fk, k))
        }
        C::Addr(..) => addr_to_int(v, k),
    }
}

// TRLC-LINKS: REQ-TC-051
/// Floating `f` to integer kind `k` (`None` when out of range).
fn float_to_int(f: f64, k: IntKind) -> Option<ConstVal> {
    if k == IntKind::Bool {
        return Some(C::Int((f != 0.0) as i64));
    }
    let t = f.trunc();
    if t.is_nan() || t < k.min() as f64 || t > k.max() as f64 {
        return None;
    }
    Some(C::Int(norm_int(t as i128, k)))
}

// TRLC-LINKS: REQ-TC-051
/// Fixed raw bits `b` of kind `fk` to integer kind `k`, rounding toward zero.
fn fixed_to_int(b: i128, fk: FixedKind, k: IntKind) -> ConstVal {
    if k == IntKind::Bool {
        return C::Int((b != 0) as i64);
    }
    let d = 1i128 << fk.fbits();
    C::Int(norm_int(b / d, k))
}

// TRLC-LINKS: REQ-TC-051
/// An address to integer kind `k` (only `_Bool` and kinds of at least 32 bits hold one).
fn addr_to_int(v: ConstVal, k: IntKind) -> Option<ConstVal> {
    if k == IntKind::Bool {
        Some(C::Int(1))
    } else if k.bits() >= 32 {
        Some(v)
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-051
/// The floating value of `v` (of type `from`).
fn float_value(v: ConstVal, from: &Type) -> Option<f64> {
    match v {
        C::Int(i) => Some(ival(i, from.int_kind()?) as f64),
        C::Float(f) => Some(f),
        C::Fixed(b) => Some(from.fixed_kind()?.to_f64(b)),
        C::Addr(..) => None,
    }
}

// TRLC-LINKS: REQ-TC-051
/// `v` (of type `from`) converted to fixed kind `k`, saturated.
fn convert_to_fixed(v: ConstVal, from: &Type, k: FixedKind) -> Option<ConstVal> {
    let bits = match v {
        C::Int(i) => {
            let iv = ival(i, from.int_kind()?);
            shl_sat(iv, k.fbits()).clamp(k.min_bits(), k.max_bits())
        }
        C::Float(f) => k.from_f64(f),
        C::Fixed(b) => rescale_fixed(b, from.fixed_kind()?, k),
        C::Addr(..) => return None,
    };
    Some(C::Fixed(bits))
}

// TRLC-LINKS: REQ-TC-051
/// Fixed raw bits `b` of kind `fk` rescaled to kind `k`, saturated.
fn rescale_fixed(b: i128, fk: FixedKind, k: FixedKind) -> i128 {
    let b2 = if k.fbits() >= fk.fbits() {
        b << (k.fbits() - fk.fbits())
    } else {
        b >> (fk.fbits() - k.fbits())
    };
    b2.clamp(k.min_bits(), k.max_bits())
}

// TRLC-LINKS: REQ-TC-051
fn truthy(v: ConstVal) -> Option<bool> {
    Some(match v {
        ConstVal::Int(i) => i != 0,
        ConstVal::Float(f) => f != 0.0,
        ConstVal::Fixed(b) => b != 0,
        ConstVal::Addr(..) => true,
    })
}

// TRLC-LINKS: REQ-TC-051
/// `v * 2^s`, saturating far outside every fixed-point range.
fn shl_sat(v: i128, s: u32) -> i128 {
    let lim = 1i128 << 120;
    match v.checked_mul(1i128 << s.min(126)) {
        Some(r) => r.clamp(-lim, lim),
        None if v < 0 => -lim,
        None => lim,
    }
}

// TRLC-LINKS: REQ-TC-051
fn sat_mul(a: i128, b: i128) -> i128 {
    let lim = 1i128 << 120;
    match a.checked_mul(b) {
        Some(r) => r.clamp(-lim, lim),
        None if (a < 0) != (b < 0) => -lim,
        None => lim,
    }
}

// TRLC-LINKS: REQ-TC-051
/// Fixed-point product `(a * b) >> f` without intermediate overflow
/// (operands are at most 81 bits).
fn fx_mul(a: i128, b: i128, f: u32) -> i128 {
    let neg = (a < 0) != (b < 0);
    let (x, y) = (a.unsigned_abs(), b.unsigned_abs());
    let (yh, yl) = (y >> 40, y & ((1u128 << 40) - 1));
    let t = x.saturating_mul(yh);
    let u = x.saturating_mul(yl);
    let r = if f >= 40 {
        t.saturating_add(u >> 40) >> (f - 40)
    } else {
        x.saturating_mul(y) >> f
    };
    let r = r.min(1u128 << 120) as i128;
    if neg {
        -r
    } else {
        r
    }
}

// TRLC-LINKS: REQ-TC-051
/// Fixed-point quotient `(a << f) / b` by long division (truncating).
fn fx_div(a: i128, b: i128, f: u32) -> i128 {
    let neg = (a < 0) != (b < 0);
    let (x, y) = (a.unsigned_abs(), b.unsigned_abs());
    let mut q = x / y;
    let mut r = x % y;
    for _ in 0..f {
        r <<= 1;
        q <<= 1;
        if r >= y {
            r -= y;
            q |= 1;
        }
        if q > 1u128 << 120 {
            q = 1u128 << 120;
            break;
        }
    }
    let q = q as i128;
    if neg {
        -q
    } else {
        q
    }
}
