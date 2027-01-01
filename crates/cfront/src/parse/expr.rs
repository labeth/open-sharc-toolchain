// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Expressions (6.5): parsing and typing, with all implicit conversions
//! made explicit.

use std::sync::Arc;

use super::consteval::ConstVal;
use super::decl::DeclMode;
use super::token::Tk;
use super::Parser;
use crate::ast::*;
use crate::builtins::{self, Param, Ret};
use crate::diag::Loc;
use crate::fpconst::FloatValue;
use crate::literal::{Encoding, FixedSuffix, FloatSuffix};
use crate::types::*;

/// Most operators of the binary, comma and postfix chains being parsed at once, at every
/// nesting level: with the nesting bound it bounds the depth of the expression tree, which the
/// later passes walk recursively (REQ-TC-921).
const MAX_CHAIN: u32 = 4096;

// TRLC-LINKS: REQ-TC-051
fn mkv(kind: ExprKind, ty: Type, (lvalue, loc): (bool, Loc)) -> Expr {
    Expr {
        kind,
        ty,
        lvalue,
        loc,
    }
}

// TRLC-LINKS: REQ-TC-051
/// An rvalue expression.
fn rv(kind: ExprKind, ty: Type, loc: Loc) -> Expr {
    mkv(kind, ty, (false, loc))
}

// TRLC-LINKS: REQ-TC-051
/// An lvalue expression.
fn lv(kind: ExprKind, ty: Type, loc: Loc) -> Expr {
    mkv(kind, ty, (true, loc))
}

// TRLC-LINKS: REQ-TC-051
fn int_const(v: i64, ty: Type, loc: Loc) -> Expr {
    rv(ExprKind::IntConst(v), ty, loc)
}

// TRLC-LINKS: REQ-TC-051
fn bx(e: Expr) -> Box<Expr> {
    Box::new(e)
}

impl Parser<'_> {
    // TRLC-LINKS: REQ-TC-051
    /// An `int` 0 used after errors.
    pub(super) fn error_expr(&self, loc: Loc) -> Expr {
        int_const(0, Type::int_(), loc)
    }

    // ---------------------------------------------------------------
    // Conversions
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    /// Lvalue conversion and array/function decay (6.3.2.1).
    pub(super) fn rvalue(&mut self, e: Expr) -> Expr {
        let loc = e.loc;
        match &e.ty.kind {
            TypeKind::Array(elem, _) => {
                let t = Type::ptr((**elem).clone());
                rv(ExprKind::Cast(CastKind::ArrayToPointer, bx(e)), t, loc)
            }
            TypeKind::Function(_) => {
                let t = Type::ptr(e.ty.clone());
                rv(ExprKind::Cast(CastKind::FunctionToPointer, bx(e)), t, loc)
            }
            _ if e.lvalue => {
                let t = e.ty.unqual();
                rv(ExprKind::Cast(CastKind::LValueToRValue, bx(e)), t, loc)
            }
            _ => e,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn cast_kind(&self, from: &Type, to: &Type, e: &Expr) -> CastKind {
        use TypeKind as T;
        match (&from.kind, &to.kind) {
            (_, T::Void) => CastKind::ToVoid,
            (T::Int(IntKind::Bool), T::Int(IntKind::Bool)) => CastKind::NoOp,
            (_, T::Int(IntKind::Bool)) => CastKind::ToBool,
            (T::Pointer(_), _) | (_, T::Pointer(_)) => self.pointer_cast_kind(from, to, e),
            (T::Fixed(_), _) | (_, T::Fixed(_)) => fixed_cast_kind(from, to),
            _ => self.arith_cast_kind(from, to),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::cast_kind`] from or to a pointer.
    fn pointer_cast_kind(&self, from: &Type, to: &Type, e: &Expr) -> CastKind {
        use TypeKind as T;
        match (&from.kind, &to.kind) {
            (T::Pointer(_), T::Pointer(_)) => CastKind::PtrCast,
            (T::Int(_), T::Pointer(_)) if self.is_null_const(e) => CastKind::NullToPtr,
            (T::Int(_), T::Pointer(_)) => CastKind::IntToPtr,
            (T::Pointer(_), T::Int(_)) => CastKind::PtrToInt,
            _ => CastKind::NoOp,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::cast_kind`] between integer and floating types.
    fn arith_cast_kind(&self, from: &Type, to: &Type) -> CastKind {
        use TypeKind as T;
        match (&from.kind, &to.kind) {
            (T::Int(a), T::Int(b)) if same_int_repr(*a, *b) => CastKind::NoOp,
            (T::Int(_), T::Int(_)) => CastKind::IntCast,
            (T::Int(_), T::Float(_)) => CastKind::IntToFloat,
            (T::Float(_), T::Int(_)) => CastKind::FloatToInt,
            (T::Float(a), T::Float(b)) => self.float_cast_kind(*a, *b),
            _ => CastKind::NoOp,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::cast_kind`] between floating kinds (the same representation: no-op).
    fn float_cast_kind(&self, a: FloatKind, b: FloatKind) -> CastKind {
        if a == b || self.target.float_bits(a) == self.target.float_bits(b) {
            CastKind::NoOp
        } else {
            CastKind::FloatCast
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Converts an rvalue to `ty` (no checks), folding constants.
    pub(super) fn convert_to(&mut self, e: Expr, ty: &Type) -> Expr {
        let to = ty.unqual();
        if e.ty.unqual() == to {
            return e;
        }
        let kind = self.cast_kind(&e.ty, &to, &e);
        let loc = e.loc;
        let r = rv(ExprKind::Cast(kind, bx(e)), to, loc);
        self.fold(r)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Replaces a constant arithmetic expression by its literal.
    pub(super) fn fold(&self, e: Expr) -> Expr {
        if is_literal(&e) || e.lvalue {
            return e;
        }
        if !e.ty.is_arith() || !foldable(&e) {
            return e;
        }
        self.literal_of(e)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The literal of foldable `e` (`e` itself when it does not evaluate to its kind).
    fn literal_of(&self, e: Expr) -> Expr {
        self.overflow.set(false);
        match self.eval(&e) {
            Some(ConstVal::Int(v)) if e.ty.is_integer() => {
                if self.overflow.get() {
                    self.diag_overflow(e.loc);
                }
                int_const(v, e.ty, e.loc)
            }
            Some(ConstVal::Float(v)) if e.ty.is_float() => rv(ExprKind::FloatConst(v), e.ty, e.loc),
            Some(ConstVal::Fixed(v)) if e.ty.is_fixed() => rv(ExprKind::FixedConst(v), e.ty, e.loc),
            _ => e,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Null pointer constant (6.3.2.3p3)?
    pub(super) fn is_null_const(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Cast(CastKind::PtrCast | CastKind::NullToPtr | CastKind::NoOp, inner)
                if e.ty
                    .pointee()
                    .is_some_and(|t| t.is_void() && t.quals.is_empty()) =>
            {
                self.is_null_const(inner)
            }
            _ => e.ty.is_integer() && matches!(self.eval_int(e), Some((0, _))) && !has_var(e),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Integer promotions (6.3.1.1p2), including bit-fields.
    pub(super) fn promote(&mut self, e: Expr) -> Expr {
        let Some(k) = e.ty.int_kind() else { return e };
        if let Some(t) = bitfield_width(&e).and_then(|w| bitfield_promotion(w, k)) {
            return self.convert_to(e, &Type::int(t));
        }
        if k.rank() < IntKind::Int.rank() {
            // All small types are 32 bits: unsigned ones do not fit in int.
            let t = if k == IntKind::Bool || k.is_signed() {
                IntKind::Int
            } else {
                IntKind::UInt
            };
            return self.convert_to(e, &Type::int(t));
        }
        e
    }

    // TRLC-LINKS: REQ-TC-051
    fn common_int(a: IntKind, b: IntKind) -> IntKind {
        if a == b {
            return a;
        }
        if a.is_signed() == b.is_signed() {
            return if a.rank() >= b.rank() { a } else { b };
        }
        let (s, u) = if a.is_signed() { (a, b) } else { (b, a) };
        if u.rank() >= s.rank() {
            u
        } else if s.bits() > u.bits() {
            s
        } else {
            s.to_unsigned()
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Usual arithmetic conversions (6.3.1.8) extended with the simplified
    /// fixed-point rules. Returns the converted operands and the common
    /// type. For fixed-point op integer the integer is only promoted.
    pub(super) fn usual_arith(&mut self, a: Expr, b: Expr) -> (Expr, Expr, Type) {
        if a.ty.is_float() || b.ty.is_float() {
            return self.float_common(a, b);
        }
        if a.ty.is_fixed() || b.ty.is_fixed() {
            return self.fixed_common(a, b);
        }
        let a = self.promote(a);
        let b = self.promote(b);
        let (Some(ka), Some(kb)) = (a.ty.int_kind(), b.ty.int_kind()) else {
            let t = a.ty.clone();
            return (a, b, t);
        };
        let k = Self::common_int(ka, kb);
        self.both_to(a, b, Type::int(k))
    }

    // TRLC-LINKS: REQ-TC-051
    /// Both operands converted to `t`.
    fn both_to(&mut self, a: Expr, b: Expr, t: Type) -> (Expr, Expr, Type) {
        let a = self.convert_to(a, &t);
        let b = self.convert_to(b, &t);
        (a, b, t)
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::usual_arith`] with a floating operand: the wider representation wins (`__f40`
    /// above a 32-bit `double`, below a 64-bit one); same width: the later kind.
    fn float_common(&mut self, a: Expr, b: Expr) -> (Expr, Expr, Type) {
        let float_kind = |t: &Type| match t.kind {
            TypeKind::Float(k) => Some(k),
            _ => None,
        };
        let rank = |k: Option<FloatKind>| k.map(|k| (self.target.float_bits(k), k));
        let k = rank(float_kind(&a.ty))
            .max(rank(float_kind(&b.ty)))
            .unwrap()
            .1;
        self.both_to(a, b, Type::float(k))
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::usual_arith`] with a fixed-point operand (and no floating one).
    fn fixed_common(&mut self, a: Expr, b: Expr) -> (Expr, Expr, Type) {
        match (a.ty.fixed_kind(), b.ty.fixed_kind()) {
            (Some(x), Some(y)) => {
                let mut k = if x.rank() >= y.rank() { x } else { y };
                k.sat = x.sat || y.sat;
                k.unsigned = x.unsigned && y.unsigned;
                self.both_to(a, b, Type::new(TypeKind::Fixed(k)))
            }
            (Some(x), _) => {
                let b = self.promote(b);
                (a, b, Type::new(TypeKind::Fixed(x)))
            }
            (_, y) => {
                let a = self.promote(a);
                (a, b, Type::new(TypeKind::Fixed(y.unwrap())))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Conversion as if by assignment (6.5.16.1) with constraint checks.
    /// `e` must be an rvalue.
    pub(super) fn assign_convert(&mut self, e: Expr, ty: &Type, what: &str) -> Expr {
        let to = ty.unqual();
        let loc = e.loc;
        match self.assignment_kind(&to, &e) {
            AssignKind::Same => e,
            AssignKind::Convert => self.convert_to(e, &to),
            AssignKind::Null => rv(ExprKind::Cast(CastKind::NullToPtr, bx(e)), to, loc),
            AssignKind::Pointers => {
                self.check_pointer_assign((&to, &e.ty), loc, what);
                self.convert_to(e, &to)
            }
            AssignKind::Implicit(m) => {
                self.warn(loc, format!("{what} makes {m} without a cast"));
                self.convert_to(e, &to)
            }
            AssignKind::Incompatible => self.incompatible_assign(e, to, what),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// How an rvalue `e` is assigned to type `to`.
    fn assignment_kind(&self, to: &Type, e: &Expr) -> AssignKind {
        let from = &e.ty;
        if let Some(k) = plain_assignment(to, from) {
            return k;
        }
        if to.is_pointer() {
            return self.pointer_assignment(from, e);
        }
        if to.is_integer() && from.is_pointer() {
            return AssignKind::Implicit("integer from pointer");
        }
        AssignKind::Incompatible
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::assignment_kind`] to a pointer.
    fn pointer_assignment(&self, from: &Type, e: &Expr) -> AssignKind {
        if self.is_null_const(e) {
            AssignKind::Null
        } else if from.is_pointer() {
            AssignKind::Pointers
        } else if from.is_integer() {
            AssignKind::Implicit("pointer from integer")
        } else {
            AssignKind::Incompatible
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The warnings of a pointer assigned to a pointer.
    fn check_pointer_assign(&mut self, (to, from): (&Type, &Type), loc: Loc, what: &str) {
        let tp = to.pointee().unwrap();
        let fp = from.pointee().unwrap();
        if !void_pointer_pair(tp, fp) && !self.compatible_unqual(&tp.unqual(), &fp.unqual()) {
            self.warn_pointer_targets((tp, fp), loc, what);
        } else if !tp.quals.contains(fp.quals) {
            self.warn(
                loc,
                format!("{what} discards qualifiers from pointer target type"),
            );
        }
        if native40_mismatch(tp, fp) {
            // One word of 40 bits against two words: no access through the other type is
            // right, so this is not the warning of `__pm` against `__dm`.
            self.error(
                loc,
                format!("{what} converts between a pointer to a native 40-bit object and another pointer"),
            );
        } else if distinct_spaces(tp.quals.space, fp.quals.space) {
            self.warn(
                loc,
                format!("{what} converts between pointers to different address spaces"),
            );
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The warning of incompatible pointer targets `tp` and `fp`.
    fn warn_pointer_targets(&mut self, (tp, fp): (&Type, &Type), loc: Loc, what: &str) {
        let ok_sign = matches!((tp.int_kind(), fp.int_kind()), (Some(x), Some(y)) if x.to_unsigned() == y.to_unsigned());
        if ok_sign {
            self.warn(
                loc,
                format!("pointer targets in {what} differ in signedness"),
            );
        } else {
            self.warn(loc, format!("incompatible pointer types in {what}"));
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The error of an assignment between incompatible types: `e` retyped.
    fn incompatible_assign(&mut self, e: Expr, to: Type, what: &str) -> Expr {
        let loc = e.loc;
        let ft = self.type_name_str(&e.ty);
        let tt = self.type_name_str(&to);
        self.error(
            loc,
            format!("incompatible types in {what}: '{tt}' from '{ft}'"),
        );
        rv(e.kind, to, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Renders a type for diagnostics.
    pub(super) fn type_name_str(&self, t: &Type) -> String {
        let mut q = String::new();
        if t.quals.is_const {
            q.push_str("const ");
        }
        if t.quals.is_volatile {
            q.push_str("volatile ");
        }
        match t.quals.space {
            AddrSpace::Pm => q.push_str("__pm "),
            AddrSpace::Dm => q.push_str("__dm "),
            AddrSpace::Pm40 => q.push_str("__pm40 "),
            AddrSpace::Dm40 => q.push_str("__dm40 "),
            AddrSpace::Default => {}
        }
        q + &self.type_base_name(t)
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::type_name_str`] without the qualifiers.
    fn type_base_name(&self, t: &Type) -> String {
        match &t.kind {
            TypeKind::Void => "void".to_string(),
            TypeKind::Int(k) => k.name().to_string(),
            TypeKind::Float(k) => float_name(*k).into(),
            TypeKind::Fixed(k) => k.name(),
            TypeKind::VaList => "__builtin_va_list".into(),
            TypeKind::Record(id) => self.record_name(*id),
            _ => self.derived_type_name(t),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `struct tag` or `union tag`.
    fn record_name(&self, id: RecordId) -> String {
        let r = &self.tu.records[id as usize];
        let k = if r.kind == RecordKind::Struct {
            "struct"
        } else {
            "union"
        };
        format!("{k} {}", r.tag.as_deref().unwrap_or("<anonymous>"))
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::type_base_name`] of a pointer, array or function type.
    fn derived_type_name(&self, t: &Type) -> String {
        match &t.kind {
            TypeKind::Pointer(p) => format!("{} *", self.type_name_str(p)),
            TypeKind::Array(e, Some(n)) => format!("{}[{n}]", self.type_name_str(e)),
            TypeKind::Array(e, None) => format!("{}[]", self.type_name_str(e)),
            TypeKind::Function(f) => format!("{}(...)", self.type_name_str(&f.ret)),
            _ => unreachable!("not a derived type"),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn check_scalar(&mut self, e: Expr, what: &str) -> Expr {
        let e = self.rvalue(e);
        if !e.ty.is_scalar() {
            let t = self.type_name_str(&e.ty);
            self.error(
                e.loc,
                format!("{what} requires a scalar operand, have '{t}'"),
            );
            return self.error_expr(e.loc);
        }
        e
    }

    // TRLC-LINKS: REQ-TC-051
    /// Scalar condition (rvalue, compared against zero by the lowering).
    pub(super) fn condition(&mut self, e: Expr) -> Expr {
        self.check_scalar(e, "condition")
    }

    // TRLC-LINKS: REQ-TC-051
    fn check_modifiable(&mut self, e: &Expr, what: &str) -> bool {
        let why = self
            .unassignable_value(e)
            .or_else(|| self.unassignable_type(e));
        let Some(why) = why else {
            return true;
        };
        let msg = match why {
            Unassignable::NotLvalue => format!("lvalue required as {what}"),
            Unassignable::ArrayOrFunction => {
                format!("{what}: array or function is not assignable")
            }
            Unassignable::Const => format!("{what} of read-only location"),
            Unassignable::ConstMember => {
                format!("{what} of read-only location (struct with const member)")
            }
            Unassignable::Incomplete => format!("{what} of incomplete type"),
        };
        self.error(e.loc, msg);
        false
    }

    // TRLC-LINKS: REQ-TC-051
    /// Why `e` cannot be assigned to: not an lvalue, an array or function, or const.
    fn unassignable_value(&self, e: &Expr) -> Option<Unassignable> {
        if !e.lvalue {
            return Some(Unassignable::NotLvalue);
        }
        if e.ty.is_array() || e.ty.is_function() {
            return Some(Unassignable::ArrayOrFunction);
        }
        e.ty.quals.is_const.then_some(Unassignable::Const)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Why an lvalue of `e`'s type cannot be assigned to: a const member or incomplete.
    fn unassignable_type(&self, e: &Expr) -> Option<Unassignable> {
        if matches!(e.ty.kind, TypeKind::Record(id) if self.record_has_const(id)) {
            return Some(Unassignable::ConstMember);
        }
        (!e.ty.is_void() && !self.is_complete(&e.ty)).then_some(Unassignable::Incomplete)
    }

    // TRLC-LINKS: REQ-TC-051
    fn record_has_const(&self, id: RecordId) -> bool {
        self.tu.records[id as usize].fields.iter().any(|f| {
            f.ty.quals.is_const
                || matches!(f.ty.kind, TypeKind::Record(r) if self.record_has_const(r))
        })
    }

    // ---------------------------------------------------------------
    // Parsing
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    /// expression (6.5.17).
    pub(super) fn expression(&mut self) -> Expr {
        let mark = self.chain;
        let e = self.comma_chain();
        self.chain = mark;
        e
    }

    // TRLC-LINKS: REQ-TC-051
    /// The operands of [`Self::expression`].
    fn comma_chain(&mut self) -> Expr {
        let mut e = self.assignment_expr();
        while self.is(",") {
            let loc = self.loc();
            if !self.lengthen(loc) {
                return self.error_expr(loc);
            }
            self.bump();
            let r = self.assignment_expr();
            let l = self.rvalue_or_void(e);
            let r = self.rvalue_or_void(r);
            let t = r.ty.clone();
            e = rv(ExprKind::Comma(bx(l), bx(r)), t, loc);
        }
        e
    }

    // TRLC-LINKS: REQ-TC-051
    fn rvalue_or_void(&mut self, e: Expr) -> Expr {
        if e.ty.is_void() {
            e
        } else {
            self.rvalue(e)
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Parses and evaluates an integer constant expression.
    pub(super) fn const_int_expr(&mut self) -> i64 {
        let e = self.conditional_expr();
        match self.eval_int(&e) {
            Some((v, _)) => v,
            None => {
                self.error(e.loc, "expression is not an integer constant expression");
                0
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// assignment-expression (6.5.16).
    pub(super) fn assignment_expr(&mut self) -> Expr {
        self.deeper(Self::assignment_inner)
    }

    // TRLC-LINKS: REQ-TC-921
    /// Parses with `f` one nesting level deeper; beyond the bound (REQ-TC-921) an error
    /// expression (see [`Parser::enter`]).
    fn deeper(&mut self, f: fn(&mut Self) -> Expr) -> Expr {
        let e = if self.enter("expression") {
            f(self)
        } else {
            self.error_expr(self.loc())
        };
        self.depth -= 1;
        e
    }

    // TRLC-LINKS: REQ-TC-921
    /// One more operator of a binary, comma or postfix chain at `loc`: each deepens the
    /// expression tree, so all chains being parsed together are bounded (REQ-TC-921). `false`
    /// beyond the bound (see [`Parser::too_deep`]); the caller restores `self.chain`.
    fn lengthen(&mut self, loc: Loc) -> bool {
        self.chain += 1;
        if self.chain > MAX_CHAIN {
            self.too_deep(loc, "expression too long");
        }
        !self.fatal
    }

    // TRLC-LINKS: REQ-TC-051
    fn assignment_inner(&mut self) -> Expr {
        let lhs = self.conditional_expr();
        let Some(op) = self.assign_op() else {
            return lhs;
        };
        let loc = self.loc();
        self.bump();
        let rhs = self.assignment_expr();
        if !self.check_modifiable(&lhs, "assignment") {
            return self.error_expr(loc);
        }
        let lty = lhs.ty.unqual();
        let r = self.rvalue(rhs);
        let Some(op) = op else {
            let r = self.assign_convert(r, &lty, "assignment");
            return rv(ExprKind::Assign(bx(lhs), bx(r)), lty, loc);
        };
        if lty.is_pointer() && matches!(op, BinOp::Add | BinOp::Sub) {
            return self.pointer_compound_assign(op, (lhs, r), loc);
        }
        // Compute the operation type with a stand-in for the lhs value: a bit-field's promotes
        // by its width (`unsigned u : 3` to int, so `u /= -9` divides signed).
        let sty = match (&lhs.kind, lty.int_kind()) {
            (
                ExprKind::Member {
                    bitfield: Some(bf), ..
                },
                Some(k),
            ) => bitfield_promotion(bf.width, k).map_or(lty.clone(), Type::int),
            _ => lty.clone(),
        };
        let lv = rv(ExprKind::IntConst(0), sty, loc);
        let (op_ty, r) = match self.binary_types(op, (lv, r), loc) {
            Some((_, r, t)) => (t, r),
            None => return self.error_expr(loc),
        };
        let r = self.strip_standin(r);
        let e = ExprKind::CompoundAssign {
            op,
            lhs: bx(lhs),
            rhs: bx(r),
            op_ty,
        };
        rv(e, lty, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The assignment operator next: `Some(None)` for `=`, `Some(Some(op))` for `op=`.
    fn assign_op(&self) -> Option<Option<BinOp>> {
        let Tk::Punct(p) = self.peek() else {
            return None;
        };
        if p == "=" {
            return Some(None);
        }
        let op = p.strip_suffix('=')?;
        BINOPS
            .iter()
            .find(|&&(s, o, _)| s == op && COMPOUND_OPS.contains(&o))
            .map(|&(_, o, _)| Some(o))
    }

    // TRLC-LINKS: REQ-TC-051
    /// `p += i` or `p -= i` on a pointer `p`.
    fn pointer_compound_assign(&mut self, op: BinOp, (lhs, r): (Expr, Expr), loc: Loc) -> Expr {
        let lty = lhs.ty.unqual();
        if !r.ty.is_integer() {
            self.error(loc, "invalid operands to pointer compound assignment");
            return self.error_expr(loc);
        }
        self.check_pointer_arith(&lty, loc);
        let r = self.promote(r);
        let e = ExprKind::CompoundAssign {
            op,
            lhs: bx(lhs),
            rhs: bx(r),
            op_ty: lty.clone(),
        };
        rv(e, lty, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Identity helper kept for symmetry with `binary_types`.
    fn strip_standin(&self, r: Expr) -> Expr {
        r
    }

    // TRLC-LINKS: REQ-TC-051
    /// conditional-expression (6.5.15).
    pub(super) fn conditional_expr(&mut self) -> Expr {
        let c = self.binary_expr(0);
        if !self.is("?") {
            return c;
        }
        let loc = self.loc();
        self.bump();
        let c = self.condition(c);
        // GNU `a ?: b` is not supported (c is evaluated once semantics).
        let a = self.expression();
        self.expect(":");
        let b = self.deeper(Self::conditional_expr);
        let a = self.rvalue_or_void(a);
        let b = self.rvalue_or_void(b);
        let (a, b, t) = self.cond_types(a, b, loc);
        let e = rv(ExprKind::Cond(bx(c), bx(a), bx(b)), t, loc);
        self.fold(e)
    }

    // TRLC-LINKS: REQ-TC-051
    fn cond_types(&mut self, a: Expr, b: Expr, loc: Loc) -> (Expr, Expr, Type) {
        if a.ty.is_arith() && b.ty.is_arith() {
            let (a, b, t) = self.usual_arith(a, b);
            // Fixed op int keeps the int: convert it for ?: since both arms
            // must yield the result type.
            return self.both_to(a, b, t);
        }
        if let Some(t) = cond_same_type(&a.ty, &b.ty) {
            return (a, b, t);
        }
        if let Some(t) = self.cond_pointer_type((&a, &b), loc) {
            // An operand already of type `t` is unchanged.
            return self.both_to(a, b, t);
        }
        self.error(loc, "type mismatch in conditional expression");
        let t = a.ty.clone();
        (a, b, t)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The result type of `?:` with a pointer operand (`None`: a mismatch).
    fn cond_pointer_type(&mut self, (a, b): (&Expr, &Expr), loc: Loc) -> Option<Type> {
        if a.ty.is_pointer() && self.is_null_const(b) {
            return Some(a.ty.clone());
        }
        if b.ty.is_pointer() && self.is_null_const(a) {
            return Some(b.ty.clone());
        }
        if let (Some(pa), Some(pb)) = (a.ty.pointee(), b.ty.pointee()) {
            return Some(self.cond_pointers(pa.clone(), pb.clone(), loc));
        }
        self.cond_pointer_integer((a, b), loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The result type of `?:` on a pointer and an integer (a warning; `None` for other types).
    fn cond_pointer_integer(&mut self, (a, b): (&Expr, &Expr), loc: Loc) -> Option<Type> {
        if !is_pointer_and_integer(&a.ty, &b.ty) {
            return None;
        }
        self.warn(
            loc,
            "pointer/integer type mismatch in conditional expression",
        );
        let t = if a.ty.is_pointer() { &a.ty } else { &b.ty };
        Some(t.clone())
    }

    // TRLC-LINKS: REQ-TC-051
    /// The result type of `?:` on pointers to `pa` and `pb`.
    fn cond_pointers(&mut self, pa: Type, pb: Type, loc: Loc) -> Type {
        let q = pa.quals.union(pb.quals);
        if pa.is_void() || pb.is_void() {
            return Type::ptr(Type::void().qualified(q));
        }
        if !self.compatible_unqual(&pa.unqual(), &pb.unqual()) {
            self.warn(loc, "pointer type mismatch in conditional expression");
        }
        Type::ptr(self.composite(&pa.unqual(), &pb.unqual()).qualified(q))
    }

    // TRLC-LINKS: REQ-TC-051
    fn binop_info(&self) -> Option<(BinOp, u8)> {
        let Tk::Punct(p) = self.peek() else {
            return None;
        };
        BINOPS
            .iter()
            .find(|&&(s, _, _)| s == p)
            .map(|&(_, op, prec)| (op, prec))
    }

    // TRLC-LINKS: REQ-TC-051
    fn binary_expr(&mut self, min: u8) -> Expr {
        let mark = self.chain;
        let e = self.binary_chain(min);
        self.chain = mark;
        e
    }

    // TRLC-LINKS: REQ-TC-051
    /// The operands of [`Self::binary_expr`].
    fn binary_chain(&mut self, min: u8) -> Expr {
        let mut l = self.cast_expr();
        while let Some((op, p)) = self.binop_info() {
            if p <= min {
                break;
            }
            let loc = self.loc();
            if !self.lengthen(loc) {
                return self.error_expr(loc);
            }
            self.bump();
            let r = self.binary_expr(p);
            l = self.make_binary(op, (l, r), loc);
        }
        l
    }

    // TRLC-LINKS: REQ-TC-051
    fn check_pointer_arith(&mut self, pty: &Type, loc: Loc) {
        let pt = pty.pointee().unwrap();
        if pt.is_void() {
            self.warn(loc, "pointer of type 'void *' used in arithmetic");
        } else if pt.is_function() {
            self.error(loc, "arithmetic on a pointer to a function");
        } else if !self.is_complete(pt) {
            self.error(loc, "arithmetic on a pointer to an incomplete type");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Builds a typed binary expression.
    pub(super) fn make_binary(&mut self, op: BinOp, (l, r): (Expr, Expr), loc: Loc) -> Expr {
        let l = self.rvalue(l);
        let r = self.rvalue(r);
        if matches!(op, BinOp::LogAnd | BinOp::LogOr) {
            let l = self.check_scalar(l, "logical operator");
            let r = self.check_scalar(r, "logical operator");
            let e = rv(ExprKind::Binary(op, bx(l), bx(r)), Type::int_(), loc);
            return self.fold(e);
        }
        if matches!(op, BinOp::Add | BinOp::Sub) && (l.ty.is_pointer() || r.ty.is_pointer()) {
            return self.pointer_arith(op, (l, r), loc);
        }
        match self.binary_types(op, (l, r), loc) {
            Some((l, r, t)) => {
                let rt = if op.is_comparison() { Type::int_() } else { t };
                let e = rv(ExprKind::Binary(op, bx(l), bx(r)), rt, loc);
                self.fold(e)
            }
            None => self.error_expr(loc),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `+` or `-` with a pointer operand.
    fn pointer_arith(&mut self, op: BinOp, (l, r): (Expr, Expr), loc: Loc) -> Expr {
        if op == BinOp::Sub && l.ty.is_pointer() && r.ty.is_pointer() {
            return self.pointer_difference((l, r), loc);
        }
        let left_pointer = l.ty.is_pointer();
        let (p, i) = if left_pointer { (l, r) } else { (r, l) };
        if let Some(msg) = pointer_arith_error(op, left_pointer, &i) {
            self.error(loc, msg);
            return self.error_expr(loc);
        }
        let pt = p.ty.clone();
        self.check_pointer_arith(&pt, loc);
        let mut i = self.promote(i);
        if op == BinOp::Sub {
            let t = i.ty.clone();
            i = self.fold(rv(ExprKind::Unary(UnaryOp::Neg, bx(i)), t, loc));
        }
        rv(ExprKind::PtrAdd(bx(p), bx(i)), pt, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// `p - q` on pointers.
    fn pointer_difference(&mut self, (l, r): (Expr, Expr), loc: Loc) -> Expr {
        let (pa, pb) = (l.ty.pointee().unwrap(), r.ty.pointee().unwrap());
        if !self.compatible_unqual(&pa.unqual(), &pb.unqual()) {
            self.error(
                loc,
                "invalid operands to binary - (pointers to incompatible types)",
            );
        }
        let lt = l.ty.clone();
        self.check_pointer_arith(&lt, loc);
        rv(ExprKind::PtrDiff(bx(l), bx(r)), Type::ptrdiff_t(), loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Operand conversions for non-pointer-arithmetic binary operators.
    /// Returns converted operands and the operation (not result) type.
    fn binary_types(
        &mut self,
        op: BinOp,
        (l, r): (Expr, Expr),
        loc: Loc,
    ) -> Option<(Expr, Expr, Type)> {
        match op {
            BinOp::Mul | BinOp::Div | BinOp::Add | BinOp::Sub => {
                let ok = l.ty.is_arith() && r.ty.is_arith();
                self.checked_arith(op, (l, r), (ok, loc))
            }
            BinOp::Rem | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let ok = l.ty.is_integer() && r.ty.is_integer();
                self.checked_arith(op, (l, r), (ok, loc))
            }
            BinOp::Shl | BinOp::Shr => self.shift_types(op, (l, r), loc),
            BinOp::LogAnd | BinOp::LogOr => unreachable!(),
            _ => self.compare_types(op, (l, r), loc),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The usual arithmetic conversions of operands that are valid for `op` when `ok`.
    fn checked_arith(
        &mut self,
        op: BinOp,
        (l, r): (Expr, Expr),
        (ok, loc): (bool, Loc),
    ) -> Option<(Expr, Expr, Type)> {
        if !ok {
            return self.bad_operands(op, (&l, &r), loc);
        }
        Some(self.usual_arith(l, r))
    }

    // TRLC-LINKS: REQ-TC-051
    /// The error of invalid operands to `op`.
    fn bad_operands<T>(&mut self, op: BinOp, (l, r): (&Expr, &Expr), loc: Loc) -> Option<T> {
        let sym = binop_str(op);
        let a = self.type_name_str(&l.ty);
        let b = self.type_name_str(&r.ty);
        self.error(
            loc,
            format!("invalid operands to binary {sym} (have '{a}' and '{b}')"),
        );
        None
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::binary_types`] of `<<` and `>>`.
    fn shift_types(
        &mut self,
        op: BinOp,
        (l, r): (Expr, Expr),
        loc: Loc,
    ) -> Option<(Expr, Expr, Type)> {
        if !(l.ty.is_integer() || l.ty.is_fixed()) || !r.ty.is_integer() {
            return self.bad_operands(op, (&l, &r), loc);
        }
        let l = self.promote(l);
        let r = self.promote(r);
        self.check_shift_count((&l, &r), loc);
        let t = l.ty.clone();
        Some((l, r, t))
    }

    // TRLC-LINKS: REQ-TC-051
    /// Warns of a constant shift count that is negative or not below the width.
    fn check_shift_count(&mut self, (l, r): (&Expr, &Expr), loc: Loc) {
        if let (Some((n, s)), Some(k)) = (self.eval_int(r), l.ty.int_kind()) {
            let negative = s && n < 0;
            if n >= k.bits() as i64 || negative {
                self.warn(loc, "shift count is negative or >= width of type");
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::binary_types`] of the comparisons.
    fn compare_types(
        &mut self,
        op: BinOp,
        (l, r): (Expr, Expr),
        loc: Loc,
    ) -> Option<(Expr, Expr, Type)> {
        if l.ty.is_arith() && r.ty.is_arith() {
            if fracts_of_two_signs(&l.ty, &r.ty) {
                let t = l.ty.clone();
                return Some((l, r, t));
            }
            return Some(self.usual_arith(l, r));
        }
        let eq = matches!(op, BinOp::Eq | BinOp::Ne);
        if l.ty.is_pointer() && r.ty.is_pointer() {
            return Some(self.compare_pointers(eq, (l, r), loc));
        }
        self.compare_mixed(op, (l, r), loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::compare_types`] when the operands are not both arithmetic or both pointers.
    fn compare_mixed(
        &mut self,
        op: BinOp,
        (l, r): (Expr, Expr),
        loc: Loc,
    ) -> Option<(Expr, Expr, Type)> {
        let eq = matches!(op, BinOp::Eq | BinOp::Ne);
        if !eq && is_pointer_and_integer(&l.ty, &r.ty) {
            self.warn(loc, "ordered comparison of pointer with integer");
        }
        if l.ty.is_pointer() && r.ty.is_integer() {
            return Some(self.compare_pointer_integer((l, r), loc));
        }
        if r.ty.is_pointer() && l.ty.is_integer() {
            let (r, l, t) = self.compare_pointer_integer((r, l), loc);
            return Some((l, r, t));
        }
        self.bad_operands(op, (&l, &r), loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Pointer `p` compared with integer `i` (converted to the pointer type).
    fn compare_pointer_integer(&mut self, (p, i): (Expr, Expr), loc: Loc) -> (Expr, Expr, Type) {
        if !self.is_null_const(&i) {
            self.warn(loc, "comparison between pointer and integer");
        }
        let t = p.ty.clone();
        let i = self.convert_to(i, &t);
        (p, i, t)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Pointers compared (`eq`: by `==` or `!=`, where a `void *` side takes the other type).
    fn compare_pointers(&mut self, eq: bool, (l, r): (Expr, Expr), loc: Loc) -> (Expr, Expr, Type) {
        let (pa, pb) = (
            l.ty.pointee().unwrap().clone(),
            r.ty.pointee().unwrap().clone(),
        );
        let void_ok = eq && (pa.is_void() || pb.is_void());
        if !void_ok && !self.compatible_unqual(&pa.unqual(), &pb.unqual()) {
            self.warn(loc, "comparison of distinct pointer types lacks a cast");
        }
        let t = l.ty.clone();
        if !void_ok {
            return (l, r, t);
        }
        if !pa.is_void() {
            let r = self.convert_to(r, &t);
            return (l, r, t);
        }
        let rt = r.ty.clone();
        let l = self.convert_to(l, &rt);
        (l, r, t)
    }

    // TRLC-LINKS: REQ-TC-051
    /// cast-expression (6.5.4), including compound literals.
    fn cast_expr(&mut self) -> Expr {
        self.deeper(Self::cast_expr_inner)
    }

    // TRLC-LINKS: REQ-TC-051
    fn cast_expr_inner(&mut self) -> Expr {
        if self.is("(") && self.peek_type_name_at(1) {
            let loc = self.loc();
            self.bump();
            let ty = self.type_name().unwrap_or_else(Type::int_);
            self.expect(")");
            if self.is("{") {
                let e = self.compound_literal(ty, loc);
                return self.postfix_rest(e);
            }
            let e = self.cast_expr();
            return self.make_cast(e, ty, loc);
        }
        self.unary_expr()
    }

    // TRLC-LINKS: REQ-TC-051
    fn peek_type_name_at(&self, n: usize) -> bool {
        match self.peek_at(n) {
            Tk::Ident(s) => {
                matches!(
                    s.as_str(),
                    "void"
                        | "char"
                        | "short"
                        | "int"
                        | "long"
                        | "float"
                        | "double"
                        | "__f40"
                        | "signed"
                        | "unsigned"
                        | "_Bool"
                        | "_Complex"
                        | "_Fract"
                        | "_Accum"
                        | "_Sat"
                        | "struct"
                        | "union"
                        | "enum"
                        | "const"
                        | "volatile"
                        | "restrict"
                        | "_Atomic"
                        | "__restrict"
                        | "__restrict__"
                        | "__const"
                        | "__volatile__"
                        | "__volatile"
                        | "__pm"
                        | "__dm"
                        | "__pm40"
                        | "__dm40"
                        | "__signed__"
                        | "__signed"
                        | "__builtin_va_list"
                        | "typeof"
                        | "__typeof__"
                        | "__typeof"
                        | "__attribute__"
                ) || self.is_typedef_name(s)
            }
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn make_cast(&mut self, e: Expr, ty: Type, loc: Loc) -> Expr {
        let e = self.rvalue_or_void(e);
        let to = ty.unqual();
        if to.is_void() {
            return rv(ExprKind::Cast(CastKind::ToVoid, bx(e)), to, loc);
        }
        if !to.is_scalar() {
            return self.cast_to_non_scalar(e, &to, loc);
        }
        if let Some(msg) = self.scalar_cast_error(&e.ty, &to) {
            self.error(loc, msg);
            return self.error_expr(loc);
        }
        let kind = self.cast_kind(&e.ty, &to, &e);
        let r = rv(ExprKind::Cast(kind, bx(e)), to, loc);
        self.fold(r)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A cast to a non-scalar type: allowed (as a no-op) only to the record's own type.
    fn cast_to_non_scalar(&mut self, e: Expr, to: &Type, loc: Loc) -> Expr {
        if matches!((&to.kind, &e.ty.kind), (TypeKind::Record(a), TypeKind::Record(b)) if a == b) {
            return e;
        }
        let t = self.type_name_str(to);
        self.error(
            loc,
            format!("conversion to non-scalar type '{t}' requested"),
        );
        self.error_expr(loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The error of a cast from `from` to scalar type `to`, if any.
    fn scalar_cast_error(&self, from: &Type, to: &Type) -> Option<String> {
        if !from.is_scalar() {
            let t = self.type_name_str(from);
            return Some(format!("cast of non-scalar value of type '{t}'"));
        }
        let non_int = |t: &Type| t.is_float() || t.is_fixed();
        let to_pointer = to.is_pointer() && non_int(from);
        let bad = to_pointer || (from.is_pointer() && non_int(to));
        bad.then(|| "invalid cast between pointer and non-integer arithmetic type".to_string())
    }

    // TRLC-LINKS: REQ-TC-051
    fn compound_literal(&mut self, ty: Type, loc: Loc) -> Expr {
        if ty.is_function()
            || (!self.is_complete(&ty) && !matches!(ty.kind, TypeKind::Array(_, None)))
        {
            self.error(loc, "compound literal has incomplete or function type");
        }
        self.compound_count += 1;
        let name = format!(".compound.{}", self.compound_count);
        let id = self.new_symbol(&name, ty.clone(), (SymbolKind::Object, loc));
        let syn = self.initializer_syntax();
        let file = self.func.is_none();
        let (ty2, items) = self.resolve_init(&ty, syn.clone(), loc);
        self.sym_mut(id).ty = ty2.clone();
        self.sym_mut(id).defined = true;
        if file {
            self.sym_mut(id).storage = Storage::Static;
            self.sym_mut(id).linkage = Linkage::None;
            let st = self.static_init(&ty2, &items);
            self.sym_mut(id).init = Some(st);
            self.add_global(id);
            lv(ExprKind::CompoundLit(id, None), ty2, loc)
        } else {
            self.sym_mut(id).storage = Storage::Auto;
            if let Some(f) = self.func.as_mut() {
                f.locals.push(id);
            }
            let init = Init {
                zero_fill: true,
                items,
            };
            lv(ExprKind::CompoundLit(id, Some(Box::new(init))), ty2, loc)
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn unary_expr(&mut self) -> Expr {
        let loc = self.loc();
        match self.peek().clone() {
            Tk::Punct(p) => self.unary_operator(&p, loc),
            Tk::Ident(s) => self.unary_keyword(&s, loc),
            _ => self.postfix_expr(),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A unary expression that starts with identifier `s`: `sizeof`, `_Alignof`,
    /// `__extension__` or a postfix expression.
    fn unary_keyword(&mut self, s: &str, loc: Loc) -> Expr {
        match s {
            "sizeof" => self.sizeof_expr(),
            "_Alignof" | "__alignof__" | "__alignof" => self.alignof_expr(loc),
            "__extension__" => {
                self.bump();
                self.cast_expr()
            }
            _ => self.postfix_expr(),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `_Alignof ( type-name )` (or of an expression): 2 for a type with a 40-bit float in it
    /// ([`crate::ast::align_of`]), 1 for every other, in words.
    fn alignof_expr(&mut self, loc: Loc) -> Expr {
        self.bump();
        if !(self.is("(") && self.peek_type_name_at(1)) {
            let e = self.deeper(Self::unary_expr);
            let a = self.align_of(&e.ty);
            return int_const(a as i64, Type::size_t(), loc);
        }
        self.bump();
        let t = self.type_name();
        self.expect(")");
        if t.as_ref().is_some_and(|t| !self.is_complete(t)) {
            self.error(loc, "_Alignof applied to an incomplete type");
        }
        let a = t.as_ref().map_or(1, |t| self.align_of(t));
        int_const(a as i64, Type::size_t(), loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A unary expression that starts with punctuator `p`.
    fn unary_operator(&mut self, p: &str, loc: Loc) -> Expr {
        match p {
            "++" | "--" => {
                self.bump();
                let e = self.deeper(Self::unary_expr);
                let op = if p == "++" {
                    IncDec::PreInc
                } else {
                    IncDec::PreDec
                };
                self.make_incdec(op, e, loc)
            }
            "&" | "*" => {
                self.bump();
                let e = self.cast_expr();
                if p == "&" {
                    self.make_addr_of(e, loc)
                } else {
                    self.make_deref(e, loc)
                }
            }
            "+" | "-" | "~" => self.unary_arith(p, loc),
            "!" => {
                self.bump();
                let e = self.cast_expr();
                let e = self.check_scalar(e, "unary '!'");
                let r = rv(ExprKind::Unary(UnaryOp::LogNot, bx(e)), Type::int_(), loc);
                self.fold(r)
            }
            _ => self.postfix_expr(),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Unary `+`, `-` or `~`.
    fn unary_arith(&mut self, p: &str, loc: Loc) -> Expr {
        self.bump();
        let e = self.cast_expr();
        let e = self.rvalue(e);
        let ok = if p == "~" {
            e.ty.is_integer()
        } else {
            e.ty.is_arith()
        };
        if !ok {
            let t = self.type_name_str(&e.ty);
            self.error(loc, format!("wrong type argument to unary '{p}' ('{t}')"));
            return self.error_expr(loc);
        }
        let e = self.promote(e);
        if p == "+" {
            return e;
        }
        let t = e.ty.clone();
        let op = if p == "-" {
            UnaryOp::Neg
        } else {
            UnaryOp::BitNot
        };
        let r = rv(ExprKind::Unary(op, bx(e)), t, loc);
        self.fold(r)
    }

    // TRLC-LINKS: REQ-TC-051
    pub(super) fn make_addr_of(&mut self, e: Expr, loc: Loc) -> Expr {
        if e.ty.is_function() {
            let t = Type::ptr(e.ty.clone());
            return rv(ExprKind::AddrOf(bx(e)), t, loc);
        }
        if !e.lvalue {
            self.error(loc, "lvalue required as unary '&' operand");
            return self.error_expr(loc);
        }
        if let ExprKind::Member {
            bitfield: Some(_), ..
        } = e.kind
        {
            self.error(loc, "cannot take address of bit-field");
        }
        if let ExprKind::Var(id) = e.kind {
            if self.sym(id).register {
                self.error(loc, "address of register variable requested");
            }
        }
        let t = Type::ptr(e.ty.clone());
        rv(ExprKind::AddrOf(bx(e)), t, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    pub(super) fn make_deref(&mut self, e: Expr, loc: Loc) -> Expr {
        let e = self.rvalue(e);
        let Some(pt) = e.ty.pointee().cloned() else {
            let t = self.type_name_str(&e.ty);
            self.error(
                loc,
                format!("invalid type argument of unary '*' (have '{t}')"),
            );
            return self.error_expr(loc);
        };
        if pt.is_function() {
            return rv(ExprKind::Deref(bx(e)), pt, loc);
        }
        if pt.is_void() {
            self.warn(loc, "dereferencing 'void *' pointer");
        }
        lv(ExprKind::Deref(bx(e)), pt, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    fn make_incdec(&mut self, op: IncDec, e: Expr, loc: Loc) -> Expr {
        if !self.check_modifiable(&e, "increment/decrement operand") {
            return self.error_expr(loc);
        }
        if !e.ty.is_scalar() {
            self.error(loc, "wrong type argument to increment/decrement");
            return self.error_expr(loc);
        }
        if e.ty.is_pointer() {
            let t = e.ty.clone();
            self.check_pointer_arith(&t, loc);
        }
        let t = e.ty.unqual();
        rv(ExprKind::IncDec(op, bx(e)), t, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    fn sizeof_expr(&mut self) -> Expr {
        let loc = self.loc();
        self.bump();
        let ty = if self.is("(") && self.peek_type_name_at(1) {
            self.sizeof_type_name(loc)
        } else {
            let e = self.deeper(Self::unary_expr);
            if is_bitfield(&e) {
                self.error(loc, "'sizeof' applied to a bit-field");
            }
            e.ty
        };
        if ty.is_function() {
            self.error(loc, "invalid application of 'sizeof' to a function type");
            return int_const(1, Type::size_t(), loc);
        }
        if let Some(n) = self.size_of(&ty) {
            return int_const(n as i64, Type::size_t(), loc);
        }
        if ty.is_void() {
            self.warn(loc, "invalid application of 'sizeof' to a void type");
        } else {
            self.error(loc, "invalid application of 'sizeof' to an incomplete type");
        }
        int_const(1, Type::size_t(), loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The type of `sizeof ( type-name )`, or of a compound literal `sizeof (T){...}...`.
    fn sizeof_type_name(&mut self, loc: Loc) -> Type {
        self.bump();
        let t = self.type_name().unwrap_or_else(Type::int_);
        self.expect(")");
        if !self.is("{") {
            return t;
        }
        let e = self.compound_literal(t, loc);
        self.postfix_rest(e).ty
    }

    // TRLC-LINKS: REQ-TC-051
    fn postfix_expr(&mut self) -> Expr {
        let e = self.primary_expr();
        self.postfix_rest(e)
    }

    // TRLC-LINKS: REQ-TC-051
    fn postfix_rest(&mut self, e: Expr) -> Expr {
        let mark = self.chain;
        let e = self.postfix_chain(e);
        self.chain = mark;
        e
    }

    // TRLC-LINKS: REQ-TC-051
    /// The postfix operators of [`Self::postfix_rest`].
    fn postfix_chain(&mut self, mut e: Expr) -> Expr {
        while ["[", "(", ".", "->", "++", "--"].iter().any(|p| self.is(p)) {
            let loc = self.loc();
            if !self.lengthen(loc) {
                return self.error_expr(loc);
            }
            match self.postfix_op(e, loc) {
                Some(next) => e = next,
                None => return self.error_expr(loc),
            }
        }
        e
    }

    // TRLC-LINKS: REQ-TC-051
    /// The postfix operator at `loc` applied to `e` (`None` when a member name is missing).
    fn postfix_op(&mut self, e: Expr, loc: Loc) -> Option<Expr> {
        if self.eat("[") {
            Some(self.subscript(e, loc))
        } else if self.eat("(") {
            Some(self.call(e, loc))
        } else if self.is("++") || self.is("--") {
            Some(self.postfix_incdec(e, loc))
        } else {
            self.member_access(e, loc)
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `e [ index ]` after the `[`.
    fn subscript(&mut self, e: Expr, loc: Loc) -> Expr {
        let idx = self.expression();
        self.expect("]");
        let a = self.rvalue(e);
        let i = self.rvalue(idx);
        let (p, i) = if a.ty.is_pointer() { (a, i) } else { (i, a) };
        if !p.ty.is_pointer() || !i.ty.is_integer() {
            self.error(
                loc,
                "subscripted value is neither array nor pointer, or index is not an integer",
            );
            return self.error_expr(loc);
        }
        let sum = self.make_binary(BinOp::Add, (p, i), loc);
        self.make_deref(sum, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// `e . name` or `e -> name` (`None` when the name is missing).
    fn member_access(&mut self, e: Expr, loc: Loc) -> Option<Expr> {
        let arrow = self.is("->");
        self.bump();
        let (name, nl) = self.expect_ident()?;
        let base = if arrow {
            self.arrow_base(e, loc)
        } else {
            Ok(e)
        };
        Some(match base {
            Ok(base) => self.member(base, &name, nl),
            Err(err) => err,
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// The record that `e ->` designates (`Err`: the error expression).
    fn arrow_base(&mut self, e: Expr, loc: Loc) -> Result<Expr, Expr> {
        let b = self.rvalue(e);
        if !b.ty.pointee().is_some_and(|t| t.is_record()) {
            let t = self.type_name_str(&b.ty);
            self.error(loc, format!("invalid type argument of '->' (have '{t}')"));
            return Err(self.error_expr(loc));
        }
        Ok(self.make_deref(b, loc))
    }

    // TRLC-LINKS: REQ-TC-051
    /// `e ++` or `e --`.
    fn postfix_incdec(&mut self, e: Expr, loc: Loc) -> Expr {
        let op = if self.is("++") {
            IncDec::PostInc
        } else {
            IncDec::PostDec
        };
        self.bump();
        self.make_incdec(op, e, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Finds a member (searching anonymous members); returns the field path.
    pub(super) fn find_field(&self, rid: RecordId, name: &str) -> Option<Vec<usize>> {
        let r = &self.tu.records[rid as usize];
        if let Some(i) = r
            .fields
            .iter()
            .position(|f| f.name.as_deref() == Some(name))
        {
            return Some(vec![i]);
        }
        r.fields
            .iter()
            .enumerate()
            .find_map(|(i, f)| self.find_in_anonymous(f, name).map(|p| (i, p)))
            .map(|(i, mut p)| {
                p.insert(0, i);
                p
            })
    }

    // TRLC-LINKS: REQ-TC-051
    /// The path of `name` inside anonymous record member `f`.
    fn find_in_anonymous(&self, f: &Field, name: &str) -> Option<Vec<usize>> {
        let TypeKind::Record(sub) = f.ty.kind else {
            return None;
        };
        if f.name.is_some() {
            return None;
        }
        self.find_field(sub, name)
    }

    // TRLC-LINKS: REQ-TC-051
    fn member(&mut self, base: Expr, name: &str, loc: Loc) -> Expr {
        let TypeKind::Record(rid) = base.ty.kind else {
            let t = self.type_name_str(&base.ty);
            self.error(
                loc,
                format!(
                    "request for member '{name}' in something not a structure or union ('{t}')"
                ),
            );
            return self.error_expr(loc);
        };
        if !self.tu.records[rid as usize].complete {
            self.error(loc, "member access into incomplete type");
            return self.error_expr(loc);
        }
        let Some(path) = self.find_field(rid, name) else {
            let t = self.type_name_str(&base.ty);
            self.error(loc, format!("'{t}' has no member named '{name}'"));
            return self.error_expr(loc);
        };
        let mut e = base;
        let mut rid = rid;
        for idx in path {
            let f = self.tu.records[rid as usize].fields[idx].clone();
            let q = e.ty.quals;
            let lv = e.lvalue;
            let ty = member_type(&f.ty, q);
            e = mkv(
                ExprKind::Member {
                    base: bx(e),
                    record: rid,
                    field: idx,
                    offset: f.offset,
                    bitfield: f.bitfield,
                },
                ty,
                (lv, loc),
            );
            if let TypeKind::Record(r) = f.ty.kind {
                rid = r;
            }
        }
        e
    }

    // TRLC-LINKS: REQ-TC-051
    /// Folds the count of a call of the block operation `callee`: counts such as
    /// BLOCK * sizeof(float) are constants for block lowering then.
    fn fold_block_count(&mut self, callee: &Expr, args: &mut [Expr]) {
        let (Some(id), [_, _, count]) = (callee.direct_callee(), args) else {
            return;
        };
        if !self.sym(id).attrs.iter().any(|a| a.name == "sharc_block") {
            return;
        }
        if let Some((n, _)) = self.eval_int(count) {
            count.kind = ExprKind::IntConst(n);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn call(&mut self, callee: Expr, loc: Loc) -> Expr {
        let args = self.call_arguments();
        let f = self.rvalue(callee);
        let Some(ft) = f.ty.pointee().and_then(|t| t.func()).cloned() else {
            let t = self.type_name_str(&f.ty);
            self.error(
                loc,
                format!("called object is not a function or function pointer ('{t}')"),
            );
            return self.error_expr(loc);
        };
        if bad_argument_count(&ft, args.len()) {
            self.error(
                loc,
                format!(
                    "function call expects {} argument(s), {} given",
                    ft.params.len(),
                    args.len()
                ),
            );
        }
        let mut conv = self.convert_arguments(&ft, args);
        self.fold_block_count(&f, &mut conv);
        let ret = ft.ret.clone();
        if !ret.is_void() && !self.is_complete(&ret) {
            self.error(loc, "calling function with incomplete return type");
        }
        rv(ExprKind::Call(bx(f), conv), ret, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The argument expressions up to and including `)`.
    fn call_arguments(&mut self) -> Vec<Expr> {
        let mut args = Vec::new();
        if !self.is(")") {
            args.push(self.assignment_expr());
            while self.eat(",") {
                args.push(self.assignment_expr());
            }
        }
        self.expect(")");
        args
    }

    // TRLC-LINKS: REQ-TC-051
    /// The arguments converted to the parameter types of `ft` (default promotions beyond them).
    fn convert_arguments(&mut self, ft: &FuncType, args: Vec<Expr>) -> Vec<Expr> {
        let mut conv = Vec::new();
        for (i, a) in args.into_iter().enumerate() {
            let a = self.rvalue(a);
            if a.ty.is_void() {
                self.error(a.loc, "invalid use of void expression as argument");
                continue;
            }
            let param = ft.params.get(i).filter(|_| ft.prototype).cloned();
            conv.push(match param {
                Some(pt) => self.assign_convert(a, &pt, "argument passing"),
                None => self.default_promote(a),
            });
        }
        conv
    }

    // TRLC-LINKS: REQ-TC-051
    /// Default argument promotions (6.5.2.2p6).
    fn default_promote(&mut self, a: Expr) -> Expr {
        if let TypeKind::Float(FloatKind::Float) = a.ty.kind {
            return self.convert_to(a, &Type::float(FloatKind::Double));
        }
        self.promote(a)
    }

    // TRLC-LINKS: REQ-TC-051
    fn primary_expr(&mut self) -> Expr {
        let loc = self.loc();
        match self.peek().clone() {
            Tk::Int(lit) => {
                self.bump();
                let k = self.int_literal_type(&lit, loc);
                int_const(
                    crate::parse::consteval::norm_int(lit.value as i128, k),
                    Type::int(k),
                    loc,
                )
            }
            Tk::Ident(s) => self.primary_ident(&s, loc),
            Tk::Punct(p) if p == "(" => self.paren_expr(loc),
            t => self.primary_constant(t, loc),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A floating, fixed-point, character or string constant (else an error).
    fn primary_constant(&mut self, t: Tk, loc: Loc) -> Expr {
        match t {
            Tk::Float(v, s) => {
                self.bump();
                self.float_constant(v, s, loc)
            }
            Tk::Fixed(v, s) => {
                self.bump();
                self.fixed_constant(v, s, loc)
            }
            Tk::Char(v, enc) => {
                self.bump();
                char_constant(v, enc, loc)
            }
            Tk::Str(vals, enc) => {
                self.bump();
                self.string_expr(vals, enc, loc)
            }
            _ => self.expected_expression(loc),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The error of a token that cannot start an expression (skipped unless it closes something).
    fn expected_expression(&mut self, loc: Loc) -> Expr {
        let d = self.describe();
        self.error(loc, format!("expected expression before {d}"));
        if !self.is(";") && !self.is("}") && !self.is(")") {
            self.bump();
        }
        self.error_expr(loc)
    }

    // TRLC-LINKS: REQ-TC-051, REQ-TC-1462
    /// A floating constant `v` with suffix `s`, rounded once to its type (a warning when it
    /// overflows to infinity).
    fn float_constant(&mut self, v: FloatValue, s: FloatSuffix, loc: Loc) -> Expr {
        let k = suffix_kind(s);
        let r = v.rounded(self.target.float_bits(k));
        if r.is_infinite() && v.near.is_finite() {
            self.warn(loc, "floating constant exceeds range of its type");
        }
        rv(ExprKind::FloatConst(r), Type::float(k), loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A fixed-point constant `v` with suffix `s` (saturated, with a warning).
    fn fixed_constant(&mut self, v: f64, s: FixedSuffix, loc: Loc) -> Expr {
        let k = FixedKind {
            accum: s.accum,
            size: match s.size {
                -1 => FixedSize::Short,
                1 => FixedSize::Long,
                _ => FixedSize::Normal,
            },
            unsigned: s.unsigned,
            sat: false,
        };
        let bits = k.from_f64(v);
        if fixed_saturated(k, bits, v) {
            self.warn(loc, "fixed-point constant out of range (saturated)");
        }
        rv(
            ExprKind::FixedConst(bits),
            Type::new(TypeKind::Fixed(k)),
            loc,
        )
    }

    // TRLC-LINKS: REQ-TC-051
    /// `( expression )`; statement expressions are diagnosed and skipped.
    fn paren_expr(&mut self, loc: Loc) -> Expr {
        self.bump();
        if self.is("{") {
            self.error(loc, "statement expressions are not supported");
            self.skip_body_braces();
            self.expect(")");
            return self.error_expr(loc);
        }
        let e = self.expression();
        self.expect(")");
        e
    }

    // TRLC-LINKS: REQ-TC-051
    /// A primary expression that starts with identifier `s`.
    fn primary_ident(&mut self, s: &str, loc: Loc) -> Expr {
        match s {
            "_Generic" => self.generic_selection(),
            "__builtin_va_arg" => self.builtin_va_arg(),
            "__builtin_offsetof" => self.builtin_offsetof(),
            "__func__" | "__FUNCTION__" | "__PRETTY_FUNCTION__" => self.func_name(loc),
            _ if crate::parse::token::is_keyword(s) => {
                let d = self.describe();
                self.error(loc, format!("expected expression before {d}"));
                self.bump();
                self.error_expr(loc)
            }
            _ => {
                self.bump();
                match self.lookup(s) {
                    Some(id) => self.symbol_expr(id, s, loc),
                    None => self.undeclared(s, loc),
                }
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `__func__`: the name of the enclosing function as a `const char` array.
    fn func_name(&mut self, loc: Loc) -> Expr {
        self.bump();
        let name = match &self.func {
            Some(f) => f.name.clone(),
            None => {
                self.warn(loc, "'__func__' is not defined outside of function scope");
                String::new()
            }
        };
        let vals = name.chars().map(|c| c as u32).collect();
        let mut e = self.string_expr(vals, Encoding::Plain, loc);
        if let TypeKind::Array(el, n) = &e.ty.kind {
            e.ty = Type::array(
                el.qualified(Quals {
                    is_const: true,
                    ..Quals::NONE
                }),
                *n,
            );
        }
        e
    }

    // TRLC-LINKS: REQ-TC-051
    /// The builtin called by `s(` although `s` is declared: a declaration of a builtin's
    /// (reserved) name does not hide the builtin. It happens when a program declares a library
    /// function, `float sqrtf(float);`, after <math.h> has defined it as a macro for the
    /// builtin.
    fn declared_builtin(&self, s: &str) -> Option<&'static builtins::BuiltinDef> {
        if !s.starts_with("__builtin_") || !self.is("(") {
            return None;
        }
        builtins::lookup(s)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A use of declared identifier `s` (symbol `id`).
    fn symbol_expr(&mut self, id: SymbolId, s: &str, loc: Loc) -> Expr {
        let sy = self.sym(id).clone();
        match sy.kind {
            SymbolKind::EnumConst(v) => int_const(v, sy.ty, loc),
            SymbolKind::Typedef => {
                self.error(
                    loc,
                    format!("unexpected type name '{s}': expected expression"),
                );
                self.error_expr(loc)
            }
            SymbolKind::Function => {
                if let Some(b) = self.declared_builtin(s) {
                    return self.builtin_call(b, loc);
                }
                self.sym_mut(id).used = true;
                rv(ExprKind::Var(id), sy.ty, loc)
            }
            SymbolKind::Object => {
                self.sym_mut(id).used = true;
                lv(ExprKind::Var(id), sy.ty, loc)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// An undeclared identifier `s`: a builtin or implicitly declared function when called,
    /// else an error.
    fn undeclared(&mut self, s: &str, loc: Loc) -> Expr {
        if !self.is("(") {
            self.error(loc, format!("'{s}' undeclared"));
            return self.error_expr(loc);
        }
        if let Some(b) = builtins::lookup(s) {
            return self.builtin_call(b, loc);
        }
        if s.starts_with("__builtin_") {
            self.error(loc, format!("unknown builtin '{s}'"));
            return self.error_expr(loc);
        }
        self.implicit_function(s, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Implicit function declaration (C89 behaviour): `int s()` at file scope.
    fn implicit_function(&mut self, s: &str, loc: Loc) -> Expr {
        self.warn(loc, format!("implicit declaration of function '{s}'"));
        let ft = FuncType {
            ret: Type::int_(),
            params: vec![],
            variadic: false,
            prototype: false,
        };
        let ty = Type::new(TypeKind::Function(Arc::new(ft)));
        let id = match self.linkage.get(s).copied() {
            Some(id) => id,
            None => {
                let id = self.new_symbol(s, ty.clone(), (SymbolKind::Function, loc));
                self.sym_mut(id).linkage = Linkage::External;
                self.linkage.insert(s.to_string(), id);
                id
            }
        };
        self.scopes[0].ord.insert(s.to_string(), id);
        self.sym_mut(id).used = true;
        let ty = self.sym(id).ty.clone();
        rv(ExprKind::Var(id), ty, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    fn skip_body_braces(&mut self) {
        let mut depth = 0;
        while !self.at_eof() {
            let close = self.is("}");
            depth += if self.is("{") {
                1
            } else if close {
                -1
            } else {
                0
            };
            if close && depth == 0 {
                self.bump();
                return;
            }
            self.bump();
        }
    }

    // TRLC-LINKS: REQ-TC-051
    pub(super) fn string_expr(&mut self, vals: Vec<u32>, enc: Encoding, loc: Loc) -> Expr {
        let elem = match enc {
            Encoding::Plain | Encoding::Utf8 => Type::int(IntKind::Char),
            Encoding::Utf16 | Encoding::Utf32 => Type::int(IntKind::UInt),
            Encoding::Wide => Type::int_(),
        };
        let n = vals.len() as u64 + 1;
        let id = self.add_string(vals, elem.clone(), loc);
        lv(ExprKind::StringLit(id), Type::array(elem, Some(n)), loc)
    }

    // TRLC-LINKS: REQ-TC-051
    fn int_literal_type(&mut self, lit: &crate::literal::IntLiteral, loc: Loc) -> IntKind {
        let fits = literal_candidates(lit)
            .iter()
            .find(|&&k| lit.value as i128 <= k.max());
        if let Some(&k) = fits {
            return k;
        }
        self.warn(loc, "integer constant is so large that it is unsigned");
        IntKind::ULongLong
    }

    // TRLC-LINKS: REQ-TC-051
    fn generic_selection(&mut self) -> Expr {
        let loc = self.loc();
        self.bump();
        self.expect("(");
        let c = self.assignment_expr();
        let c = self.rvalue(c);
        let mut g = GenericSel {
            cty: c.ty.unqual(),
            chosen: None,
            default: None,
            seen: Vec::new(),
        };
        while self.eat(",") {
            self.generic_association(&mut g);
        }
        self.expect(")");
        if let Some(e) = g.chosen.or(g.default) {
            return e;
        }
        let t = self.type_name_str(&g.cty);
        self.error(
            loc,
            format!("'_Generic' selector of type '{t}' is not compatible with any association"),
        );
        self.error_expr(loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// One `type-name : expr` or `default : expr` association of `_Generic`.
    fn generic_association(&mut self, g: &mut GenericSel) {
        let l = self.loc();
        if self.eat("default") {
            self.expect(":");
            let e = self.assignment_expr();
            if g.default.is_some() {
                self.error(l, "duplicate default generic association");
            }
            g.default = Some(e);
            return;
        }
        let t = self.type_name().unwrap_or_else(Type::int_);
        self.expect(":");
        let e = self.assignment_expr();
        self.check_association(&g.seen, &t, l);
        g.seen.push(t.clone());
        if self.compatible(&t, &g.cty) && g.chosen.is_none() {
            g.chosen = Some(e);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The constraints of a `_Generic` association of type `t` after the types `seen`.
    fn check_association(&mut self, seen: &[Type], t: &Type, l: Loc) {
        if seen.iter().any(|s| self.compatible(s, t)) {
            self.error(l, "duplicate compatible type in generic association");
        }
        if t.is_function() || !self.is_complete(t) {
            self.error(l, "generic association has an incomplete or function type");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn builtin_va_arg(&mut self) -> Expr {
        let loc = self.loc();
        self.bump();
        self.expect("(");
        let ap = self.assignment_expr();
        self.expect(",");
        let ty = self.type_name().unwrap_or_else(Type::int_);
        self.expect(")");
        if !matches!(ap.ty.kind, TypeKind::VaList) || !ap.lvalue {
            self.error(
                loc,
                "first argument to '__builtin_va_arg' must be an lvalue of type 'va_list'",
            );
        }
        if !self.is_complete(&ty) {
            self.error(
                loc,
                "second argument to '__builtin_va_arg' is an incomplete type",
            );
        }
        rv(
            ExprKind::Builtin(Builtin::VaArg, vec![ap], Some(ty.clone())),
            ty.unqual(),
            loc,
        )
    }

    // TRLC-LINKS: REQ-TC-051
    fn builtin_offsetof(&mut self) -> Expr {
        let loc = self.loc();
        self.bump();
        self.expect("(");
        let ty = self.type_name().unwrap_or_else(Type::int_);
        self.expect(",");
        let mut at = (0u64, ty);
        let mut first = true;
        loop {
            let more = if first || self.eat(".") {
                first = false;
                self.offsetof_member(&mut at)
            } else if self.eat("[") {
                self.offsetof_index(&mut at, loc)
            } else {
                false
            };
            if !more {
                break;
            }
        }
        self.expect(")");
        int_const(at.0 as i64, Type::size_t(), loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A member designator of `offsetof`: adds its offset to `at` (offset, type); false after an
    /// error.
    fn offsetof_member(&mut self, at: &mut (u64, Type)) -> bool {
        let Some((name, nl)) = self.expect_ident() else {
            return false;
        };
        let TypeKind::Record(rid) = at.1.kind else {
            self.error(nl, "offsetof applied to a non-record type");
            return false;
        };
        let Some(path) = self.find_field(rid, &name) else {
            self.error(nl, format!("no member named '{name}'"));
            return false;
        };
        let mut r = rid;
        for i in path {
            let f = self.tu.records[r as usize].fields[i].clone();
            if f.bitfield.is_some() {
                self.error(nl, "cannot compute offset of bit-field");
            }
            at.0 += f.offset;
            at.1 = f.ty.clone();
            if let TypeKind::Record(x) = f.ty.kind {
                r = x;
            }
        }
        true
    }

    // TRLC-LINKS: REQ-TC-051
    /// An `[index]` designator of `offsetof` after the `[`; false after an error.
    fn offsetof_index(&mut self, at: &mut (u64, Type), loc: Loc) -> bool {
        let i = self.const_int_expr();
        self.expect("]");
        let Some(el) = at.1.elem().cloned() else {
            self.error(loc, "subscript in offsetof of a non-array");
            return false;
        };
        let size = self.size_of(&el).unwrap_or(0);
        at.0 = at.0.wrapping_add((i as u64).wrapping_mul(size));
        at.1 = el;
        true
    }

    // TRLC-LINKS: REQ-TC-051
    fn builtin_call(&mut self, b: &'static builtins::BuiltinDef, loc: Loc) -> Expr {
        self.expect("(");
        let args = self.call_arguments();
        if args.len() != b.params.len() {
            self.error(
                loc,
                format!(
                    "'{}' expects {} argument(s), {} given",
                    b.name,
                    b.params.len(),
                    args.len()
                ),
            );
            return self.error_expr(loc);
        }
        let out: Vec<Expr> = args
            .into_iter()
            .zip(b.params)
            .map(|(a, p)| self.builtin_arg(b, *p, a))
            .collect();
        if b.id == Builtin::VaStart {
            self.check_va_start(loc);
        }
        let ret = match b.ret {
            Ret::Arg0 => out[0].ty.clone(),
            r => ret_type(r),
        };
        rv(ExprKind::Builtin(b.id, out, None), ret, loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Argument `a` of builtin `b` for parameter kind `p`.
    fn builtin_arg(&mut self, b: &builtins::BuiltinDef, p: Param, a: Expr) -> Expr {
        if let Some(t) = param_type(p) {
            let a = self.rvalue(a);
            return self.assign_convert(a, &t, "builtin argument");
        }
        match p {
            Param::ConstInt => self.const_int_arg(b, a),
            Param::ObjPtr => self.obj_ptr_arg(b, a),
            Param::VaListLvalue => self.va_list_arg(b, a, true),
            Param::VaList => {
                let a = self.rvalue(a);
                self.va_list_arg(b, a, false)
            }
            _ => self.rvalue(a),
        }
    }

    /// An integer constant argument of builtin `b`.
    fn const_int_arg(&mut self, b: &builtins::BuiltinDef, a: Expr) -> Expr {
        let al = a.loc;
        let a = self.rvalue(a);
        if !a.ty.is_integer() || self.eval_int(&a).is_none() {
            self.error(
                al,
                format!(
                    "argument to '{}' must be an integer constant expression",
                    b.name
                ),
            );
        }
        self.convert_to(a, &Type::int_())
    }

    // TRLC-LINKS: REQ-TC-053
    /// An object pointer argument of builtin `b`.
    fn obj_ptr_arg(&mut self, b: &builtins::BuiltinDef, a: Expr) -> Expr {
        let al = a.loc;
        let a = self.rvalue(a);
        if a.ty.pointee().is_none_or(|t| t.is_function()) {
            self.error(
                al,
                format!("argument to '{}' must be an object pointer", b.name),
            );
        }
        a
    }

    // TRLC-LINKS: REQ-TC-051
    /// A `va_list` argument of builtin `b` (an lvalue when `lvalue`).
    fn va_list_arg(&mut self, b: &builtins::BuiltinDef, a: Expr, lvalue: bool) -> Expr {
        let is_va_list = matches!(a.ty.kind, TypeKind::VaList);
        if lvalue && (!is_va_list || !a.lvalue) {
            self.error(
                a.loc,
                format!(
                    "argument to '{}' must be an lvalue of type 'va_list'",
                    b.name
                ),
            );
        } else if !lvalue && !is_va_list {
            self.error(
                a.loc,
                format!("argument to '{}' must have type 'va_list'", b.name),
            );
        }
        a
    }

    // TRLC-LINKS: REQ-TC-051
    /// `va_start` must be in a variadic function.
    fn check_va_start(&mut self, loc: Loc) {
        if self.func.is_none() {
            self.error(loc, "'va_start' used outside a function");
        } else if !self.current_function_variadic() {
            self.error(loc, "'va_start' used in function with fixed arguments");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn current_function_variadic(&self) -> bool {
        // The function symbol is the last defined function being parsed;
        // look it up by name.
        let Some(f) = &self.func else { return false };
        self.lookup(&f.name)
            .and_then(|id| self.sym(id).ty.func().map(|ft| ft.variadic))
            .unwrap_or(false)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Unused helper kept for abstract-declarator parsing in casts.
    #[allow(dead_code)]
    fn abstract_mode() -> DeclMode {
        DeclMode::Abstract
    }
}

// TRLC-LINKS: REQ-TC-051
fn fixed_type(accum: bool) -> Type {
    Type::new(TypeKind::Fixed(FixedKind {
        accum,
        size: FixedSize::Normal,
        unsigned: false,
        sat: false,
    }))
}

// TRLC-LINKS: REQ-TC-051
fn has_var(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Var(_) | ExprKind::Call(..) | ExprKind::Assign(..) => true,
        ExprKind::Cast(_, x) | ExprKind::Unary(_, x) => has_var(x),
        ExprKind::Binary(_, a, b) => has_var(a) || has_var(b),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-051
fn binop_str(op: BinOp) -> &'static str {
    BINOPS.iter().find(|&&(_, o, _)| o == op).unwrap().0
}

// TRLC-LINKS: REQ-TC-051
/// Integer kinds with the same representation (a cast between them is a no-op).
fn same_int_repr(a: IntKind, b: IntKind) -> bool {
    if a == b {
        return true;
    }
    a.bits() == b.bits() && a.is_signed() == b.is_signed() && a != IntKind::Bool
}

// TRLC-LINKS: REQ-TC-051
/// A signed and an unsigned fract. They compare by value, unconverted (TR 18037 4.1.6.2.3):
/// neither type holds all values of the other.
fn fracts_of_two_signs(a: &Type, b: &Type) -> bool {
    let sign = |t: &Type| t.fixed_kind().filter(|k| !k.accum).map(|k| k.unsigned);
    matches!((sign(a), sign(b)), (Some(x), Some(y)) if x != y)
}

// TRLC-LINKS: REQ-TC-051
/// [`Parser::cast_kind`] from or to a fixed-point type (no pointer).
fn fixed_cast_kind(from: &Type, to: &Type) -> CastKind {
    use TypeKind as T;
    match (&from.kind, &to.kind) {
        (T::Int(_), T::Fixed(_)) => CastKind::IntToFixed,
        (T::Fixed(_), T::Int(_)) => CastKind::FixedToInt,
        (T::Fixed(a), T::Fixed(b)) => fixed_to_fixed(a, b),
        (T::Fixed(_), T::Float(_)) => CastKind::FixedToFloat,
        (T::Float(_), T::Fixed(_)) => CastKind::FloatToFixed,
        _ => CastKind::NoOp,
    }
}

// TRLC-LINKS: REQ-TC-051
/// A cast between fixed-point kinds (the same representation: no-op).
fn fixed_to_fixed(a: &FixedKind, b: &FixedKind) -> CastKind {
    if a.accum == b.accum && a.unsigned == b.unsigned {
        CastKind::NoOp
    } else {
        CastKind::FixedCast
    }
}

// TRLC-LINKS: REQ-TC-051
/// A literal constant?
fn is_literal(x: &Expr) -> bool {
    matches!(
        x.kind,
        ExprKind::IntConst(_) | ExprKind::FloatConst(_) | ExprKind::FixedConst(_)
    )
}

// TRLC-LINKS: REQ-TC-051
/// Can `e` fold? Children are already folded, so only nodes whose operands are
/// literals can fold: this keeps folding O(1) per node.
fn foldable(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Unary(_, x) => is_literal(x),
        ExprKind::Cast(k, x) => *k != CastKind::LValueToRValue && is_literal(x),
        ExprKind::Binary(_, a, b) => [a, b].iter().all(|x| is_literal(x)),
        ExprKind::Cond(c, a, b) => [c, a, b].iter().all(|x| is_literal(x)),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-051
// TRLC-LINKS: REQ-TC-051
/// The type a bit-field of width `w` and type `k` promotes to, when it is not `k`'s own
/// promotion: a bit-field narrower than int promotes to int (6.3.1.1p2); a `long` or
/// `long long` one (an implementation-defined type, 6.7.2.1p5; at most 32 bits wide here)
/// like an `int` or `unsigned int` one of its width, as GCC takes it (its type has the
/// field's precision): to int below 32 bits, to int or unsigned int at 32 bits.
fn bitfield_promotion(w: u32, k: IntKind) -> Option<IntKind> {
    if w < 32 {
        Some(IntKind::Int)
    } else if k.rank() > IntKind::Long.rank() {
        Some(if k.is_signed() {
            IntKind::Int
        } else {
            IntKind::UInt
        })
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-051
/// The width of the bit-field whose value `e` is: a read of one, or an assignment, compound
/// assignment, increment or decrement of one, or a comma expression ending in one (their value
/// has the bit-field's type, as GCC and Clang take it); `None` for any other expression.
fn bitfield_width(e: &Expr) -> Option<u32> {
    match &e.kind {
        ExprKind::Cast(CastKind::LValueToRValue, inner)
        | ExprKind::Assign(inner, _)
        | ExprKind::CompoundAssign { lhs: inner, .. }
        | ExprKind::IncDec(_, inner) => match &inner.kind {
            ExprKind::Member {
                bitfield: Some(bf), ..
            } => Some(bf.width),
            _ => None,
        },
        ExprKind::Comma(_, last) => bitfield_width(last),
        _ => None,
    }
}

/// How a value is assigned (6.5.16.1).
enum AssignKind {
    /// The value as it is.
    Same,
    /// Converted.
    Convert,
    /// A null pointer constant to a pointer.
    Null,
    /// A pointer to a pointer (target checks).
    Pointers,
    /// Converted with a warning (`{what} makes {..} without a cast`).
    Implicit(&'static str),
    /// An error.
    Incompatible,
}

// TRLC-LINKS: REQ-TC-051
/// [`Parser::assignment_kind`] between arithmetic, record and `va_list` types and to `_Bool`.
fn plain_assignment(to: &Type, from: &Type) -> Option<AssignKind> {
    if to.is_arith() && from.is_arith() {
        return Some(AssignKind::Convert);
    }
    if matches!((&to.kind, &from.kind), (TypeKind::Record(a), TypeKind::Record(b)) if a == b) {
        return Some(AssignKind::Same);
    }
    va_list_or_bool_assignment(to, from)
}

// TRLC-LINKS: REQ-TC-051
/// [`plain_assignment`] of `va_list` to `va_list` and of a pointer to `_Bool`.
fn va_list_or_bool_assignment(to: &Type, from: &Type) -> Option<AssignKind> {
    if matches!(to.kind, TypeKind::VaList) && matches!(from.kind, TypeKind::VaList) {
        return Some(AssignKind::Same);
    }
    (to.is_bool() && from.is_pointer()).then_some(AssignKind::Convert)
}

// TRLC-LINKS: REQ-TC-051
/// Two explicit, different address spaces?
fn distinct_spaces(a: AddrSpace, b: AddrSpace) -> bool {
    a != b && a != AddrSpace::Default && b != AddrSpace::Default
}

// TRLC-LINKS: REQ-TC-051
/// The name of a floating kind.
fn float_name(k: FloatKind) -> &'static str {
    match k {
        FloatKind::Float => "float",
        FloatKind::Double => "double",
        FloatKind::LongDouble => "long double",
        FloatKind::Ext40 => "__f40",
    }
}

/// Why an expression cannot be assigned to.
enum Unassignable {
    NotLvalue,
    ArrayOrFunction,
    Const,
    ConstMember,
    Incomplete,
}

/// The binary operators: spelling, operator and precedence.
const BINOPS: &[(&str, BinOp, u8)] = &[
    ("||", BinOp::LogOr, 1),
    ("&&", BinOp::LogAnd, 2),
    ("|", BinOp::BitOr, 3),
    ("^", BinOp::BitXor, 4),
    ("&", BinOp::BitAnd, 5),
    ("==", BinOp::Eq, 6),
    ("!=", BinOp::Ne, 6),
    ("<", BinOp::Lt, 7),
    (">", BinOp::Gt, 7),
    ("<=", BinOp::Le, 7),
    (">=", BinOp::Ge, 7),
    ("<<", BinOp::Shl, 8),
    (">>", BinOp::Shr, 8),
    ("+", BinOp::Add, 9),
    ("-", BinOp::Sub, 9),
    ("*", BinOp::Mul, 10),
    ("/", BinOp::Div, 10),
    ("%", BinOp::Rem, 10),
];

/// The operators of the compound assignments (`op=`).
const COMPOUND_OPS: &[BinOp] = &[
    BinOp::Mul,
    BinOp::Div,
    BinOp::Rem,
    BinOp::Add,
    BinOp::Sub,
    BinOp::Shl,
    BinOp::Shr,
    BinOp::BitAnd,
    BinOp::BitXor,
    BinOp::BitOr,
];

// TRLC-LINKS: REQ-TC-051
/// The result type of `?:` when both operands have it: void, the same record or `va_list`.
fn cond_same_type(a: &Type, b: &Type) -> Option<Type> {
    if a.is_void() && b.is_void() {
        return Some(Type::void());
    }
    if matches!((&a.kind, &b.kind), (TypeKind::Record(x), TypeKind::Record(y)) if x == y) {
        return Some(a.unqual());
    }
    let va_list = matches!(a.kind, TypeKind::VaList) && matches!(b.kind, TypeKind::VaList);
    va_list.then(|| a.clone())
}

// TRLC-LINKS: REQ-TC-051
/// One operand a pointer and the other an integer?
fn is_pointer_and_integer(a: &Type, b: &Type) -> bool {
    let pi = a.is_pointer() && b.is_integer();
    pi || (a.is_integer() && b.is_pointer())
}

// TRLC-LINKS: REQ-TC-051
/// Both pointer targets compatible because one is `void` and the other not a function?
fn void_pointer_pair(tp: &Type, fp: &Type) -> bool {
    let to_void = tp.is_void() && !fp.is_function();
    to_void || (fp.is_void() && !tp.is_function())
}

// TRLC-LINKS: REQ-TC-051
/// The error of pointer arithmetic `op` with the pointer on the left (`left_pointer`) or right
/// and the other operand `i`, if any.
fn pointer_arith_error(op: BinOp, left_pointer: bool, i: &Expr) -> Option<&'static str> {
    let sub = op == BinOp::Sub;
    if sub && !left_pointer {
        return Some("invalid operands to binary - (integer minus pointer)");
    }
    if !i.ty.is_integer() {
        return Some("invalid operands to pointer arithmetic");
    }
    (sub && i.ty.is_pointer()).then_some("invalid operands to binary -")
}

// TRLC-LINKS: REQ-TC-051
/// A bit-field member?
fn is_bitfield(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::Member {
            bitfield: Some(_),
            ..
        }
    )
}

// TRLC-LINKS: REQ-TC-051
/// A call with `n` arguments to `ft` has the wrong number for its prototype?
fn bad_argument_count(ft: &FuncType, n: usize) -> bool {
    let too_many = !ft.variadic && n > ft.params.len();
    ft.prototype && (n < ft.params.len() || too_many)
}

// TRLC-LINKS: REQ-TC-051
/// Fixed-point constant `v` saturated to `bits` of kind `k`?
fn fixed_saturated(k: FixedKind, bits: i128, v: f64) -> bool {
    let high = bits == k.max_bits() && v * 2f64.powi(k.fbits() as i32) > k.max_bits() as f64 + 0.5;
    high || bits == k.min_bits() && v < k.to_f64(k.min_bits())
}

// TRLC-LINKS: REQ-TC-051
/// A character constant `v` with encoding `enc` (`unsigned int` for `u` and `U`).
fn char_constant(v: i64, enc: Encoding, loc: Loc) -> Expr {
    let t = match enc {
        Encoding::Utf16 | Encoding::Utf32 => Type::int(IntKind::UInt),
        _ => Type::int_(),
    };
    let v = if t.int_kind() == Some(IntKind::UInt) {
        v as u32 as i64
    } else {
        v as i32 as i64
    };
    int_const(v, t, loc)
}

/// The state of a `_Generic` selection.
struct GenericSel {
    /// The type of the controlling expression.
    cty: Type,
    chosen: Option<Expr>,
    default: Option<Expr>,
    /// The association types so far.
    seen: Vec<Type>,
}

// TRLC-LINKS: REQ-TC-051
/// The candidate types of an integer constant (6.4.4.1p5), in order.
fn literal_candidates(lit: &crate::literal::IntLiteral) -> &'static [IntKind] {
    use IntKind::*;
    if lit.unsigned {
        return unsigned_candidates(lit.longs);
    }
    match (lit.longs, lit.decimal) {
        (0, true) => &[Int, Long, LongLong],
        (0, false) => &[Int, UInt, Long, ULong, LongLong, ULongLong],
        (1, true) => &[Long, LongLong],
        (1, false) => &[Long, ULong, LongLong, ULongLong],
        (_, true) => &[LongLong],
        (_, false) => &[LongLong, ULongLong],
    }
}

// TRLC-LINKS: REQ-TC-051
/// [`literal_candidates`] with a `u` suffix and `longs` `l` suffixes.
fn unsigned_candidates(longs: u8) -> &'static [IntKind] {
    use IntKind::*;
    match longs {
        0 => &[UInt, ULong, ULongLong],
        1 => &[ULong, ULongLong],
        _ => &[ULongLong],
    }
}

// TRLC-LINKS: REQ-TC-051
/// The type a builtin parameter kind converts its argument to, if it converts.
fn param_type(p: Param) -> Option<Type> {
    match p {
        Param::Int => Some(Type::int_()),
        Param::UInt => Some(Type::int(IntKind::UInt)),
        Param::Long => Some(Type::int(IntKind::Long)),
        Param::Float => Some(Type::float(FloatKind::Float)),
        Param::F40 => Some(Type::float(FloatKind::Ext40)),
        Param::Fract | Param::Accum => Some(fixed_type(p == Param::Accum)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-051
/// The result type of a builtin (other than [`Ret::Arg0`]).
fn ret_type(r: Ret) -> Type {
    match r {
        Ret::Void => Type::void(),
        Ret::UInt => Type::int(IntKind::UInt),
        Ret::Long => Type::int(IntKind::Long),
        Ret::Int | Ret::TypeArg | Ret::Arg0 => Type::int_(),
        _ => arith_ret_type(r),
    }
}

// TRLC-LINKS: REQ-TC-051
/// [`ret_type`] of the floating and fixed-point results.
fn arith_ret_type(r: Ret) -> Type {
    match r {
        Ret::Float => Type::float(FloatKind::Float),
        Ret::F40 => Type::float(FloatKind::Ext40),
        Ret::Fract => fixed_type(false),
        _ => fixed_type(true),
    }
}

// TRLC-LINKS: REQ-TC-051
/// The type of a floating constant with suffix `s`.
fn suffix_kind(s: FloatSuffix) -> FloatKind {
    match s {
        FloatSuffix::F => FloatKind::Float,
        FloatSuffix::None => FloatKind::Double,
        FloatSuffix::L => FloatKind::LongDouble,
        FloatSuffix::W => FloatKind::Ext40,
    }
}

// TRLC-LINKS: REQ-TC-051, REQ-TC-1622
/// The type of a member declared as `t` of a structure or union with the qualifiers `q`
/// (6.5.2.3p3). The elements of an array have them too (6.7.3p9); their address space follows
/// from the array's.
fn member_type(t: &Type, q: Quals) -> Type {
    let mut out = t.qualified(Quals {
        is_restrict: false,
        ..q
    });
    if let TypeKind::Array(e, _) = &mut out.kind {
        let space = AddrSpace::Default;
        **e = member_type(e, Quals { space, ..q });
    }
    out
}

// TRLC-LINKS: REQ-TC-1526
/// Whether one of the pointer targets `a` and `b` is a native 40-bit object and the other is
/// not one of the same kind: seen through arrays (a pointer to an array of them) and through
/// further pointers (a pointer to a pointer to one).
fn native40_mismatch(a: &Type, b: &Type) -> bool {
    fn element(t: &Type) -> &Type {
        match &t.kind {
            TypeKind::Array(e, _) if !t.quals.space.native40() => element(e),
            _ => t,
        }
    }
    let (a, b) = (element(a), element(b));
    let (sa, sb) = (a.quals.space, b.quals.space);
    if sa != sb && (sa.native40() || sb.native40()) {
        return true;
    }
    match (a.pointee(), b.pointee()) {
        (Some(x), Some(y)) => native40_mismatch(x, y),
        _ => false,
    }
}
