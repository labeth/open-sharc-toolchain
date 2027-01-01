// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! IR verifier: structural rules, typing rules per opcode, and SSA dominance.

use crate::ir::*;
use std::collections::BTreeSet;

/// A verification failure with its location.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyError {
    pub func: String,
    pub block: Option<u32>,
    pub msg: String,
}

impl std::fmt::Display for VerifyError {
    // TRLC-LINKS: REQ-TC-450
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self.block {
            Some(b) => write!(f, "@{} bb{}: {}", self.func, b, self.msg),
            None => write!(f, "@{}: {}", self.func, self.msg),
        }
    }
}

impl std::error::Error for VerifyError {}

// TRLC-LINKS: REQ-TC-450
/// Arithmetic types allowed for `add`/`sub`/`mul`.
fn arith_ty(t: Type) -> bool {
    !matches!(t, Type::I1 | Type::Acc | Type::Ptr(_) | Type::Circ(_))
}

// TRLC-LINKS: REQ-TC-450
fn int_like(t: Type) -> bool {
    matches!(
        t.lane(),
        Type::I32 | Type::U32 | Type::I64 | Type::U64 | Type::I1
    )
}

// TRLC-LINKS: REQ-TC-450
/// True if `conv` from `a` to `b` is defined (see `interp::convert`).
pub fn conv_ok(a: Type, b: Type) -> bool {
    use Type::*;
    let num = |t: Type| matches!(t, I1 | I32 | U32 | I64 | U64 | F32 | F40 | F64);
    match (a, b) {
        (_, I1) => a.is_int(),
        (I1, _) => b.is_int(),
        _ if num(a) && num(b) => true,
        (Q31 | UQ32, F32 | F40 | F64 | I32) | (F32 | F40 | F64 | I32, Q31 | UQ32) => true,
        // (N40: the memory form of a 40-bit float and the float, the same bits)
        (Q31, UQ32) | (UQ32, Q31) | (N40, F40) | (F40, N40) => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-450
/// True if `bitcast` from `a` to `b` is defined: equal word count, no acc/circ.
pub fn bitcast_ok(a: Type, b: Type) -> bool {
    let bad = |t: Type| {
        matches!(
            t,
            Type::Acc | Type::Circ(_) | Type::I1 | Type::F40 | Type::N40
        )
    };
    !bad(a) && !bad(b) && a.words() == b.words()
}

/// The checker of one function: its module, the function and the block being checked.
struct Ck<'a> {
    m: &'a Module,
    f: &'a Function,
    block: Option<u32>,
}

type VResult<T = ()> = Result<T, VerifyError>;

impl Ck<'_> {
    // TRLC-LINKS: REQ-TC-450
    fn err<T>(&self, msg: impl Into<String>) -> VResult<T> {
        Err(VerifyError {
            func: self.f.name.clone(),
            block: self.block,
            msg: msg.into(),
        })
    }
    // TRLC-LINKS: REQ-TC-450
    fn ty(&self, v: Value) -> VResult<Type> {
        match self.f.values.get(v.0 as usize) {
            Some(t) => Ok(*t),
            None => self.err(format!("{} out of range", v)),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn target(&self, t: &Target) -> VResult {
        if t.block.0 == 0 {
            return self.err("branch to the entry block");
        }
        let b = match self.f.blocks.get(t.block.0 as usize) {
            Some(b) => b,
            None => return self.err(format!("no block {}", t.block)),
        };
        if b.params.len() != t.args.len() {
            return self.err(format!(
                "{} takes {} arguments, got {}",
                t.block,
                b.params.len(),
                t.args.len()
            ));
        }
        for (p, a) in b.params.iter().zip(&t.args) {
            if self.ty(*p)? != self.ty(*a)? {
                return self.err(format!("argument {} to {} has the wrong type", a, t.block));
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-450
    /// The typing rules of one instruction.
    fn inst(&self, i: &Inst) -> VResult {
        let a: Vec<Type> = i
            .args
            .iter()
            .map(|v| self.ty(*v))
            .collect::<Result<_, _>>()?;
        self.result_ok(i)?;
        self.sat_rnd_vol_ok(i)?;
        self.compare_flags_ok(i)?;
        self.nomem_sub_ok(i)?;
        OpCk { ck: self, i, a }.check()
    }
    // TRLC-LINKS: REQ-TC-450
    /// A result comes with its type, and the value has that type.
    fn result_ok(&self, i: &Inst) -> VResult {
        if i.result.is_some() != i.ty.is_some() {
            return self.err("result and type must come together");
        }
        match (i.result, i.ty) {
            (Some(r), Some(t)) if self.ty(r)? != t => {
                self.err(format!("{} declared with two types", r))
            }
            _ => Ok(()),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    /// `.sat`/`.rnd` and `.vol` only on the operations that take them.
    fn sat_rnd_vol_ok(&self, i: &Inst) -> VResult {
        use Opcode::*;
        if (i.flags.sat || i.flags.rnd) && !matches!(i.op, Add | Sub | Mul | Neg | Abs | AccMac) {
            return self.err(format!("{} takes no .sat/.rnd", i.op.name()));
        }
        if i.flags.vol && !matches!(i.op, Load | Store) {
            return self.err(".vol is only for load and store");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    /// `.vector_for` and `.streams` only on compares.
    fn compare_flags_ok(&self, i: &Inst) -> VResult {
        if (i.flags.vector_for || i.flags.streams) && i.op != Opcode::Cmp {
            return self.err(".vector_for and .streams are only for loop comparisons");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    /// `.nomem` only on calls, `.sub` only on `acc.mac`.
    fn nomem_sub_ok(&self, i: &Inst) -> VResult {
        if i.flags.nomem && i.op != Opcode::Call {
            return self.err(".nomem is only for call");
        }
        if i.flags.sub && i.op != Opcode::AccMac {
            return self.err(".sub is only for acc.mac");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    /// The rules of a block terminator.
    fn term(&self, t: &Term) -> VResult {
        match t {
            Term::Br(t) => self.target(t),
            Term::CondBr(c, x, y) => self.cond_br(*c, (x, y)),
            Term::Switch(v, d, cs) => self.switch(*v, d, cs),
            Term::Ret(r) => self.ret(*r),
            Term::Unreachable | Term::Open => Ok(()),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn cond_br(&self, c: Value, targets: (&Target, &Target)) -> VResult {
        if self.ty(c)? != Type::I1 {
            return self.err("cbr condition must be i1");
        }
        self.target(targets.0)?;
        self.target(targets.1)
    }
    // TRLC-LINKS: REQ-TC-450
    fn switch(&self, v: Value, d: &Target, cs: &[(i64, Target)]) -> VResult {
        if !matches!(self.ty(v)?, Type::I32 | Type::U32) {
            return self.err("switch on a 32-bit integer");
        }
        self.target(d)?;
        let mut seen = BTreeSet::new();
        for (k, t) in cs {
            if !seen.insert(*k) {
                return self.err(format!("duplicate case {}", k));
            }
            self.target(t)?;
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn ret(&self, r: Option<Value>) -> VResult {
        let t = match r {
            Some(v) => Some(self.ty(v)?),
            None => None,
        };
        if t != self.f.sig.ret {
            return self.err("return type mismatch");
        }
        Ok(())
    }
}

/// One instruction under check, with its operand types.
struct OpCk<'c, 'a> {
    ck: &'c Ck<'a>,
    i: &'c Inst,
    a: Vec<Type>,
}

impl OpCk<'_, '_> {
    // TRLC-LINKS: REQ-TC-450
    fn err<T>(&self, msg: impl Into<String>) -> VResult<T> {
        self.ck.err(msg)
    }
    // TRLC-LINKS: REQ-TC-450
    /// The operation takes `k` operands.
    fn want_args(&self, k: usize) -> VResult {
        let n = self.i.args.len();
        if n != k {
            self.err(format!(
                "{} takes {} operands, got {}",
                self.i.op.name(),
                k,
                n
            ))
        } else {
            Ok(())
        }
    }
    // TRLC-LINKS: REQ-TC-450
    /// The result type, which the operation needs.
    fn need_rt(&self) -> VResult<Type> {
        match self.i.ty {
            Some(t) => Ok(t),
            None => self.err(format!("{} needs a result", self.i.op.name())),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    /// Every operand has type `t`.
    fn same(&self, t: Type) -> VResult {
        for (k, x) in self.a.iter().enumerate() {
            if *x != t {
                return self.err(format!(
                    "operand {} of {} is {}, expected {}",
                    k,
                    self.i.op.name(),
                    x,
                    t
                ));
            }
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    /// `k` operands of the result type `t` (returned).
    fn uniform(&self, k: usize) -> VResult<Type> {
        self.want_args(k)?;
        let t = self.need_rt()?;
        self.same(t)?;
        Ok(t)
    }
    // TRLC-LINKS: REQ-TC-450
    /// "<op> on <t>".
    fn bad_type<T>(&self, t: Type) -> VResult<T> {
        self.err(format!("{} on {}", self.i.op.name(), t))
    }
    // TRLC-LINKS: REQ-TC-450
    /// The typing rules of the opcode, by group.
    fn check(&self) -> VResult {
        use Opcode::*;
        match self.i.op {
            Const | Addr | Stack => self.leaf(),
            Add | Sub | Mul | Div | Rem | Neg | Abs | Min | Max | Clip => self.arith(),
            And | Or | Xor | Not | Shl | Shr | Rotl | Clz | Sqrt | Copysign | Scalb => self.bits(),
            Cmp | Select | Conv | Bitcast | Load | Store | PtrAdd | PtrDiff => self.value(),
            CircNew | CircAdd | CircPtr | AccZero | AccMac | AccRnd | AccSat | AccGet | VSplat
            | VBuild | VGet => self.dsp(),
            Call | CallInd | Intrin => self.call(),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn leaf(&self) -> VResult {
        self.want_args(0)?;
        match self.i.op {
            Opcode::Const => self.konst(),
            Opcode::Addr => self.addr(),
            _ => self.stack(),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn konst(&self) -> VResult {
        let t = self.need_rt()?;
        if !matches!(self.i.imm, Imm::Int(_))
            || matches!(t, Type::Acc | Type::Circ(_) | Type::V2(_))
        {
            return self.err("bad const");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn addr(&self) -> VResult {
        let s = match &self.i.imm {
            Imm::Sym(s, _) => s,
            _ => return self.err("addr needs a symbol"),
        };
        let sp = match self.ck.m.space_of(s) {
            Some(sp) => sp,
            None => return self.err(format!("unknown symbol @{}", s)),
        };
        if self.need_rt()? != Type::Ptr(sp) {
            return self.err(format!("addr @{} must have type ptr.{}", s, sp.name()));
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn stack(&self) -> VResult {
        if self.need_rt()? != Type::Ptr(Space::Dm) || !matches!(self.i.imm, Imm::Int(k) if k > 0) {
            return self.err("stack needs a positive word count and type ptr.dm");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn arith(&self) -> VResult {
        use Opcode::*;
        match self.i.op {
            Add | Sub | Mul => self.add_sub_mul(),
            Div | Rem => self.div_rem(),
            Neg | Abs => self.neg_abs(),
            Min | Max => self.min_max(),
            _ => self.clip(),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn add_sub_mul(&self) -> VResult {
        let t = self.uniform(2)?;
        if !arith_ty(t) {
            return self.bad_type(t);
        }
        if self.i.flags.sat && !matches!(t.lane(), Type::I32 | Type::U32 | Type::Q31 | Type::UQ32) {
            return self.err(".sat needs a 32-bit integer or fractional type");
        }
        self.mul_flags(t)
    }
    // TRLC-LINKS: REQ-TC-450
    /// `.rnd` only on a fractional `mul`, and `mul.sat` only on fractional types.
    fn mul_flags(&self, t: Type) -> VResult {
        let is_mul = self.i.op == Opcode::Mul;
        if self.i.flags.rnd && !(is_mul && t.lane().is_fract()) {
            return self.err(".rnd is only for fractional mul");
        }
        if self.i.flags.sat && is_mul && !t.lane().is_fract() {
            return self.err("mul.sat is only for fractional types");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn div_rem(&self) -> VResult {
        let t = self.uniform(2)?;
        let ok = matches!(t, Type::I32 | Type::U32 | Type::I64 | Type::U64)
            || (self.i.op == Opcode::Div && t.is_float());
        if !ok {
            return self.bad_type(t);
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn neg_abs(&self) -> VResult {
        let t = self.uniform(1)?;
        if !arith_ty(t) || matches!(t.lane(), Type::U32 | Type::U64 | Type::UQ32) {
            return self.bad_type(t);
        }
        if self.i.flags.sat && !matches!(t.lane(), Type::I32 | Type::Q31) {
            return self.err(".sat needs i32 or q31");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn min_max(&self) -> VResult {
        let t = self.uniform(2)?;
        if !arith_ty(t) {
            return self.bad_type(t);
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn clip(&self) -> VResult {
        let t = self.uniform(2)?;
        if !matches!(t.lane(), Type::I32 | Type::Q31 | Type::F32) {
            return self.err("clip on i32, q31 or f32");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn bits(&self) -> VResult {
        use Opcode::*;
        match self.i.op {
            And | Or | Xor | Not => self.logic(),
            Shl | Shr | Rotl => self.shift(),
            Clz => self.clz(),
            Sqrt | Copysign => self.sqrt_copysign(),
            _ => self.scalb(),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn logic(&self) -> VResult {
        let t = self.uniform(if self.i.op == Opcode::Not { 1 } else { 2 })?;
        if !(int_like(t) || t.lane().is_fract()) {
            return self.bad_type(t);
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn shift(&self) -> VResult {
        self.want_args(2)?;
        let t = self.need_rt()?;
        let a = &self.a;
        if a[0] != t || a[1] != Type::I32 {
            return self.err(format!("{} takes ({}, i32)", self.i.op.name(), t));
        }
        let ok = matches!(t.lane(), Type::I32 | Type::U32 | Type::Q31 | Type::UQ32)
            || (self.i.op != Opcode::Rotl && matches!(t, Type::I64 | Type::U64));
        if !ok {
            return self.bad_type(t);
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn clz(&self) -> VResult {
        self.want_args(1)?;
        let t = self.need_rt()?;
        if !matches!(self.a[0], Type::I32 | Type::U32) || t != Type::I32 {
            return self.err("clz takes a 32-bit integer and gives i32");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    /// sqrt on scalar floats, copysign also on float vectors.
    fn sqrt_copysign(&self) -> VResult {
        let sqrt = self.i.op == Opcode::Sqrt;
        let t = self.uniform(if sqrt { 1 } else { 2 })?;
        let ok = if sqrt {
            t.is_float()
        } else {
            t.lane().is_float()
        };
        if !ok {
            return self.err(format!("{} on floats", self.i.op.name()));
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn scalb(&self) -> VResult {
        self.want_args(2)?;
        if (self.need_rt()?, &self.a[..]) != (Type::F32, &[Type::F32, Type::I32][..]) {
            return self.err("scalb takes f32, i32 and gives f32");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn value(&self) -> VResult {
        use Opcode::*;
        match self.i.op {
            Cmp | Select => self.cmp_select(),
            Conv | Bitcast => self.conv_bitcast(),
            Load | Store => self.load_store(),
            _ => self.ptr_arith(),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn cmp_select(&self) -> VResult {
        if self.i.op == Opcode::Cmp {
            self.cmp()
        } else {
            self.select()
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn cmp(&self) -> VResult {
        self.want_args(2)?;
        if self.need_rt()? != Type::I1 || !matches!(self.i.imm, Imm::Cond(_)) {
            return self.err("cmp needs a condition and gives i1");
        }
        let a = &self.a;
        if a[0] != a[1] || matches!(a[0], Type::Acc | Type::Circ(_) | Type::V2(_)) {
            return self.err("cmp operands must be equal scalar types");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn select(&self) -> VResult {
        self.want_args(3)?;
        let t = self.need_rt()?;
        let a = &self.a;
        if a[0] != Type::I1 || a[1] != t || a[2] != t {
            return self.err("select takes (i1, T, T) -> T");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn conv_bitcast(&self) -> VResult {
        self.want_args(1)?;
        let t = self.need_rt()?;
        let from = self.a[0];
        if self.i.op == Opcode::Conv {
            if !conv_ok(from, t) {
                return self.err(format!("no conv from {} to {}", from, t));
            }
        } else if !bitcast_ok(from, t) {
            return self.err(format!("no bitcast from {} to {}", from, t));
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn load_store(&self) -> VResult {
        if self.i.op == Opcode::Load {
            self.want_args(1)?;
            self.need_rt()?;
            if !matches!(self.a[0], Type::Ptr(_)) {
                return self.err("load needs a pointer");
            }
            return Ok(());
        }
        self.want_args(2)?;
        if self.i.ty.is_some() || !matches!(self.a[0], Type::Ptr(_)) {
            return self.err("store takes (ptr, value) and has no result");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn ptr_arith(&self) -> VResult {
        self.want_args(2)?;
        if self.i.op == Opcode::PtrAdd {
            return self.ptr_add();
        }
        let a = &self.a;
        if !matches!(a[0], Type::Ptr(_)) || a[0] != a[1] || self.need_rt()? != Type::I32 {
            return self.err("ptrdiff takes (ptr, ptr) -> i32");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn ptr_add(&self) -> VResult {
        let t = self.need_rt()?;
        let a = &self.a;
        if !matches!(a[0], Type::Ptr(_)) || a[0] != t || a[1] != Type::I32 {
            return self.err("ptradd takes (ptr, i32) -> ptr");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    /// Circular buffers, the accumulator and two-lane vectors.
    fn dsp(&self) -> VResult {
        use Opcode::*;
        match self.i.op {
            CircNew | CircAdd | CircPtr => self.circ(),
            AccZero | AccMac => self.acc_zero_mac(),
            AccRnd | AccSat | AccGet => self.acc_unary(),
            _ => self.vector(),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn circ(&self) -> VResult {
        match self.i.op {
            Opcode::CircNew => self.circ_new(),
            Opcode::CircAdd => self.circ_add(),
            _ => self.circ_ptr(),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn circ_new(&self) -> VResult {
        self.want_args(3)?;
        let s = match self.need_rt()? {
            Type::Circ(s) => s,
            _ => return self.err("circ.new gives a circ"),
        };
        let a = &self.a;
        if a[0] != Type::Ptr(s) || a[1] != Type::I32 || a[2] != Type::Ptr(s) {
            return self.err("circ.new takes (base ptr, i32 length, ptr)");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn circ_add(&self) -> VResult {
        self.want_args(2)?;
        let t = self.need_rt()?;
        let a = &self.a;
        if !matches!(t, Type::Circ(_)) || a[0] != t || a[1] != Type::I32 {
            return self.err("circ.add takes (circ, i32) -> circ");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn circ_ptr(&self) -> VResult {
        self.want_args(1)?;
        match (self.a[0], self.need_rt()?) {
            (Type::Circ(s), Type::Ptr(p)) if s == p => Ok(()),
            _ => self.err("circ.ptr takes circ.S -> ptr.S"),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn acc_zero_mac(&self) -> VResult {
        if self.i.op == Opcode::AccMac {
            return self.acc_mac();
        }
        self.want_args(0)?;
        if self.need_rt()? != Type::Acc {
            return self.err("acc.zero gives acc");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn acc_mac(&self) -> VResult {
        self.want_args(3)?;
        let w32 = |t: Type| matches!(t, Type::I32 | Type::U32 | Type::Q31 | Type::UQ32);
        let a = &self.a;
        let rt = self.need_rt()?;
        let words = w32(a[1]) && w32(a[2]);
        if rt != Type::Acc || a[0] != Type::Acc || !words {
            return self.err("acc.mac takes (acc, w32, w32) -> acc");
        }
        self.acc_mac_mods()
    }
    // TRLC-LINKS: REQ-TC-450
    fn acc_mac_mods(&self) -> VResult {
        if !matches!(self.i.imm, Imm::Mul(_)) {
            return self.err("acc.mac needs a format suffix");
        }
        if self.i.flags.sat {
            return self.err("acc.mac takes no .sat (use acc.sat)");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn acc_unary(&self) -> VResult {
        self.want_args(1)?;
        let t = self.need_rt()?;
        if self.i.op == Opcode::AccGet {
            return self.acc_get(t);
        }
        if t != Type::Acc || self.a[0] != Type::Acc || !matches!(self.i.imm, Imm::Mul(_)) {
            return self.err("acc.rnd/acc.sat take (acc) -> acc with a format");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn acc_get(&self, t: Type) -> VResult {
        let w32 = matches!(t, Type::I32 | Type::U32 | Type::Q31 | Type::UQ32);
        if self.a[0] != Type::Acc || !w32 || !matches!(self.i.imm, Imm::Mul(_)) {
            return self.err("acc.get takes (acc) -> w32 with a format");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn vector(&self) -> VResult {
        match self.i.op {
            Opcode::VSplat => self.vsplat(),
            Opcode::VBuild => self.vbuild(),
            _ => self.vget(),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn vsplat(&self) -> VResult {
        self.want_args(1)?;
        match self.need_rt()? {
            Type::V2(s) if s.ty() == self.a[0] => Ok(()),
            _ => self.err("vsplat takes T -> v2T"),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn vbuild(&self) -> VResult {
        self.want_args(2)?;
        match self.need_rt()? {
            Type::V2(s) if s.ty() == self.a[0] && s.ty() == self.a[1] => Ok(()),
            _ => self.err("vbuild takes (T, T) -> v2T"),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn vget(&self) -> VResult {
        self.want_args(1)?;
        match (self.a[0], self.need_rt()?, &self.i.imm) {
            (Type::V2(s), t, Imm::Int(0 | 1)) if s.ty() == t => Ok(()),
            _ => self.err("vget.<0|1> takes v2T -> T"),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn call(&self) -> VResult {
        match self.i.op {
            Opcode::Call => self.direct_call(),
            Opcode::CallInd => self.indirect_call(),
            _ => self.intrin(),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn direct_call(&self) -> VResult {
        let name = match &self.i.imm {
            Imm::Sym(s, 0) => s,
            _ => return self.err("call needs a symbol"),
        };
        let sig = match self.ck.m.sig_of(name) {
            Some(s) => s,
            None => return self.err(format!("call to unknown function @{}", name)),
        };
        self.call_args(name, sig)?;
        if self.i.ty != sig.ret {
            return self.err(format!("call @{} result type mismatch", name));
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    /// The arguments of a call of `name` match the parameters of its signature `sig`.
    fn call_args(&self, name: &str, sig: &Sig) -> VResult {
        let (n, fixed) = (self.i.args.len(), sig.params.len());
        if n < fixed || (n > fixed && !sig.variadic) {
            return self.err(format!("call @{} with {} arguments", name, n));
        }
        let a = &self.a;
        match sig.params.iter().enumerate().find(|(k, p)| a[*k] != **p) {
            Some((k, p)) => self.err(format!(
                "argument {} of call @{} has type {}, expected {}",
                k, name, a[k], p
            )),
            None => Ok(()),
        }
    }
    // TRLC-LINKS: REQ-TC-450
    fn indirect_call(&self) -> VResult {
        if self.i.args.is_empty() || self.a[0] != Type::Ptr(Space::Pm) {
            return self.err("calli needs a ptr.pm callee");
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-450
    fn intrin(&self) -> VResult {
        if !matches!(self.i.imm, Imm::Name(_)) {
            return self.err("intrin needs a name");
        }
        Ok(())
    }
}

/// The immediate dominators being computed and the reverse post-order position of each block.
struct Dom<'a> {
    idom: &'a [Option<Block>],
    order: &'a [usize],
}

impl Dom<'_> {
    // TRLC-LINKS: REQ-TC-450
    /// The new immediate dominator of a block from its predecessors with a dominator so far.
    fn new_idom(&self, preds: &[Block]) -> Option<Block> {
        let mut new: Option<Block> = None;
        for &p in preds.iter().filter(|p| self.idom[p.0 as usize].is_some()) {
            new = Some(match new {
                None => p,
                Some(x) => self.intersect(x, p),
            });
        }
        new
    }
    // TRLC-LINKS: REQ-TC-450
    /// The common dominator of `x` and `y` (the two-finger walk).
    fn intersect(&self, mut x: Block, mut y: Block) -> Block {
        while x != y {
            x = self.climb(x, self.order[y.0 as usize]);
            y = self.climb(y, self.order[x.0 as usize]);
        }
        x
    }
    // TRLC-LINKS: REQ-TC-450
    /// Walks up from `x` while its position is after `limit`.
    fn climb(&self, mut x: Block, limit: usize) -> Block {
        while self.order[x.0 as usize] > limit {
            x = self.idom[x.0 as usize].unwrap();
        }
        x
    }
}

// TRLC-LINKS: REQ-TC-450
/// Immediate dominators by the iterative algorithm of Cooper, Harvey and Kennedy
/// ("A Simple, Fast Dominance Algorithm", 2001). Unreachable blocks get `None`.
pub fn idoms(f: &Function) -> Vec<Option<Block>> {
    let rpo = f.rpo();
    let mut order = vec![usize::MAX; f.blocks.len()];
    for (i, b) in rpo.iter().enumerate() {
        order[b.0 as usize] = i;
    }
    let preds = f.preds();
    let mut idom: Vec<Option<Block>> = vec![None; f.blocks.len()];
    idom[0] = Some(Block(0));
    let mut changed = true;
    while changed {
        changed = false;
        for &b in rpo.iter().skip(1) {
            let dom = Dom {
                idom: &idom,
                order: &order,
            };
            let new = dom.new_idom(&preds[b.0 as usize]);
            changed |= new != idom[b.0 as usize];
            idom[b.0 as usize] = new;
        }
    }
    idom[0] = None;
    idom
}

// TRLC-LINKS: REQ-TC-450
/// True if block `a` dominates block `b` (given `idoms`).
pub fn dominates(idom: &[Option<Block>], a: Block, mut b: Block) -> bool {
    loop {
        if a == b {
            return true;
        }
        match idom[b.0 as usize] {
            Some(p) => b = p,
            None => return false,
        }
    }
}

// TRLC-LINKS: REQ-TC-450
/// Verifies one function in the context of its module.
pub fn verify_function(m: &Module, f: &Function) -> Result<(), VerifyError> {
    let mut ck = Ck { m, f, block: None };
    header_ok(&ck)?;
    let def_at = def_sites(&mut ck)?;
    let uses = Uses {
        def_at,
        idom: idoms(f),
        reachable: f.rpo().iter().map(|b| b.0).collect(),
    };
    for (bi, b) in f.blocks.iter().enumerate() {
        ck.block = Some(bi as u32);
        block_ok(&ck, &uses, (bi as u32, b))?;
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-450
/// A function has blocks, well-formed facts, and an entry block and attributes that match its
/// signature.
fn header_ok(ck: &Ck) -> VResult {
    let (m, f) = (ck.m, ck.f);
    if f.blocks.is_empty() {
        return ck.err("no blocks");
    }
    if let Err(e) = crate::facts::verify_function(m, f) {
        return ck.err(e);
    }
    let entry: Vec<Type> = f.blocks[0].params.iter().map(|v| f.ty(*v)).collect();
    if entry != f.sig.params {
        return ck.err("entry block parameters differ from the signature");
    }
    if f.sig.variadic != f.attrs.variadic {
        return ck.err("variadic attribute differs from the signature");
    }
    Ok(())
}

/// The definition site of each value: block and position (0 for block parameters, k + 1 for
/// the k-th instruction).
type DefSites = Vec<Option<(u32, usize)>>;

// TRLC-LINKS: REQ-TC-450
/// The definition sites of every value; each value is defined once.
fn def_sites(ck: &mut Ck) -> VResult<DefSites> {
    let f = ck.f;
    let mut def_at: DefSites = vec![None; f.values.len()];
    for (bi, b) in f.blocks.iter().enumerate() {
        ck.block = Some(bi as u32);
        let results = b
            .insts
            .iter()
            .enumerate()
            .filter_map(|(k, i)| Some((i.result?, k + 1)));
        let defs = b.params.iter().map(|p| (*p, 0)).chain(results);
        for (v, pos) in defs {
            define(ck, &mut def_at, (v, (bi as u32, pos)))?;
        }
    }
    Ok(def_at)
}

// TRLC-LINKS: REQ-TC-450
/// Records the definition of `v` at `at` (block, position).
fn define(ck: &Ck, def_at: &mut DefSites, (v, at): (Value, (u32, usize))) -> VResult {
    match def_at.get_mut(v.0 as usize) {
        None => ck.err(format!("{} out of range", v)),
        Some(Some(_)) => ck.err(format!("{} defined twice", v)),
        Some(slot) => {
            *slot = Some(at);
            Ok(())
        }
    }
}

/// What SSA dominance of the uses needs: definition sites, dominators and reachable blocks.
struct Uses {
    def_at: DefSites,
    idom: Vec<Option<Block>>,
    reachable: BTreeSet<u32>,
}

impl Uses {
    // TRLC-LINKS: REQ-TC-450
    /// `v`, used at `at` (block, position), is defined, and its definition dominates the use
    /// (uses in unreachable blocks are not checked).
    fn check(&self, ck: &Ck, v: Value, at: (u32, usize)) -> VResult {
        let (b, pos) = at;
        let (db, dp) = match self.def_at.get(v.0 as usize).copied().flatten() {
            Some(d) => d,
            None => return ck.err(format!("use of undefined {}", v)),
        };
        if !self.reachable.contains(&b) {
            return Ok(());
        }
        let ok = if db == b {
            dp < pos
        } else {
            dominates(&self.idom, Block(db), Block(b))
        };
        if ok {
            Ok(())
        } else {
            ck.err(format!("{} does not dominate its use", v))
        }
    }
}

// TRLC-LINKS: REQ-TC-450, REQ-TC-1612
/// The uses and instructions of block `bb.1` (number `bb.0`), then its terminator.
fn block_ok(ck: &Ck, uses: &Uses, bb: (u32, &BlockData)) -> VResult {
    let (bi, b) = bb;
    for (k, i) in b.insts.iter().enumerate() {
        for a in &i.args {
            uses.check(ck, *a, (bi, k + 1))?;
        }
        ck.inst(i)?;
    }
    let end = b.insts.len() + 1;
    for u in b.term.uses() {
        uses.check(ck, u, (bi, end))?;
    }
    if b.term == Term::Open && uses.reachable.contains(&bi) {
        return ck.err("reachable block without a terminator");
    }
    ck.term(&b.term)
}

// TRLC-LINKS: REQ-TC-450
/// Verifies a whole module: unique symbol names, globals, and every function.
pub fn verify_module(m: &Module) -> Result<(), VerifyError> {
    // File-scope assembly lines are printed as `asm "..."` (no escapes in the text form).
    if m.asm.iter().any(|a| a.contains('"')) {
        return Err(VerifyError {
            func: "asm".into(),
            block: None,
            msg: "file-scope assembly must not contain '\"'".into(),
        });
    }
    let mut names = BTreeSet::new();
    for g in &m.globals {
        unique_name(&mut names, &g.name)?;
        global_init_ok(m, g)?;
    }
    for f in &m.funcs {
        unique_name(&mut names, &f.name)?;
    }
    for f in &m.funcs {
        verify_function(m, f)?;
    }
    verify_global_facts(m)
}

// TRLC-LINKS: REQ-TC-450
/// Adds the symbol `n` to `names`; it must not be there yet.
fn unique_name(names: &mut BTreeSet<String>, n: &str) -> VResult {
    if names.insert(n.to_string()) {
        return Ok(());
    }
    Err(VerifyError {
        func: n.to_string(),
        block: None,
        msg: "symbol defined twice".into(),
    })
}

// TRLC-LINKS: REQ-TC-450
/// A global's initializer has one word per word of the global and refers to known symbols.
fn global_init_ok(m: &Module, g: &Global) -> VResult {
    let Some(init) = &g.init else {
        return Ok(());
    };
    let err = |msg: String| VerifyError {
        func: g.name.clone(),
        block: None,
        msg,
    };
    if init.len() != g.words as usize {
        let msg = format!(
            "initializer has {} words, global has {}",
            init.len(),
            g.words
        );
        return Err(err(msg));
    }
    let unknown = init.iter().find_map(|w| match w {
        InitWord::Addr(s, _) if m.space_of(s).is_none() => Some(s),
        _ => None,
    });
    match unknown {
        Some(s) => Err(err(format!("initializer refers to unknown @{}", s))),
        None => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-434
/// The facts of every global ([`crate::facts::verify_global`]).
fn verify_global_facts(m: &Module) -> Result<(), VerifyError> {
    m.globals.iter().try_for_each(|g| {
        crate::facts::verify_global(m, g).map_err(|msg| VerifyError {
            func: g.name.clone(),
            block: None,
            msg,
        })
    })
}
