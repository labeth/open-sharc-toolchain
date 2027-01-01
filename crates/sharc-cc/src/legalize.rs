// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! IR-to-IR legalization: operations without a short SHARC sequence become calls to the
//! run-time helpers listed in docs/abi.md. The result has the same semantics as the input
//! when the helpers implement `sir::interp` semantics (checked by `helpers_host` in tests).

use sir::build::Builder;
use sir::*;

/// A fixed-arity signature with these parameter and result types.
// TRLC-LINKS: REQ-TC-217
fn sig(params: &[Type], ret: Option<Type>) -> Sig {
    Sig {
        params: params.to_vec(),
        ret,
        variadic: false,
    }
}

/// Declares the helper `name` with the signature `sig` unless the module already has it.
// TRLC-LINKS: REQ-TC-217
fn helper(m: &mut Module, name: &str, sig: Sig) {
    if m.sig_of(name).is_none() {
        m.externs.push(Extern::Func(name.to_string(), sig));
    }
}

/// Error for constructs the backend does not support yet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported(pub String);

impl std::fmt::Display for Unsupported {
    // TRLC-LINKS: REQ-TC-217
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "unsupported: {}", self.0)
    }
}

impl std::error::Error for Unsupported {}

/// The conversion helpers: name, source and result type (docs/abi.md).
const CONVS: [(&str, Type, Type); 30] = [
    ("__sharc_l2f", Type::I64, Type::F32),
    ("__sharc_ul2f", Type::U64, Type::F32),
    ("__sharc_f2l", Type::F32, Type::I64),
    ("__sharc_f2ul", Type::F32, Type::U64),
    ("__sharc_d2f", Type::F64, Type::F32),
    ("__sharc_f2d", Type::F32, Type::F64),
    ("__sharc_d2i", Type::F64, Type::I32),
    ("__sharc_d2u", Type::F64, Type::U32),
    ("__sharc_d2l", Type::F64, Type::I64),
    ("__sharc_d2ul", Type::F64, Type::U64),
    ("__sharc_i2d", Type::I32, Type::F64),
    ("__sharc_u2d", Type::U32, Type::F64),
    ("__sharc_l2d", Type::I64, Type::F64),
    ("__sharc_ul2d", Type::U64, Type::F64),
    ("__sharc_uq2f", Type::UQ32, Type::F32),
    ("__sharc_f2uq", Type::F32, Type::UQ32),
    ("__sharc_q2d", Type::Q31, Type::F64),
    ("__sharc_d2q", Type::F64, Type::Q31),
    ("__sharc_uq2d", Type::UQ32, Type::F64),
    ("__sharc_d2uq", Type::F64, Type::UQ32),
    // The 40-bit float (`x`): 64-bit integers, binary64 and the fixed-point types.
    ("__sharc_l2x", Type::I64, Type::F40),
    ("__sharc_ul2x", Type::U64, Type::F40),
    ("__sharc_x2l", Type::F40, Type::I64),
    ("__sharc_x2ul", Type::F40, Type::U64),
    ("__sharc_d2x", Type::F64, Type::F40),
    ("__sharc_x2d", Type::F40, Type::F64),
    ("__sharc_q2x", Type::Q31, Type::F40),
    ("__sharc_x2q", Type::F40, Type::Q31),
    ("__sharc_uq2x", Type::UQ32, Type::F40),
    ("__sharc_x2uq", Type::F40, Type::UQ32),
];

/// The helper of a conversion the target does not do inline (`i1` to double goes through
/// the `int` one).
// TRLC-LINKS: REQ-TC-170, REQ-TC-217
fn conv_name(from: Type, to: Type) -> Option<&'static str> {
    if native_dp() && crate::isel::dp::native_conv(from, to) {
        return None;
    }
    let from = if (from, to) == (Type::I1, Type::F64) {
        Type::I32
    } else {
        from
    };
    CONVS.iter().find(|c| (c.1, c.2) == (from, to)).map(|c| c.0)
}

// TRLC-LINKS: REQ-TC-170
/// Whether the target computes `double` addition, subtraction, multiplication, comparison
/// and the float and `int` conversions itself (SHARC+, crate::isel::dp): they stay operations.
fn native_dp() -> bool {
    crate::target::cpu().has_dp()
}

// TRLC-LINKS: REQ-TC-217
// ENGMODEL-LINKS: DO-TC-LEGAL-SIR
/// Legalizes every function of the module in place.
// TRLC-LINKS: REQ-TC-217
pub fn legalize(m: &mut Module) -> Result<(), Unsupported> {
    let small = |f: &&mut Function| f.attrs.opt_size || f.attrs.compact_calls;
    m.funcs
        .iter_mut()
        .filter(small)
        .for_each(fold_word_addresses);
    let mut funcs = std::mem::take(&mut m.funcs);
    let res = funcs.iter_mut().try_for_each(|f| legalize_func(m, f));
    m.funcs = funcs;
    res
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-217
/// Recover a direct word relocation after C++ lowering passed the address through
/// unsigned arithmetic. Do this before selection: a dead integer ADD in MIR still
/// sets flags. Only fold a round trip within one address space.
fn fold_word_addresses(f: &mut Function) {
    let defs: Defs = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| Some((i.result?, i)))
        .collect();
    let insts = f.blocks.iter().enumerate().flat_map(|(b, block)| {
        let insts = block.insts.iter().enumerate();
        insts.map(move |(k, i)| (b, k, i))
    });
    let changes: Vec<_> = insts
        .filter_map(|(b, k, i)| Some((b, k, word_address(i, &defs)?)))
        .collect();
    if changes.is_empty() {
        return;
    }
    for (b, k, imm) in changes {
        let i = &mut f.blocks[b].insts[k];
        i.op = Opcode::Addr;
        i.imm = imm;
        i.args.clear();
    }
    opt::dce(f);
}

/// The instruction that defines each value.
type Defs<'a> = std::collections::BTreeMap<Value, &'a Inst>;

// TRLC-LINKS: REQ-TC-052, REQ-TC-217
/// The symbol and offset that the cast `i` of a word to a pointer gives back.
fn word_address(i: &Inst, defs: &Defs) -> Option<Imm> {
    if i.op != Opcode::Bitcast || !matches!(i.ty, Some(Type::Ptr(_))) {
        return None;
    }
    let mut word = *defs.get(&i.args[0])?;
    if word.ty != Some(Type::U32) {
        return None;
    }
    let mut offset = 0;
    if word.op == Opcode::Add {
        let constant = defs.get(&word.args[1])?;
        let (Opcode::Const, Imm::Int(c)) = (constant.op, &constant.imm) else {
            return None;
        };
        offset = *c as i32;
        word = defs.get(&word.args[0])?;
    }
    if word.op != Opcode::Bitcast {
        return None;
    }
    let base = defs.get(&word.args[0])?;
    let (Opcode::Addr, Imm::Sym(s, n)) = (base.op, &base.imm) else {
        return None;
    };
    (base.ty == i.ty).then(|| Imm::Sym(s.clone(), i64::from((*n as i32).wrapping_add(offset))))
}

/// Moves the function out of `f`, leaving an empty placeholder.
// TRLC-LINKS: REQ-TC-217
fn take_func(f: &mut Function) -> Function {
    std::mem::replace(f, Function::new("", sig(&[], None)))
}

// TRLC-LINKS: REQ-TC-056, REQ-TC-217
fn legalize_func(m: &mut Module, f: &mut Function) -> Result<(), Unsupported> {
    // Rebuild each block's instruction list, emitting replacement sequences through a
    // builder that shares the function's value table.
    let opt_size = f.attrs.opt_size;
    // Per block: exact f32 division and square root stay calls (not inline).
    let calls: Vec<bool> = crate::isel::fdiv::inline_blocks(f)
        .into_iter()
        .map(|i| opt_size || !i)
        .collect();
    for (bi, &no_inline_fdiv) in calls.iter().enumerate() {
        let insts = std::mem::take(&mut f.blocks[bi].insts);
        let mut b = Builder {
            func: take_func(f),
            cur: Block(bi as u32),
        };
        let mut cx = Lower { m, b: &mut b };
        let res = insts
            .into_iter()
            .try_for_each(|inst| cx.lower_inst((inst, no_inline_fdiv)));
        *f = b.func;
        res?;
    }
    Ok(())
}

/// Appends `inst` as-is.
// TRLC-LINKS: REQ-TC-217
fn keep(b: &mut Builder, inst: Inst) {
    let cur = b.cur;
    b.func.block_mut(cur).insts.push(inst);
}

/// A helper call that defines a pre-existing result value.
struct HelperCall<'a> {
    name: &'a str,
    res: Option<Value>,
    ty: Option<Type>,
    args: &'a [Value],
}

impl<'a> HelperCall<'a> {
    /// The call of `name` that replaces `inst` (same result, type and arguments).
    // TRLC-LINKS: REQ-TC-217
    fn of(inst: &'a Inst, name: &'a str) -> HelperCall<'a> {
        HelperCall {
            name,
            res: inst.result,
            ty: inst.ty,
            args: &inst.args,
        }
    }
}

/// The value of `v` if a `const` defines it (in another block, or earlier in this one).
// TRLC-LINKS: REQ-TC-217
fn const_val(b: &Builder, v: Value) -> Option<i64> {
    b.func
        .blocks
        .iter()
        .flat_map(|x| x.insts.iter())
        .find_map(|i| match (i.result, i.op, &i.imm) {
            (Some(r), Opcode::Const, Imm::Int(n)) if r == v => Some(*n),
            _ => None,
        })
}

/// The run-time helper of a 64-bit division, remainder or shift (`signed`: of i64).
// TRLC-LINKS: REQ-TC-217
fn name64(op: Opcode, signed: bool) -> &'static str {
    use Opcode::*;
    match op {
        Div if signed => "__sharc_sdiv64",
        Div => "__sharc_udiv64",
        Rem if signed => "__sharc_srem64",
        Rem => "__sharc_urem64",
        Shl => "__sharc_shl64",
        Shr if signed => "__sharc_ashr64",
        _ => "__sharc_lshr64",
    }
}

/// How one instruction is legalized.
enum Lowering {
    /// Kept as it is.
    Keep,
    /// Replaced by a call of this helper with the same result and arguments.
    Helper(&'static str),
    /// Replaced by a short sequence.
    Expand(Expand),
    /// A double operation without a helper.
    Fail,
}

/// The replacement sequences of [`Lowering::Expand`].
#[derive(Clone, Copy)]
enum Expand {
    /// 64-bit division, remainder or shift by a variable amount ([`Lower::call64`]).
    Call64,
    /// 64-bit integer minimum, maximum or absolute value of this type.
    MinMax64(Type),
    /// 64-bit integer negation of this type.
    Neg64(Type),
    /// A compare of 64-bit integers or doubles.
    Cmp,
    /// Double negation, absolute value or copysign on the bits.
    F64Bits,
    /// `i1` to double through the `int` helper.
    BoolToDouble,
}

/// Whether an instruction that involves `f40` has an f40 lowering: arithmetic, compares,
/// selects, conversions from/to f32 and i32 (inline) and from/to 64-bit integers, f64 and
/// the fixed-point types (helpers, [`CONVS`]), loads and stores, call arguments and results
/// (one 40-bit register, docs/abi.md); division and square root through the helpers
/// `__sharc_fdiv40` / `__sharc_fsqrt40`.
// TRLC-LINKS: REQ-TC-217, REQ-TC-1464
fn f40_supported(inst: &Inst, arg_ty: &[Type]) -> bool {
    use Opcode::*;
    match inst.op {
        Add | Sub | Mul | Neg | Abs | Min | Max | Copysign | Cmp | Select | Load | Store
        | Const | Div | Sqrt | Call | CallInd => true,
        Conv => {
            let (from, to) = (arg_ty[0], inst.ty);
            matches!(
                (from, to),
                (
                    Type::F32 | Type::I32 | Type::U32 | Type::I1,
                    Some(Type::F40)
                ) | (
                    Type::F40,
                    Some(Type::F32 | Type::I32 | Type::U32 | Type::N40)
                ) | (Type::N40, Some(Type::F40))
            ) || to.is_some_and(|t| conv_name(from, t).is_some())
        }
        _ => false,
    }
}

/// f40 (40-bit extended float, in data registers with RND32 clear around each operation):
/// an error for an operation on f40 without a lowering.
// TRLC-LINKS: REQ-TC-217
fn check_f40(inst: &Inst, arg_ty: &[Type]) -> Result<(), Unsupported> {
    let any40 = inst.ty == Some(Type::F40) || arg_ty.contains(&Type::F40);
    if !any40 || f40_supported(inst, arg_ty) {
        return Ok(());
    }
    Err(Unsupported(format!(
        "f40 operation not supported: {}",
        text::inst_str(inst)
    )))
}

/// The lowering of an instruction (`no_inline_fdiv`: exact f32 division and square root
/// stay calls).
// TRLC-LINKS: REQ-TC-056, REQ-TC-170, REQ-TC-217
fn classify(b: &Builder, inst: &Inst, (arg_ty, no_inline_fdiv): (&[Type], bool)) -> Lowering {
    let typed = match inst.ty {
        Some(ty @ (Type::I32 | Type::U32)) => int32(inst.op, ty),
        Some(ty @ (Type::I64 | Type::U64)) => int64(b, inst, ty),
        Some(Type::F40) => f40(inst.op),
        Some(Type::F32) => f32(inst, no_inline_fdiv),
        Some(Type::F64) => f64(inst.op),
        _ => None,
    };
    typed.unwrap_or_else(|| general(inst, arg_ty))
}

/// 32-bit integer division and remainder: helper calls.
// TRLC-LINKS: REQ-TC-217
fn int32(op: Opcode, ty: Type) -> Option<Lowering> {
    use Opcode::*;
    let name = match (op, ty) {
        (Div, Type::I32) => "__sharc_sdiv",
        (Div, _) => "__sharc_udiv",
        (Rem, Type::I32) => "__sharc_srem",
        (Rem, _) => "__sharc_urem",
        _ => return None,
    };
    Some(Lowering::Helper(name))
}

/// 64-bit integers. Multiplication is inline (isel: the 32 x 32 -> 64 integer product in
/// MR), and so are shifts by a constant amount 0..=63 (isel: 32-bit shifts of the two
/// words); division, remainder and other shifts are helper calls, minimum, maximum,
/// absolute value and negation short sequences.
// TRLC-LINKS: REQ-TC-217
fn int64(b: &Builder, inst: &Inst, ty: Type) -> Option<Lowering> {
    use Opcode::*;
    let e = match inst.op {
        Shl | Shr if const_val(b, inst.args[1]).is_some_and(|k| (0..64).contains(&k)) => {
            return Some(Lowering::Keep)
        }
        Div | Rem | Shl | Shr => Expand::Call64,
        Min | Max | Abs => Expand::MinMax64(ty),
        Neg => Expand::Neg64(ty),
        _ => return None,
    };
    Some(Lowering::Expand(e))
}

/// f40 division and square root: helper calls.
// TRLC-LINKS: REQ-TC-217
fn f40(op: Opcode) -> Option<Lowering> {
    match op {
        Opcode::Div => Some(Lowering::Helper("__sharc_fdiv40")),
        Opcode::Sqrt => Some(Lowering::Helper("__sharc_fsqrt40")),
        _ => None,
    }
}

/// f32 division and square root: fast division stays, exact division and square root
/// inline (crate::isel's fdiv), except for size and outside the blocks of
/// `fdiv::inline_blocks` (`no_inline_fdiv`), where they are helper calls.
// TRLC-LINKS: REQ-TC-056, REQ-TC-217
fn f32(inst: &Inst, no_inline_fdiv: bool) -> Option<Lowering> {
    use Opcode::*;
    match inst.op {
        Div | Sqrt if inst.flags.fast => Some(Lowering::Keep),
        Div | Sqrt if !no_inline_fdiv => Some(Lowering::Keep),
        Div => Some(Lowering::Helper("__sharc_fdiv")),
        Sqrt => Some(Lowering::Helper("__sharc_fsqrt")),
        _ => None,
    }
}

/// The double arithmetic helpers.
const DOUBLE_OPS: [(Opcode, &str); 7] = [
    (Opcode::Add, "__sharc_dadd"),
    (Opcode::Sub, "__sharc_dsub"),
    (Opcode::Mul, "__sharc_dmul"),
    (Opcode::Div, "__sharc_ddiv"),
    (Opcode::Sqrt, "__sharc_dsqrt"),
    (Opcode::Min, "__sharc_dmin"),
    (Opcode::Max, "__sharc_dmax"),
];

/// Double arithmetic: inline where the target computes it (SHARC+), else a helper call;
/// negation, absolute value and copysign on the bits.
// TRLC-LINKS: REQ-TC-170, REQ-TC-217
fn f64(op: Opcode) -> Option<Lowering> {
    use Opcode::*;
    match op {
        Add | Sub | Mul if native_dp() => Some(Lowering::Keep),
        Neg | Abs | Copysign => Some(Lowering::Expand(Expand::F64Bits)),
        _ => DOUBLE_OPS
            .iter()
            .find(|d| d.0 == op)
            .map(|d| Lowering::Helper(d.1)),
    }
}

/// The lowering of the instructions no type rule took: 64-bit and double compares,
/// conversions, and an error for any other double operation.
// TRLC-LINKS: REQ-TC-170, REQ-TC-217
fn general(inst: &Inst, arg_ty: &[Type]) -> Lowering {
    use Opcode::*;
    match (inst.op, inst.ty) {
        (Cmp, _) if matches!(arg_ty[0], Type::I64 | Type::U64 | Type::F64) => {
            Lowering::Expand(Expand::Cmp)
        }
        (Select | Load | Store | Const | Bitcast | Call | CallInd, _) => Lowering::Keep,
        (Conv, Some(to)) => conv(arg_ty[0], to),
        (_, Some(Type::F64)) if inst.op != Bitcast => Lowering::Fail,
        _ => Lowering::Keep,
    }
}

/// A conversion: a helper call, `i1` to double through the `int` helper, or inline.
// TRLC-LINKS: REQ-TC-170, REQ-TC-217
fn conv(from: Type, to: Type) -> Lowering {
    if let Some(name) = conv_name(from, to) {
        return Lowering::Helper(name);
    }
    if from == Type::I1 && to == Type::F64 {
        return Lowering::Expand(Expand::BoolToDouble);
    }
    Lowering::Keep
}

/// A compare of `x` with `y` by `c`.
struct Compare {
    c: Cond,
    x: Value,
    y: Value,
}

/// The module (for helper declarations) and the builder of the block being legalized.
struct Lower<'a> {
    m: &'a mut Module,
    b: &'a mut Builder,
}

impl Lower<'_> {
    // TRLC-LINKS: REQ-TC-056, REQ-TC-170, REQ-TC-217
    fn lower_inst(&mut self, (inst, no_inline_fdiv): (Inst, bool)) -> Result<(), Unsupported> {
        let arg_ty: Vec<Type> = inst.args.iter().map(|v| self.b.ty(*v)).collect();
        check_f40(&inst, &arg_ty)?;
        match classify(self.b, &inst, (&arg_ty, no_inline_fdiv)) {
            Lowering::Keep => keep(self.b, inst),
            Lowering::Helper(name) => self.call_into(&HelperCall::of(&inst, name)),
            Lowering::Expand(e) => self.expand(&inst, e),
            Lowering::Fail => {
                return Err(Unsupported(format!("{} on f64", inst.op.name())));
            }
        }
        Ok(())
    }

    /// Emits the replacement sequence `e` of `inst`.
    // TRLC-LINKS: REQ-TC-170, REQ-TC-217
    fn expand(&mut self, inst: &Inst, e: Expand) {
        match e {
            Expand::Call64 => self.call64(inst),
            Expand::MinMax64(ty) => self.minmax64(inst, ty),
            Expand::Neg64(ty) => {
                let z = self.b.iconst(ty, 0);
                self.emit_into(inst.result.unwrap(), Opcode::Sub, &[z, inst.args[0]]);
            }
            Expand::Cmp => self.cmp(inst),
            Expand::F64Bits => self.f64_bits(inst),
            Expand::BoolToDouble => {
                let w = self.b.conv(inst.args[0], Type::I32);
                self.call_into(&HelperCall {
                    name: "__sharc_i2d",
                    res: inst.result,
                    ty: inst.ty,
                    args: &[w],
                });
            }
        }
    }

    /// Emits a call whose result is the given (pre-existing) value.
    // TRLC-LINKS: REQ-TC-217
    fn call_into(&mut self, call: &HelperCall) {
        let params: Vec<Type> = call.args.iter().map(|a| self.b.ty(*a)).collect();
        helper(self.m, call.name, sig(&params, call.ty));
        keep(
            self.b,
            Inst {
                result: call.res,
                ty: call.ty,
                op: Opcode::Call,
                flags: Flags::default(),
                imm: Imm::Sym(call.name.to_string(), 0),
                args: call.args.to_vec(),
            },
        );
    }

    /// Emits `res = op args` with a pre-existing result value.
    // TRLC-LINKS: REQ-TC-217
    fn emit_into(&mut self, res: Value, op: Opcode, args: &[Value]) {
        let t = self.b.ty(res);
        keep(
            self.b,
            Inst {
                result: Some(res),
                ty: Some(t),
                op,
                flags: Flags::default(),
                imm: Imm::None,
                args: args.to_vec(),
            },
        );
    }

    /// 64-bit division, remainder and shifts by a variable amount: run-time helper calls.
    /// One left-shift helper serves both signednesses (libsharc-rt: `u64 _sharc_shl64(u64, int)`):
    /// a signed shift goes through u64, so that the helper's declaration, made from its first
    /// call, fits every call of the module.
    // TRLC-LINKS: REQ-TC-217
    fn call64(&mut self, inst: &Inst) {
        let s = inst.ty == Some(Type::I64);
        let name = name64(inst.op, s);
        if inst.op == Opcode::Shl && s {
            let x = self.b.bitcast(inst.args[0], Type::U64);
            let n = inst.args[1];
            helper(
                self.m,
                name,
                sig(&[Type::U64, self.b.ty(n)], Some(Type::U64)),
            );
            let r = self
                .b
                .call(name, Some(Type::U64), &[x, n])
                .expect("a call with a result type has a result");
            self.emit_into(inst.result.unwrap(), Opcode::Bitcast, &[r]);
        } else {
            self.call_into(&HelperCall::of(inst, name));
        }
    }

    /// 64-bit integer minimum, maximum and absolute value: compare and select.
    // TRLC-LINKS: REQ-TC-217
    fn minmax64(&mut self, inst: &Inst, ty: Type) {
        let a0 = inst.args[0];
        let (x, y) = if inst.op == Opcode::Abs {
            let z = self.b.iconst(ty, 0);
            let n = self.b.bin(Opcode::Sub, z, a0);
            (a0, n)
        } else {
            (a0, inst.args[1])
        };
        let c = match inst.op {
            Opcode::Min => self.cmp64(Compare { c: Cond::Lt, x, y }),
            Opcode::Max => self.cmp64(Compare { c: Cond::Gt, x, y }),
            _ => {
                let z = self.b.iconst(ty, 0);
                self.cmp64(Compare {
                    c: Cond::Ge,
                    x,
                    y: z,
                })
            }
        };
        self.emit_into(inst.result.unwrap(), Opcode::Select, &[c, x, y]);
    }

    /// A compare of 64-bit integers or doubles through the helpers.
    // TRLC-LINKS: REQ-TC-170, REQ-TC-217
    fn cmp(&mut self, inst: &Inst) {
        let c = match inst.imm {
            Imm::Cond(c) => c,
            _ => unreachable!(),
        };
        let (x, y) = (inst.args[0], inst.args[1]);
        let r = if self.b.ty(x) == Type::F64 {
            self.fcmp64(Compare { c, x, y })
        } else {
            self.cmp64(Compare { c, x, y })
        };
        // Rename: res = r (via select with constant true to keep SSA simple).
        let one = self.b.iconst(Type::I1, 1);
        self.emit_into(inst.result.unwrap(), Opcode::And, &[r, one]);
    }

    /// Double negation, absolute value and copysign on the bits.
    // TRLC-LINKS: REQ-TC-217
    fn f64_bits(&mut self, inst: &Inst) {
        let b = &mut *self.b;
        let x = b.bitcast(inst.args[0], Type::U64);
        let sign = b.iconst(Type::U64, i64::MIN);
        let r = match inst.op {
            Opcode::Neg => b.bin(Opcode::Xor, x, sign),
            Opcode::Abs => {
                let mask = b.iconst(Type::U64, i64::MAX);
                b.bin(Opcode::And, x, mask)
            }
            _ => {
                let y = b.bitcast(inst.args[1], Type::U64);
                let mask = b.iconst(Type::U64, i64::MAX);
                let mx = b.bin(Opcode::And, x, mask);
                let sy = b.bin(Opcode::And, y, sign);
                b.bin(Opcode::Or, mx, sy)
            }
        };
        self.emit_into(inst.result.unwrap(), Opcode::Bitcast, &[r]);
    }

    /// Emits a 64-bit integer compare through the three-way helper; returns an i1.
    // TRLC-LINKS: REQ-TC-217
    fn cmp64(&mut self, k: Compare) -> Value {
        let b = &mut *self.b;
        let name = if b.ty(k.x) == Type::I64 {
            "__sharc_scmp64"
        } else {
            "__sharc_ucmp64"
        };
        helper(self.m, name, sig(&[b.ty(k.x), b.ty(k.y)], Some(Type::I32)));
        let r = b.call(name, Some(Type::I32), &[k.x, k.y]).unwrap();
        let z = b.iconst(Type::I32, 0);
        b.cmp(k.c, r, z)
    }

    /// Float64 compare through `__sharc_dcmp` (-1 less, 0 equal, 1 greater, 2 unordered), or
    /// kept as a compare where the target compares doubles itself (SHARC+ `COMP`).
    // TRLC-LINKS: REQ-TC-170, REQ-TC-217
    fn fcmp64(&mut self, k: Compare) -> Value {
        let b = &mut *self.b;
        if native_dp() {
            return b.cmp(k.c, k.x, k.y);
        }
        helper(
            self.m,
            "__sharc_dcmp",
            sig(&[Type::F64, Type::F64], Some(Type::I32)),
        );
        let r = b
            .call("__sharc_dcmp", Some(Type::I32), &[k.x, k.y])
            .unwrap();
        let (c, n) = match k.c {
            Cond::Eq => (Cond::Eq, 0),
            Cond::Ne => (Cond::Ne, 0),
            Cond::Lt => (Cond::Eq, -1),
            Cond::Le => (Cond::Le, 0),
            Cond::Gt => (Cond::Eq, 1),
            Cond::Ge => {
                let ru = b.bitcast(r, Type::U32);
                let two = b.iconst(Type::U32, 2);
                return b.cmp(Cond::Lt, ru, two);
            }
        };
        let z = b.iconst(Type::I32, n);
        b.cmp(c, r, z)
    }
}

/// A host implementation of a helper.
type HostFn = fn(&[Val]) -> Val;

/// Host implementations of the integer helpers.
// TRLC-LINKS: REQ-TC-217
fn int_hosts() -> Vec<(&'static str, HostFn)> {
    use sir::arith;
    use sir::interp::Val;
    vec![
        ("__sharc_sdiv", |a| {
            Val::W(arith::sdiv(a[0].w(), a[1].w()).0)
        }),
        ("__sharc_udiv", |a| {
            Val::W(arith::udiv(a[0].w(), a[1].w()).0)
        }),
        ("__sharc_srem", |a| {
            Val::W(arith::sdiv(a[0].w(), a[1].w()).1)
        }),
        ("__sharc_urem", |a| {
            Val::W(arith::udiv(a[0].w(), a[1].w()).1)
        }),
        ("__sharc_mul64", |a| Val::D(a[0].d().wrapping_mul(a[1].d()))),
        ("__sharc_sdiv64", |a| {
            Val::D(arith::sdiv64(a[0].d(), a[1].d()).0)
        }),
        ("__sharc_udiv64", |a| {
            Val::D(arith::udiv64(a[0].d(), a[1].d()).0)
        }),
        ("__sharc_srem64", |a| {
            Val::D(arith::sdiv64(a[0].d(), a[1].d()).1)
        }),
        ("__sharc_urem64", |a| {
            Val::D(arith::udiv64(a[0].d(), a[1].d()).1)
        }),
        ("__sharc_shl64", |a| Val::D(a[0].d() << (a[1].w() & 63))),
        ("__sharc_ashr64", |a| {
            Val::D(((a[0].d() as i64) >> (a[1].w() & 63)) as u64)
        }),
        ("__sharc_lshr64", |a| Val::D(a[0].d() >> (a[1].w() & 63))),
        ("__sharc_scmp64", |a| {
            Val::i32(((a[0].d() as i64).cmp(&(a[1].d() as i64))) as i32)
        }),
        ("__sharc_ucmp64", |a| {
            Val::i32((a[0].d().cmp(&a[1].d())) as i32)
        }),
    ]
}

/// Host implementations of the float, f40 and double helpers.
// TRLC-LINKS: REQ-TC-217
fn float_hosts() -> Vec<(&'static str, HostFn)> {
    use sir::arith;
    use sir::interp::Val;
    vec![
        ("__sharc_fdiv", |a| {
            Val::W(arith::f40_to_32(arith::fdiv(
                arith::f32_to_40(a[0].w()),
                arith::f32_to_40(a[1].w()),
                arith::FMode::ABI,
            )))
        }),
        ("__sharc_fsqrt", |a| {
            Val::W(arith::f40_to_32(arith::fsqrt(
                arith::f32_to_40(a[0].w()),
                arith::FMode::ABI,
            )))
        }),
        ("__sharc_fdiv40", |a| {
            Val::D(arith::fdiv(a[0].d(), a[1].d(), arith::FMode::EXT))
        }),
        ("__sharc_fsqrt40", |a| {
            Val::D(arith::fsqrt(a[0].d(), arith::FMode::EXT))
        }),
    ]
}

/// Host implementations of the double arithmetic helpers.
// TRLC-LINKS: REQ-TC-217
fn double_hosts() -> Vec<(&'static str, HostFn)> {
    use sir::arith;
    use sir::interp::Val;
    vec![
        ("__sharc_dadd", |a| {
            Val::D(arith::f64_canon(
                f64::from_bits(a[0].d()) + f64::from_bits(a[1].d()),
            ))
        }),
        ("__sharc_dsub", |a| {
            Val::D(arith::f64_canon(
                f64::from_bits(a[0].d()) - f64::from_bits(a[1].d()),
            ))
        }),
        ("__sharc_dmul", |a| {
            Val::D(arith::f64_canon(
                f64::from_bits(a[0].d()) * f64::from_bits(a[1].d()),
            ))
        }),
        ("__sharc_ddiv", |a| {
            Val::D(arith::f64_canon(
                f64::from_bits(a[0].d()) / f64::from_bits(a[1].d()),
            ))
        }),
        ("__sharc_dsqrt", |a| {
            Val::D(arith::f64_canon(f64::from_bits(a[0].d()).sqrt()))
        }),
        ("__sharc_dcmp", |a| {
            let (x, y) = (f64::from_bits(a[0].d()), f64::from_bits(a[1].d()));
            Val::i32(match x.partial_cmp(&y) {
                None => 2,
                Some(o) => o as i32,
            })
        }),
    ]
}

/// Hooks `op` (double minimum or maximum) as `name` with the interpreter's own semantics.
// TRLC-LINKS: REQ-TC-217
fn hook_double_op(it: &mut Interp, name: &str, op: Opcode) {
    it.hook(
        name,
        Box::new(move |_, _, a| {
            let inst = Inst {
                result: None,
                ty: Some(Type::F64),
                op,
                flags: Flags::default(),
                imm: Imm::None,
                args: vec![],
            };
            Ok(Some(interp::eval_pure(
                &inst,
                (a, &[Type::F64, Type::F64]),
                Type::F64,
            )))
        }),
    );
}

/// Host implementations of every helper, with `sir` semantics: used to check that
/// legalized IR computes the same as the original in the interpreter.
// TRLC-LINKS: REQ-TC-217
pub fn host_helpers(it: &mut Interp) {
    let simple = [int_hosts(), float_hosts(), double_hosts()].concat();
    for (name, f) in simple {
        it.hook(name, Box::new(move |_, _, a| Ok(Some(f(a)))));
    }
    // min/max via the interpreter's own op semantics
    hook_double_op(it, "__sharc_dmin", Opcode::Min);
    hook_double_op(it, "__sharc_dmax", Opcode::Max);
    for (name, from, to) in CONVS {
        it.hook(
            name,
            Box::new(move |_, _, a| Ok(Some(interp::convert(a[0], from, to)))),
        );
    }
}
