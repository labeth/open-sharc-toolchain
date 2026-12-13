// ENGMODEL-OWNER-UNIT: FU-TC-SIR-EGRAPH
//! The e-graph language: `egg::SymbolLang` with self-describing symbols, and the constant
//! analysis.
//!
//! Every e-node symbol names its result type after the last `:`, so the analysis and the
//! rebuild need no side tables:
//!
//! | symbol | meaning |
//! |---|---|
//! | `v12:i32` | leaf: sir value `%12` (parameter, load, call result, value of another block) |
//! | `x3:f32` | opaque pure instruction number 3 of the block (no rules; still shared) |
//! | `c42:i32` | constant word (decimal of the 32-bit pattern) |
//! | `add.sat:q31` | modelled operation `add.sat` with result type q31 |
//! | `cmp.lt:i32` | modelled compare; the type is the operand type, the result is i1 |
//! | `conv:i32>u32` | modelled conversion (`bitcast` likewise) from i32 to u32 |
//!
//! Modelled operations are exactly those with an SMT encoding in [`crate::smt`]; their
//! semantics is [`sir::interp::eval_pure`], which the encoding is tested against.

use egg::{Analysis, DidMerge, EGraph, Id, Language, SymbolLang};
use sir::interp::{eval_pure, Val};
use sir::{Cond, Flags, Imm, Inst, Opcode, Scalar, Space, Type};

// TRLC-LINKS: REQ-TC-052
/// Short type codes (no `.` or `:`, unlike sir's `ptr.dm`).
pub fn ty_code(t: Type) -> String {
    match t {
        Type::Ptr(Space::Dm) => "pdm".into(),
        Type::Ptr(Space::Pm) => "ppm".into(),
        Type::Circ(Space::Dm) => "cdm".into(),
        Type::Circ(Space::Pm) => "cpm".into(),
        Type::V2(s) => format!("v2{}", s.ty()),
        t => t.to_string(),
    }
}

/// The type codes.
const TYPE_CODES: [(&str, Type); 19] = [
    ("i1", Type::I1),
    ("i32", Type::I32),
    ("u32", Type::U32),
    ("i64", Type::I64),
    ("u64", Type::U64),
    ("q31", Type::Q31),
    ("uq32", Type::UQ32),
    ("f32", Type::F32),
    ("f40", Type::F40),
    ("f64", Type::F64),
    ("acc", Type::Acc),
    ("pdm", Type::Ptr(Space::Dm)),
    ("ppm", Type::Ptr(Space::Pm)),
    ("cdm", Type::Circ(Space::Dm)),
    ("cpm", Type::Circ(Space::Pm)),
    ("v2i32", Type::V2(Scalar::I32)),
    ("v2u32", Type::V2(Scalar::U32)),
    ("v2q31", Type::V2(Scalar::Q31)),
    ("v2f32", Type::V2(Scalar::F32)),
];

// TRLC-LINKS: REQ-TC-052
pub fn parse_ty(s: &str) -> Option<Type> {
    TYPE_CODES.iter().find(|(n, _)| *n == s).map(|(_, t)| *t)
}

// TRLC-LINKS: REQ-TC-052
/// Types whose values are one 32-bit word and which the modelled operations work on.
pub fn int_word(t: Type) -> bool {
    matches!(
        t,
        Type::I1 | Type::I32 | Type::U32 | Type::Q31 | Type::UQ32 | Type::Ptr(_)
    )
}

// TRLC-LINKS: REQ-TC-052
/// Types whose constants are kept as `c<word>` nodes (one word, bit pattern in `Imm::Int`).
pub fn const_word(t: Type) -> bool {
    int_word(t) || t == Type::F32
}

// TRLC-LINKS: REQ-TC-052
/// The `Imm::Int` a sir `const` of type `t` holds for the word `w` (as `fold_constants`).
pub fn imm_of_word(w: u32, t: Type) -> i64 {
    if t.is_signed() {
        w as i32 as i64
    } else if t == Type::I1 {
        (w & 1) as i64
    } else {
        w as i64
    }
}

// TRLC-LINKS: REQ-TC-052
pub fn const_sym(w: u32, t: Type) -> String {
    let w = if t == Type::I1 { w & 1 } else { w };
    format!("c{}:{}", w, ty_code(t))
}

/// A decoded modelled-operation symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpInfo {
    pub op: Opcode,
    pub sat: bool,
    pub rnd: bool,
    pub cond: Option<Cond>,
    /// Result type.
    pub ty: Type,
    /// Operand type of `cmp`, source type of `conv` / `bitcast`.
    pub from: Option<Type>,
}

/// What a symbol denotes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sym {
    Leaf(u32, Type),
    Opaque(u32, Type),
    Const(u32, Type),
    Op(OpInfo),
}

impl Sym {
    // TRLC-LINKS: REQ-TC-052
    pub fn ty(&self) -> Type {
        match self {
            Sym::Leaf(_, t) | Sym::Opaque(_, t) | Sym::Const(_, t) => *t,
            Sym::Op(o) => o.ty,
        }
    }
}

// TRLC-LINKS: REQ-TC-052
fn cond_of(s: &str) -> Option<Cond> {
    Cond::ALL.iter().copied().find(|c| c.name() == s)
}

/// Opcodes with an SMT encoding (on [`int_word`] types).
pub const MODELLED: [Opcode; 22] = {
    use Opcode::*;
    [
        Add, Sub, Mul, Neg, Abs, Min, Max, Clip, And, Or, Xor, Not, Shl, Shr, Rotl, Clz, Cmp,
        Select, Conv, Bitcast, PtrAdd, PtrDiff,
    ]
};

// TRLC-LINKS: REQ-TC-052
pub fn parse_sym(s: &str) -> Option<Sym> {
    let (head, tail) = s.split_once(':')?;
    let first = *head.as_bytes().first()?;
    if leaf_head(first, head) {
        return parse_leaf(first, head, tail);
    }
    parse_op(head, tail)
}

// TRLC-LINKS: REQ-TC-052
/// Whether `head` (starting with `first`) names a leaf, opaque node or constant.
fn leaf_head(first: u8, head: &str) -> bool {
    let digits = |h: &str| h[1..].bytes().all(|b| b.is_ascii_digit());
    match first {
        b'v' | b'x' => digits(head),
        b'c' => digits(head) && head.len() > 1,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-052
fn parse_leaf(first: u8, head: &str, tail: &str) -> Option<Sym> {
    let n = head[1..].parse::<u32>().ok()?;
    let t = parse_ty(tail)?;
    Some(match first {
        b'v' => Sym::Leaf(n, t),
        b'x' => Sym::Opaque(n, t),
        _ => Sym::Const(n, t),
    })
}

// TRLC-LINKS: REQ-TC-052
/// A modelled operation `name[.flag..]:types`.
fn parse_op(head: &str, tail: &str) -> Option<Sym> {
    let mut parts = head.split('.');
    let name = parts.next()?;
    let op = Opcode::from_name(name)?;
    let rest: Vec<&str> = parts.collect();
    if !MODELLED.contains(&op) {
        return None;
    }
    let mut info = OpInfo {
        op,
        sat: false,
        rnd: false,
        cond: None,
        ty: Type::I32,
        from: None,
    };
    for p in rest {
        set_flag(&mut info, p)?;
    }
    set_types(&mut info, tail)?;
    Some(Sym::Op(info))
}

// TRLC-LINKS: REQ-TC-052
fn set_flag(info: &mut OpInfo, p: &str) -> Option<()> {
    match p {
        "sat" => info.sat = true,
        "rnd" => info.rnd = true,
        c if info.op == Opcode::Cmp => info.cond = Some(cond_of(c)?),
        _ => return None,
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-052
fn set_types(info: &mut OpInfo, tail: &str) -> Option<()> {
    match info.op {
        Opcode::Cmp => {
            info.cond?;
            info.from = Some(parse_ty(tail)?);
            info.ty = Type::I1;
        }
        Opcode::Conv | Opcode::Bitcast => {
            let (a, b) = tail.split_once('>')?;
            info.from = Some(parse_ty(a)?);
            info.ty = parse_ty(b)?;
        }
        Opcode::PtrDiff => {
            info.from = Some(parse_ty(tail)?);
            info.ty = Type::I32;
        }
        _ => info.ty = parse_ty(tail)?,
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-052
pub fn op_sym(o: &OpInfo) -> String {
    let mut h = o.op.name().to_string();
    if let Some(c) = o.cond {
        h.push('.');
        h.push_str(c.name());
    }
    if o.sat {
        h.push_str(".sat");
    }
    if o.rnd {
        h.push_str(".rnd");
    }
    match o.op {
        Opcode::Cmp | Opcode::PtrDiff => format!("{}:{}", h, ty_code(o.from.unwrap())),
        Opcode::Conv | Opcode::Bitcast => {
            format!("{}:{}>{}", h, ty_code(o.from.unwrap()), ty_code(o.ty))
        }
        _ => format!("{}:{}", h, ty_code(o.ty)),
    }
}

// TRLC-LINKS: REQ-TC-104
/// The modelled-operation description of a sir instruction, if it has one: a pure opcode
/// from [`MODELLED`] on [`int_word`] types (for conversions: between i1, i32 and u32; for
/// bit casts: between one-word integer and fractional types), with no flags other than
/// `sat` and `rnd`.
pub fn model_inst(i: &Inst, arg_tys: &[Type]) -> Option<OpInfo> {
    let ty = i.ty?;
    if !base_ok(i, ty, arg_tys) {
        return None;
    }
    let (cond, from) = operand_info(i, ty, arg_tys)?;
    let info = OpInfo {
        op: i.op,
        sat: i.flags.sat,
        rnd: i.flags.rnd,
        cond,
        ty,
        from,
    };
    shape_ok(i, &info, arg_tys).then_some(info)
}

// TRLC-LINKS: REQ-TC-104
/// A modelled opcode without other flags than `sat` and `rnd`, on one-word integers.
fn base_ok(i: &Inst, ty: Type, arg_tys: &[Type]) -> bool {
    let plain = !i.flags.vol && !i.flags.sub && !i.flags.fast;
    let words = int_word(ty) && arg_tys.iter().all(|t| int_word(*t));
    MODELLED.contains(&i.op) && plain && words
}

// TRLC-LINKS: REQ-TC-104
/// A conversion or bit cast from `f` to `ty`, both of the types `ok` accepts.
fn cast_from(f: Type, ty: Type, ok: fn(Type) -> bool) -> Option<(Option<Cond>, Option<Type>)> {
    (ok(f) && ok(ty) && f != ty).then_some((None, Some(f)))
}

// TRLC-LINKS: REQ-TC-104
/// The condition and operand type of a modelled instruction (for conversions: between i1,
/// i32 and u32; for bit casts: between one-word integer and fractional types).
fn operand_info(i: &Inst, ty: Type, arg_tys: &[Type]) -> Option<(Option<Cond>, Option<Type>)> {
    match i.op {
        Opcode::Cmp => match i.imm {
            Imm::Cond(c) => Some((Some(c), Some(arg_tys[0]))),
            _ => None,
        },
        Opcode::Conv => cast_from(arg_tys[0], ty, |t| {
            matches!(t, Type::I1 | Type::I32 | Type::U32)
        }),
        Opcode::Bitcast => cast_from(arg_tys[0], ty, |t| {
            matches!(t, Type::I32 | Type::U32 | Type::Q31 | Type::UQ32)
        }),
        Opcode::PtrDiff => Some((None, Some(arg_tys[0]))),
        // clz also takes u32 operands; only the i32 form is modelled.
        Opcode::Clz if arg_tys[0] != Type::I32 => None,
        _ => Some((None, None)),
    }
}

// TRLC-LINKS: REQ-TC-104
fn fract_mul(op: Opcode, ty: Type) -> bool {
    op == Opcode::Mul && ty.is_fract()
}

// TRLC-LINKS: REQ-TC-104
/// The immediate, flags and types other than the operands' word types are modelled.
fn shape_ok(i: &Inst, info: &OpInfo, arg_tys: &[Type]) -> bool {
    let imm_ok = matches!(i.imm, Imm::None) || i.op == Opcode::Cmp;
    let types_ok = pointers_ok(i.op, info.ty, arg_tys) && (info.ty != Type::I1 || bool_op(i.op));
    imm_ok && flags_ok(info) && types_ok
}

// TRLC-LINKS: REQ-TC-104
/// Rounding only exists for fractional multiplies; saturation for add, sub, neg, abs and
/// fractional multiplies. Anything else stays opaque rather than half-modelled.
fn flags_ok(info: &OpInfo) -> bool {
    let (op, ty) = (info.op, info.ty);
    let sat_op = matches!(op, Opcode::Add | Opcode::Sub | Opcode::Neg | Opcode::Abs);
    let rnd_ok = !info.rnd || fract_mul(op, ty);
    let sat_ok = sat_op || fract_mul(op, ty);
    rnd_ok && (!info.sat || sat_ok)
}

// TRLC-LINKS: REQ-TC-104
/// On pointer results the interpreter's `scalar_op` only forwards its first operand; the
/// pointer operations proper are `ptradd` and `select`.
fn pointers_ok(op: Opcode, ty: Type, arg_tys: &[Type]) -> bool {
    if matches!(ty, Type::Ptr(_)) && !matches!(op, Opcode::PtrAdd | Opcode::Select) {
        return false;
    }
    !matches!(op, Opcode::PtrAdd | Opcode::PtrDiff) || matches!(arg_tys[0], Type::Ptr(_))
}

// TRLC-LINKS: REQ-TC-104
/// Operations modelled on `i1`.
fn bool_op(op: Opcode) -> bool {
    matches!(
        op,
        Opcode::And
            | Opcode::Or
            | Opcode::Xor
            | Opcode::Not
            | Opcode::Cmp
            | Opcode::Select
            | Opcode::Conv
    )
}

// TRLC-LINKS: REQ-TC-052
/// The sir instruction (without result and arguments) for a modelled operation.
pub fn inst_of(o: &OpInfo) -> Inst {
    Inst {
        result: None,
        ty: Some(o.ty),
        op: o.op,
        flags: Flags {
            sat: o.sat,
            rnd: o.rnd,
            ..Flags::default()
        },
        imm: match o.cond {
            Some(c) => Imm::Cond(c),
            None => Imm::None,
        },
        args: vec![],
    }
}

// TRLC-LINKS: REQ-TC-052
/// Evaluates a modelled operation on words with the interpreter's semantics.
pub fn eval_op(o: &OpInfo, args: &[u32], arg_tys: &[Type]) -> u32 {
    // Pointer arithmetic is evaluated by the interpreter's `exec`, not by `eval_pure`.
    match o.op {
        Opcode::PtrAdd => return args[0].wrapping_add(args[1]),
        Opcode::PtrDiff => return args[0].wrapping_sub(args[1]),
        _ => {}
    }
    let i = inst_of(o);
    let vals: Vec<Val> = args.iter().map(|w| Val::W(*w)).collect();
    match eval_pure(&i, (&vals, arg_tys), o.ty) {
        Val::W(w) => w,
        v => unreachable!("modelled op {:?} gave {:?}", o, v),
    }
}

/// Analysis data of an e-class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Data {
    pub ty: Type,
    /// The constant word, when every member evaluates to the same known constant.
    pub konst: Option<u32>,
}

/// Constant analysis: types, and constant folding through [`eval_op`] (so folding uses
/// exactly the interpreter's arithmetic).
#[derive(Default, Debug)]
pub struct ConstFold;

impl Analysis<SymbolLang> for ConstFold {
    type Data = Data;

    // TRLC-LINKS: REQ-TC-052
    fn make(egraph: &mut EGraph<SymbolLang, Self>, enode: &SymbolLang) -> Data {
        let sym = parse_sym(enode.op.as_str()).expect("well-formed symbol");
        let ty = sym.ty();
        let konst = match &sym {
            Sym::Const(w, _) => Some(*w),
            Sym::Op(o) => {
                let ks: Option<Vec<u32>> = enode
                    .children()
                    .iter()
                    .map(|c| egraph[*c].data.konst)
                    .collect();
                ks.map(|ks| {
                    let tys: Vec<Type> = enode
                        .children()
                        .iter()
                        .map(|c| egraph[*c].data.ty)
                        .collect();
                    eval_op(o, &ks, &tys)
                })
            }
            _ => None,
        };
        Data { ty, konst }
    }

    // TRLC-LINKS: REQ-TC-052
    fn merge(&mut self, a: &mut Data, b: Data) -> DidMerge {
        debug_assert_eq!(a.ty, b.ty, "merged classes of different types");
        match (a.konst, b.konst) {
            (None, Some(k)) => {
                a.konst = Some(k);
                DidMerge(true, false)
            }
            (Some(x), Some(y)) => {
                assert_eq!(x, y, "a proven rule merged different constants");
                DidMerge(false, false)
            }
            (Some(_), None) => DidMerge(false, true),
            (None, None) => DidMerge(false, false),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn modify(egraph: &mut EGraph<SymbolLang, Self>, id: Id) {
        let d = egraph[id].data.clone();
        if let Some(k) = d.konst {
            let n = SymbolLang::leaf(const_sym(k, d.ty));
            let c = egraph.add(n);
            egraph.union(id, c);
        }
    }
}

// TRLC-LINKS: REQ-TC-103
/// Words of a type's domain: i1 values are 0 or 1.
pub fn in_domain(w: u32, t: Type) -> bool {
    t != Type::I1 || w <= 1
}
