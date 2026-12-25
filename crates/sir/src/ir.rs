// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! IR data structures: modules, globals, functions, blocks and instructions.
//!
//! The IR is in SSA form with block parameters instead of phi nodes. Every value has a type
//! from [`Type`]; every instruction names its result type, so the text form can be parsed
//! without inference. Memory is word addressed: an address is a 32-bit word index into an
//! address space ([`Space`]), and every scalar type except the 64-bit ones and the
//! accumulator occupies exactly one word.

use std::fmt;

/// Address space of a memory access or pointer (PGR 5-1: separate DM and PM data buses).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Space {
    /// Data memory, reached over the DM bus with DAG1 (I0-I7).
    Dm,
    /// Program memory used for data, reached over the PM bus with DAG2 (I8-I15).
    Pm,
}

impl Space {
    pub fn name(self) -> &'static str {
        match self {
            Space::Dm => "dm",
            Space::Pm => "pm",
        }
    }
}

/// Value types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    /// Boolean, the result of compares (one word in memory: 0 or 1).
    I1,
    I32,
    U32,
    I64,
    U64,
    /// Signed fractional 1.31 (PGR C-6 "fractional format").
    Q31,
    /// Unsigned fractional 0.32.
    UQ32,
    /// IEEE single in the SHARC flavour (denormals flushed, PGR 3-38), 32-bit boundary.
    F32,
    /// 40-bit extended float (PGR 3-37, RND32 = 0); two words in memory, the halves of
    /// PX (`arith::f40_words`): the 8 low bits in the top byte of the first word, then the
    /// high 32 bits.
    F40,
    /// A 40-bit float as one native memory word: the type of a load from and a store to an
    /// object in a 40-bit memory block (`Global::wide`; docs/abi.md, "Native 40-bit objects"),
    /// where a data register moves all 40 bits in one access. One word, in a data register;
    /// `conv` to and from `f40` keeps the bits and is the only operation besides `load`,
    /// `store` and `select`.
    N40,
    /// IEEE binary64, implemented in software.
    F64,
    /// The 80-bit multiplier accumulator MRF/MRB (PGR 3-15); three words in memory
    /// (MR0, MR1, MR2).
    Acc,
    /// Word address in a space.
    Ptr(Space),
    /// Circular-buffer pointer (PGR 6-21): current address, base, length, all in `Space`.
    Circ(Space),
    /// Two lanes for PEx/PEy SIMD (PGR 3-41), of a 32-bit scalar type.
    V2(Scalar),
}

/// The lane types allowed in [`Type::V2`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Scalar {
    I32,
    U32,
    Q31,
    F32,
}

impl Scalar {
    pub fn ty(self) -> Type {
        match self {
            Scalar::I32 => Type::I32,
            Scalar::U32 => Type::U32,
            Scalar::Q31 => Type::Q31,
            Scalar::F32 => Type::F32,
        }
    }
    pub fn from_ty(t: Type) -> Option<Scalar> {
        Some(match t {
            Type::I32 => Scalar::I32,
            Type::U32 => Scalar::U32,
            Type::Q31 => Scalar::Q31,
            Type::F32 => Scalar::F32,
            _ => return None,
        })
    }
}

impl Type {
    /// Size in memory words.
    pub fn words(self) -> u32 {
        match self {
            Type::I64 | Type::U64 | Type::F64 | Type::F40 | Type::V2(_) => 2,
            Type::Acc | Type::Circ(_) => 3,
            _ => 1,
        }
    }
    pub fn is_int(self) -> bool {
        matches!(
            self,
            Type::I1 | Type::I32 | Type::U32 | Type::I64 | Type::U64
        )
    }
    pub fn is_signed(self) -> bool {
        matches!(self, Type::I32 | Type::I64 | Type::Q31)
    }
    pub fn is_float(self) -> bool {
        matches!(self, Type::F32 | Type::F40 | Type::F64)
    }
    pub fn is_fract(self) -> bool {
        matches!(self, Type::Q31 | Type::UQ32)
    }
    pub fn is_64(self) -> bool {
        matches!(self, Type::I64 | Type::U64 | Type::F64)
    }
    /// The lane type for vectors, the type itself otherwise.
    pub fn lane(self) -> Type {
        match self {
            Type::V2(s) => s.ty(),
            t => t,
        }
    }
}

/// The text names of the scalar types (sir text form).
const SCALAR_NAMES: [(Type, &str); 12] = [
    (Type::I1, "i1"),
    (Type::I32, "i32"),
    (Type::U32, "u32"),
    (Type::I64, "i64"),
    (Type::U64, "u64"),
    (Type::Q31, "q31"),
    (Type::UQ32, "uq32"),
    (Type::F32, "f32"),
    (Type::F40, "f40"),
    (Type::N40, "n40"),
    (Type::F64, "f64"),
    (Type::Acc, "acc"),
];

impl fmt::Display for Type {
    // TRLC-LINKS: REQ-TC-451
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Type::Ptr(s) => write!(f, "ptr.{}", s.name()),
            Type::Circ(s) => write!(f, "circ.{}", s.name()),
            Type::V2(s) => write!(f, "v2{}", s.ty()),
            t => f.write_str(scalar_name(*t)),
        }
    }
}

// TRLC-LINKS: REQ-TC-451
/// The scalar type of a text name.
pub(crate) fn scalar_type(name: &str) -> Option<Type> {
    let named = SCALAR_NAMES.iter().find(|(_, n)| *n == name);
    named.map(|(t, _)| *t)
}

// TRLC-LINKS: REQ-TC-451
/// The text name of a scalar type (one without a space or lane type).
fn scalar_name(t: Type) -> &'static str {
    let named = SCALAR_NAMES.iter().find(|(x, _)| *x == t);
    named
        .map(|(_, n)| *n)
        .expect("every scalar type has a text name")
}

/// An SSA value, numbered per function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Value(pub u32);

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "%{}", self.0)
    }
}

/// A block index within its function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Block(pub u32);

impl fmt::Display for Block {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "bb{}", self.0)
    }
}

/// Compare conditions. Signedness comes from the operand type; float compares are ordered
/// (false on NaN) except `Ne`, which is true on NaN (C11 F.9.3 behaviour).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Cond {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Cond {
    pub const ALL: [Cond; 6] = [Cond::Eq, Cond::Ne, Cond::Lt, Cond::Le, Cond::Gt, Cond::Ge];
    pub fn name(self) -> &'static str {
        match self {
            Cond::Eq => "eq",
            Cond::Ne => "ne",
            Cond::Lt => "lt",
            Cond::Le => "le",
            Cond::Gt => "gt",
            Cond::Ge => "ge",
        }
    }
    /// The condition with operands swapped.
    pub fn swap(self) -> Cond {
        match self {
            Cond::Lt => Cond::Gt,
            Cond::Gt => Cond::Lt,
            Cond::Le => Cond::Ge,
            Cond::Ge => Cond::Le,
            c => c,
        }
    }
    /// The logical negation for integer operands (not valid for floats because of NaN).
    pub fn invert(self) -> Cond {
        match self {
            Cond::Eq => Cond::Ne,
            Cond::Ne => Cond::Eq,
            Cond::Lt => Cond::Ge,
            Cond::Ge => Cond::Lt,
            Cond::Le => Cond::Gt,
            Cond::Gt => Cond::Le,
        }
    }
}

/// Operations. Arity and typing rules are in [`crate::verify`]; semantics in
/// [`crate::interp`]. Dotted flags in the text form (`add.sat`, `mul.rnd`) are [`Flags`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Opcode {
    /// `const <bits>`: integers sign- or zero-extended, floats as their bit pattern.
    Const,
    /// Address of a global or function: `addr @name[+off]`.
    Addr,
    /// A fresh stack slot of `n` words in DM: `stack n` (lives until the function returns).
    Stack,
    // Integer, fractional and float arithmetic (lane-wise on vectors).
    Add,
    Sub,
    Mul,
    /// Division: signed/unsigned from the type; floats round as `arith::fdiv`.
    Div,
    Rem,
    Neg,
    Abs,
    Min,
    Max,
    /// `clip x, y`: x limited to [-|y|, |y|] (PGR 11-23).
    Clip,
    And,
    Or,
    Xor,
    Not,
    /// Shifts take an i32 amount; amounts outside 0..width are defined as in `arith`
    /// (`lshift`/`ashift` semantics) for 32-bit types, and modulo 64 for 64-bit types.
    Shl,
    Shr,
    Rotl,
    /// Count leading zeros (32-bit).
    Clz,
    Sqrt,
    Copysign,
    /// `scalb x, n`: f32 `x` times 2^n (`n` i32), as `Fn = SCALB Fx BY Ry` (PGR 11-34):
    /// exact while the result is normal, overflow to infinity, flush below 2^-126.
    Scalb,
    /// `cmp.<cond> a, b` -> i1.
    Cmp,
    /// `select c, a, b`.
    Select,
    /// Value conversion between scalar types (see `interp::convert` for every pair).
    Conv,
    /// Bit reinterpretation between same-width types. `bitcast.N p` of a pointer to its own type
    /// is `p`, the start of an array of N words inside an object (for a check of its bounds).
    Bitcast,
    /// `load <space> ptr` (result type gives the width).
    Load,
    /// `store ptr, value`.
    Store,
    /// `ptradd p, n`: p + n words (n is i32).
    PtrAdd,
    /// `ptrdiff a, b` -> i32 word difference.
    PtrDiff,
    /// `circ.new base, len, ptr` -> circ.
    CircNew,
    /// `circ.add c, step` -> circ, wrapping per PGR 6-21 (step must satisfy |step| <= len).
    CircAdd,
    /// `circ.ptr c` -> ptr.
    CircPtr,
    /// `acc.zero` -> acc.
    AccZero,
    /// `acc.mac.<fmt> a, x, y` -> acc (`.sub` for MR - x*y, `.rnd` to round).
    AccMac,
    /// `acc.rnd.<fmt> a`, `acc.sat.<fmt> a` -> acc.
    AccRnd,
    AccSat,
    /// `acc.get.<fmt> a` -> 32-bit field (bits 63..32 fractional, 31..0 integer).
    AccGet,
    /// `vsplat x`, `vbuild a, b`, `vget.<lane> v`.
    VSplat,
    VBuild,
    VGet,
    /// `call @f(args)`.
    Call,
    /// `calli %p(args)`.
    CallInd,
    /// `intrin "name"(args)`: target intrinsics (`idle`, `nop`, `sysreg.read`, ...).
    Intrin,
}

/// The text name of each opcode (`sir::text`), in declaration order.
const OPCODE_NAMES: [(Opcode, &str); 46] = {
    use Opcode::*;
    [
        (Const, "const"),
        (Addr, "addr"),
        (Stack, "stack"),
        (Add, "add"),
        (Sub, "sub"),
        (Mul, "mul"),
        (Div, "div"),
        (Rem, "rem"),
        (Neg, "neg"),
        (Abs, "abs"),
        (Min, "min"),
        (Max, "max"),
        (Clip, "clip"),
        (And, "and"),
        (Or, "or"),
        (Xor, "xor"),
        (Not, "not"),
        (Shl, "shl"),
        (Shr, "shr"),
        (Rotl, "rotl"),
        (Clz, "clz"),
        (Sqrt, "sqrt"),
        (Copysign, "copysign"),
        (Scalb, "scalb"),
        (Cmp, "cmp"),
        (Select, "select"),
        (Conv, "conv"),
        (Bitcast, "bitcast"),
        (Load, "load"),
        (Store, "store"),
        (PtrAdd, "ptradd"),
        (PtrDiff, "ptrdiff"),
        (CircNew, "circ.new"),
        (CircAdd, "circ.add"),
        (CircPtr, "circ.ptr"),
        (AccZero, "acc.zero"),
        (AccMac, "acc.mac"),
        (AccRnd, "acc.rnd"),
        (AccSat, "acc.sat"),
        (AccGet, "acc.get"),
        (VSplat, "vsplat"),
        (VBuild, "vbuild"),
        (VGet, "vget"),
        (Call, "call"),
        (CallInd, "calli"),
        (Intrin, "intrin"),
    ]
};

impl Opcode {
    pub fn name(self) -> &'static str {
        let (op, name) = OPCODE_NAMES[self as usize];
        debug_assert!(op == self);
        name
    }
    pub const ALL: [Opcode; 46] = {
        use Opcode::*;
        [
            Const, Addr, Stack, Add, Sub, Mul, Div, Rem, Neg, Abs, Min, Max, Clip, And, Or, Xor,
            Not, Shl, Shr, Rotl, Clz, Sqrt, Copysign, Scalb, Cmp, Select, Conv, Bitcast, Load,
            Store, PtrAdd, PtrDiff, CircNew, CircAdd, CircPtr, AccZero, AccMac, AccRnd, AccSat,
            AccGet, VSplat, VBuild, VGet, Call, CallInd, Intrin,
        ]
    };
    pub fn from_name(s: &str) -> Option<Opcode> {
        Opcode::ALL.iter().copied().find(|o| o.name() == s)
    }
    /// True if the instruction may write memory or has another effect beyond its result.
    pub fn has_side_effects(self) -> bool {
        matches!(
            self,
            Opcode::Store | Opcode::Call | Opcode::CallInd | Opcode::Intrin
        )
    }
}

/// Modifier flags.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Flags {
    /// Saturate on overflow (ALUSAT / multiplier SAT).
    pub sat: bool,
    /// Round to nearest instead of truncating (fractional multiply, `R` modifier).
    pub rnd: bool,
    /// Subtract instead of add (`acc.mac.sub`).
    pub sub: bool,
    /// Volatile memory access (`load.vol`, `store.vol`): never removed, merged or reordered
    /// with another volatile access.
    pub vol: bool,
    /// `div.fast` on `f32`: the reciprocal-seed division sequence of PGR 11-41 (RECIPS and
    /// two Newton-Raphson steps, at most 3 ulp from the correctly rounded quotient for
    /// normal operands and results) instead of correct rounding.
    /// `add.fast`/`sub.fast` on `f32`: reassociable. The interpreter adds in program order;
    /// the backend may split a loop reduction through such additions into partial sums
    /// (sharc-cc `simd`), which changes the rounding only.
    pub fast: bool,
    /// `call.nomem`: the callee neither reads nor writes memory the program can see (a libm
    /// function declared `__attribute__((const))`): loads and stores around the call may be
    /// reasoned about as if the call were not there. The call itself stays (it is not
    /// deleted, hoisted or merged on this flag alone: its result may depend on MODE1).
    pub nomem: bool,
    /// `load.al`, `store.al` of an `f40`: the address is even (the object is aligned to two
    /// words, docs/abi.md "40-bit values in memory"), so the two words are one long word. The
    /// interpreter traps on an odd one. `stack.al`: the object's address is even. A pass may
    /// drop the flag of a load or store but never add it.
    pub al: bool,
}

/// Immediate operand data.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub enum Imm {
    #[default]
    None,
    /// Constant bits (`const`), word count (`stack`), lane (`vget`).
    Int(i64),
    /// Symbol and word offset (`addr`, `call`).
    Sym(String, i64),
    Cond(Cond),
    Space(Space),
    /// Multiplier format (`acc.*`).
    Mul(crate::arith::MulFmt),
    /// Intrinsic name.
    Name(String),
}

/// An instruction. `ty` is the result type; instructions without a result (`store`, calls
/// of void functions, some intrinsics) have `result == None`.
#[derive(Clone, Debug, PartialEq)]
pub struct Inst {
    pub result: Option<Value>,
    pub ty: Option<Type>,
    pub op: Opcode,
    pub flags: Flags,
    pub imm: Imm,
    pub args: Vec<Value>,
}

/// A branch target with arguments for the target block's parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Target {
    pub block: Block,
    pub args: Vec<Value>,
}

/// Block terminators.
#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    Br(Target),
    /// `cbr c, then, else` on an i1.
    CondBr(Value, Target, Target),
    /// `switch v, default, [k: target, ...]` on a 32-bit integer.
    Switch(Value, Target, Vec<(i64, Target)>),
    Ret(Option<Value>),
    /// The source promises that control never gets here (`__builtin_unreachable`,
    /// `unreachable` in the text format).
    Unreachable,
    /// The block has not been given an end: a new block, or one a pass emptied. Never the
    /// end of a reachable block of a finished function ([`crate::verify_module`]), so a pass
    /// that forgets an edge is an error and not code that stops the processor.
    Open,
}

impl Term {
    pub fn targets(&self) -> Vec<&Target> {
        match self {
            Term::Br(t) => vec![t],
            Term::CondBr(_, a, b) => vec![a, b],
            Term::Switch(_, d, cs) => std::iter::once(d).chain(cs.iter().map(|c| &c.1)).collect(),
            _ => vec![],
        }
    }
    pub fn targets_mut(&mut self) -> Vec<&mut Target> {
        match self {
            Term::Br(t) => vec![t],
            Term::CondBr(_, a, b) => vec![a, b],
            Term::Switch(_, d, cs) => std::iter::once(d)
                .chain(cs.iter_mut().map(|c| &mut c.1))
                .collect(),
            _ => vec![],
        }
    }
    pub fn uses(&self) -> Vec<Value> {
        let mut v = Vec::new();
        match self {
            Term::CondBr(c, ..) | Term::Switch(c, ..) => v.push(*c),
            Term::Ret(Some(r)) => v.push(*r),
            _ => {}
        }
        for t in self.targets() {
            v.extend(t.args.iter().copied());
        }
        v
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct BlockData {
    pub params: Vec<Value>,
    pub insts: Vec<Inst>,
    pub term: Term,
    /// `#pragma loop_count` on the loop whose body starts with this block: (max, min)
    /// iterations of the body. Carried through the passes (copies of a loop keep it, a fully unrolled
    /// loop loses it with its blocks) to the backend's `.wcet.loops` section.
    pub loop_count: Option<(u32, u32)>,
    /// `cbr.pN`: the probability, in thousandths, that the block's `cbr` takes its first
    /// target (a hint from the producer: a Faust event branch, `__builtin_expect`). Passes that
    /// swap the targets of a `cbr` must replace it by `1000 - N` or drop it; it never changes
    /// what the program computes ([`crate::facts`]).
    pub prob: Option<u16>,
    /// Versioning guard mark (`crate::guard`): a test block or the fallback of a versioned
    /// loop, for the backend's `.wcet.guards` section. Copies of the block keep it.
    pub wcet_guard: Option<crate::guard::WcetGuard>,
    /// Words the loop this block heads keeps to itself (`private %ROOT OFF [loads]`), set by
    /// loop versioning ([`crate::opt`]) on the copy that runs under its test: while the loop
    /// runs, no access in it writes word `OFF` of the object `ROOT` points to (a function
    /// parameter), other than an access at exactly that address, and with `loads` none
    /// reads it either. A hint for the backend's spill to home (sharc-cc `spillhome`); copies of the
    /// block keep it (they run under the same test), passes that combine loops drop it.
    pub private: Vec<PrivateWord>,
}

/// One word of [`BlockData::private`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PrivateWord {
    pub root: Value,
    pub off: i64,
    /// No other access of the loop reads the word either (not only: none writes it).
    pub loads: bool,
}

/// Function attributes.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct FuncAttrs {
    /// Visible to the linker (`export`); otherwise local.
    pub export: bool,
    /// Interrupt handler: saves everything it touches, returns with RTI (docs/abi.md).
    pub interrupt: bool,
    /// Fast interrupt handler (`interrupt("fast")`, implies `interrupt`): runs on the
    /// alternate register files instead of saving registers (docs/abi.md).
    pub fast_interrupt: bool,
    /// Variadic: the parameters are the fixed ones; `intrin "va.start"` gives the first
    /// variadic word.
    pub variadic: bool,
    /// Never returns.
    pub noreturn: bool,
    /// Optimise for size (`-Os`, or `__attribute__((optimize("Os")))` / `cold`): no
    /// unrolling, loop versioning or inlining that grows code, no software pipelining or
    /// SIMD loop copies in the backend.
    pub opt_size: bool,
    /// `-O0`: no optimiser pass touches the function, no call is inlined into it or out of it,
    /// and code generation does only what the machine needs.
    pub no_opt: bool,
    /// Why this function must not be compiled: a pass moved its volatile accesses
    /// ([`crate::volorder::guarded`]).
    pub broken: Option<String>,
    /// Individual size controls for speed-optimised code (`-fno-unroll-loops`,
    /// `-fno-version-loops`, `-fno-inline-functions`, `-fno-simd`, `-fno-modulo-sched`): each
    /// turns off one code-growing transformation; `opt_size` turns them all off.
    pub no_unroll: bool,
    pub no_version: bool,
    pub no_inline: bool,
    pub no_simd: bool,
    pub no_pipeline: bool,
    /// Ring-buffer idioms become `circ` values (`-fcircbuf`, crate::ring), until the backend
    /// keeps them in DAG registers by default.
    pub circbuf: bool,
    /// `-fsplit-streams`: a loop nest that updates independent recurrences is split into one
    /// nest per stream before complete unrolling (crate::streams); off by default.
    pub split_streams: bool,
    /// `-fno-index-spans`: the loop memory passes do not use the value ranges of indexes
    /// (`sir::span`) to prove accesses disjoint (as before 2026-12; `-fcircbuf` keeps them).
    pub no_index_spans: bool,
    /// `-fno-wrapped-rings`: without `circbuf`, wrapped ring positions are not versioned
    /// into circular buffers (crate::ring `wrapped_rings`, on by default,
    /// ADR-TC-RING-DEFAULT).
    pub no_wrapped_rings: bool,
    /// `-fwcet-safe`: no transformation that lowers the average cost and raises the worst
    /// case above the code of a build without it. Today: no loop is clocked (crate::clock,
    /// docs/design/clocking.md 4.25), so every loop is the loop of the plain pipeline.
    pub wcet_safe: bool,
    /// Never inline calls to this function (`__attribute__((noinline))`).
    pub noinline: bool,
    /// Output section named by the source (`__attribute__((section("x")))`); `None`:
    /// `.text`.
    pub section: Option<String>,
    /// `init`: an initialisation function, the only kind that may write `init_const` globals
    /// ([`GlobalFacts::init_const`]).
    pub init: bool,
    /// `noalias N` on pointer parameters, as (parameter index, words), sorted by index: during
    /// a call, the N words from the argument are accessed only through pointers based on that
    /// parameter, and nothing else is accessed through them ([`crate::facts`]). The N words are
    /// the caller's object, ordinary memory that exists for the whole call, so a load of one of
    /// them may run where the source would not have read it ([`crate::ifconv`],
    /// ADR-TC-IFCONV-SPECLOAD).
    pub noalias: Vec<(u32, u32)>,
    /// Regions of a `noalias` parameter's object or of a global with what holds for them
    /// during a call (`ring`, `ronly`).
    pub regions: Vec<Region>,
    /// `lanes`: groups of isomorphic, independent state (Faust `par`), a hint for SIMD pairing.
    pub lanes: Vec<Lanes>,
    /// Pointer parameters that point into a global at every call, as (parameter index,
    /// global): set on the copies that call-site specialisation makes (crate::opt), whose
    /// callers all pass such pointers, for the backend's alias tests. Not part of the text
    /// form.
    pub objects: Vec<(u32, String)>,
    /// `prec T` (reserved, not implemented): compute the function's floats in `T` (`f40`).
    pub prec: Option<Type>,
    /// `reserve %k OFF WORDS`: the instance contract of a front end ([`Reserve`]).
    pub reserve: Option<Reserve>,
    /// The function's share of the profiled cycles in thousandths (`-fprofile-use`; `None`
    /// without a profile): code-growing passes that only pay in hot code
    /// ([`crate::fieldver`]) skip functions below their threshold. Not part of the text form.
    pub heat: Option<u16>,
    /// Acyclic control flow whose `CondBr` true-targets are cold paths laid out out-of-line
    /// so false-edge traces fall straight through without taken jumps (`SIR_CLOCK_SLICE=1`,
    /// REQ-TC-984). Not part of the text form.
    pub cold_out_of_line: bool,
    /// The callee-saved data registers (one bit per number) that the routine of a kernel's
    /// fire may use without saving them (`SIR_CLOCK_LEAN_FIRE=1`, REQ-TC-1150): the kernel
    /// enters again after the call, so it holds nothing in them across it, and its own frame
    /// saved them for its caller (docs/design/clocking.md 4.39). Not part of the text form.
    pub fire_scratch: u16,
}

/// `reserve %k OFF WORDS` on pointer parameter `k` (a front end's instance contract,
/// docs/design/clocking.md 4.16, REQ-TC-869):
///
/// - words `OFF..OFF + WORDS` of the object are the compiler's: the program as written
///   neither reads nor writes them, and no code outside the module does;
/// - every other word of the object is written only by the functions of this module that
///   state the fact on the parameter that reaches it (all of them about objects of one
///   kind, with the same `OFF` and `WORDS`), and by the program's environment through an
///   address of one word that such a function passes out (a control);
/// - code outside the module reads a word of the object only through such an address (a
///   front end's environment reaches its instance through its methods and controls alone).
///
/// A hint: it never changes what the program computes. The clocking pass keeps a bound
/// kernel's instance there (crate::clock::resident), and with it the words that only the
/// bound loop and the `init` functions touch, between calls (docs/design/clocking.md 4.31).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reserve {
    pub param: u32,
    pub off: u32,
    pub words: u32,
    /// `pm AT WORDS` after the fact ([`PmReserve`]): the object's part in program memory.
    pub pm: Option<PmReserve>,
}

/// `pm AT WORDS` of a [`Reserve`] (docs/design/clocking.md 4.18): word `AT` of the object
/// (not one of the reserve's) holds the address of `WORDS` words of program memory that are
/// the compiler's for this object alone:
///
/// - the program's environment writes word `AT` before the first call of a function that
///   states the fact on the object, and nothing writes it after that (the functions that
///   state the fact never store it, nor pass out its address);
/// - the program as written neither reads nor writes the words it points to, and no other
///   object's word `AT` points into them.
///
/// A hint as the reserve is (the clocking pass drops the part when it sees a store to word
/// `AT` in a function that states the fact, crate::clock::resident).
///
/// So a front end gives each instance a second reserve in a memory block other than the
/// instance's, which the kernel synthesis engine's PM bus may use (a DM and a PM access to
/// one block in one cycle stall).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PmReserve {
    pub at: u32,
    pub words: u32,
}

/// The object a function fact is about: a `noalias` pointer parameter's object (`%k`) or a
/// global (`@name`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ObjRef {
    Param(u32),
    Global(String),
}

/// What holds for a region of an object during a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RegionKind {
    /// `ring %k OFF LEN GUARD`: words OFF..OFF+LEN are a ring buffer (LEN a power of two) that
    /// the function indexes modulo LEN; the GUARD words after it mirror its first GUARD words
    /// whenever either word of such a pair is read (a pass may read one for the other). The
    /// region is LEN + GUARD words.
    Ring { len: u32, guard: u32 },
    /// `ronly %k OFF WORDS`: the function (and its callees) does not write these words:
    /// constants after initialisation, or controls written only between calls.
    ReadOnly,
    /// `range %k OFF WORDS LO HI`: every load of one of these words during the call (by the
    /// function or its callees) reads, and every store writes, a 32-bit word that is a signed
    /// integer in LO..=HI (Faust's 0/1 flags and bounded counters, REQ-TC-410). May overlap
    /// `ring`, `ronly` and `lanes` facts, not another `range`.
    Range { lo: i32, hi: i32 },
}

/// A fact about words `off..off + words` of an object.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Region {
    pub obj: ObjRef,
    pub off: u32,
    pub words: u32,
    pub kind: RegionKind,
}

/// `lanes %k W [O1 O2 ..] [in [I1 I2 ..]] [out [Q1 Q2 ..]] [stride [S1 S2 ..]]`: the W-word blocks of the object at
/// offsets O1, O2, ... hold the state of isomorphic, independent computations (Faust
/// `par(i, N, f(i))`), with the same layout in every block: candidates for PEx/PEy pairing.
/// No value computed from one lane's block reaches another lane's block of the same group
/// (the interpreter checks it with [`crate::interp::Interp::enable_fact_checks`]). `in` and
/// `out` map each lane to the one input and output channel (the index into compute's buffer
/// arrays) it alone reads and writes, when every lane has one. A hint: it never changes what
/// the program computes.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Lanes {
    pub obj: ObjRef,
    pub width: u32,
    pub offs: Vec<u32>,
    /// Input channel of each lane (empty: not stated).
    pub ins: Vec<u32>,
    /// Output channel of each lane (empty: not stated).
    pub outs: Vec<u32>,
    /// `stride [S1 S2 ..]`: word i of lane k is at `O_k + S_k * i` (empty: all 1, blocks).
    /// The Faust SIR backend interleaves the two lanes of a pair (strides 2, offsets o and
    /// o + 1), so a SIMD access moves the same word of both (PGR table 6-4).
    pub strides: Vec<u32>,
}

impl Lanes {
    /// The stride of lane `k` (1 unless stated).
    pub fn stride(&self, k: usize) -> u32 {
        self.strides.get(k).copied().unwrap_or(1)
    }
}

impl FuncAttrs {
    /// The `noalias` extent of parameter `k`, if it has one.
    pub fn noalias_of(&self, k: u32) -> Option<u32> {
        self.noalias.iter().find(|(p, _)| *p == k).map(|(_, w)| *w)
    }

    pub fn unroll(&self) -> bool {
        !self.no_opt && !self.opt_size && !self.no_unroll
    }
    pub fn version(&self) -> bool {
        !self.no_opt && !self.opt_size && !self.no_version
    }
    /// Inlining of callees larger than a call (inlining that shrinks code stays on).
    pub fn inline_large(&self) -> bool {
        !self.no_opt && !self.opt_size && !self.no_inline
    }
    /// SIMD code; not in an interrupt handler that works in the interrupted registers, which
    /// does not keep the S half (sharc-cc frame.rs).
    pub fn simd(&self) -> bool {
        let handler = self.interrupt && !self.fast_interrupt;
        let kept_out = [self.no_opt, self.opt_size, self.no_simd, handler];
        !kept_out.contains(&true)
    }
    /// Clocked loops (crate::clock, docs/design/clocking.md 4.25): never in a function
    /// optimised for size (a kernel and its exact iteration grow the code) or one that must
    /// keep its worst case (`-fwcet-safe`).
    // TRLC-LINKS: REQ-TC-945
    pub fn clock(&self) -> bool {
        !self.no_opt && !self.opt_size && !self.wcet_safe
    }
}

/// A function signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sig {
    pub params: Vec<Type>,
    pub ret: Option<Type>,
    pub variadic: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Function {
    pub name: String,
    pub sig: Sig,
    pub attrs: FuncAttrs,
    /// Types of all values, indexed by `Value.0`.
    pub values: Vec<Type>,
    /// Block 0 is the entry block; its parameters are the function parameters.
    pub blocks: Vec<BlockData>,
}

/// Initializer word of a global.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InitWord {
    Word(u32),
    /// A 40-bit float pattern: one word of a `wide` global.
    Wide(u64),
    /// Address of a symbol plus a word offset.
    Addr(String, i64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Global {
    pub name: String,
    pub space: Space,
    pub words: u32,
    /// Alignment in words (1, or 2 for an object with a 40-bit float in it: the long-word
    /// PX move reads an even address only, docs/abi.md); text form `align 2`.
    pub align: u32,
    /// A native 40-bit object (text form `wide`): every word is a 48-bit memory word in a
    /// block whose data-register accesses are 40 bits wide (SYSCTL IMDW), read and written
    /// as `n40` only; an initialiser has `InitWord::Wide` items. Sections `.data40`,
    /// `.bss40` (DM) and `.pmdata40`, `.pmbss40` (PM).
    pub wide: bool,
    /// `None` = zero initialised (.bss); otherwise exactly `words` items.
    pub init: Option<Vec<InitWord>>,
    pub readonly: bool,
    pub export: bool,
    /// Output section named by the source (`__attribute__((section("x")))`); `None`: the
    /// section follows from the space, the initialiser and `readonly`.
    pub section: Option<String>,
    /// What the producer states about the object ([`crate::facts`]).
    pub facts: GlobalFacts,
}

/// Facts about a global, stated by its producer (the Faust backend, C attributes). They are
/// promises: optional, checked by the interpreter in facts mode ([`crate::facts`]), and a pass
/// may drop them but never add them.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct GlobalFacts {
    /// `private`: the address does not leave the module (its `addr` only feeds loads, stores,
    /// pointer arithmetic and calls of the module's own functions).
    pub private: bool,
    /// `ring LEN GUARD`: the first LEN words are a ring buffer, the next GUARD words mirror its
    /// first GUARD words whenever they are read (LEN + GUARD <= words).
    pub ring: Option<(u32, u32)>,
    /// `init_const`: written only while an `init` function is running.
    pub init_const: bool,
    /// `prec T` (reserved, not implemented): the object holds `T` (`f40`) values.
    pub prec: Option<Type>,
}

/// An external function or object, declared but not defined in this module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Extern {
    Func(String, Sig),
    Data(String, Space),
}

/// The C floating formats the interface of a module depends on: the bits (32, 40 or 64) of
/// `double` and of `long double` where a symbol with external linkage, defined or used, has
/// a type that involves them, or a variadic argument or `va_arg` has; 0 where nothing does.
/// The object records it (sharc_obj::float_abi_flags), and the linker refuses to link code
/// built for different formats. Not part of the text form: a `.sir` input depends on none.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct FloatAbi {
    pub double: u32,
    pub long_double: u32,
}

// ENGMODEL-LINKS: IF-TC-SIR, DO-TC-SIR-MODULE
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Module {
    pub globals: Vec<Global>,
    pub funcs: Vec<Function>,
    pub externs: Vec<Extern>,
    /// File-scope assembly (C `asm("...")` outside functions), one entry per source
    /// statement, emitted verbatim into the code section after the functions. Symbols it
    /// defines are invisible to the interpreter (calls to them need a host hook).
    pub asm: Vec<String>,
    /// The floating formats of the module's interface (from C; none from text).
    pub float_abi: FloatAbi,
}

impl Module {
    pub fn func(&self, name: &str) -> Option<&Function> {
        self.funcs.iter().find(|f| f.name == name)
    }
    pub fn global(&self, name: &str) -> Option<&Global> {
        self.globals.iter().find(|g| g.name == name)
    }
    /// The signature of a defined or external function.
    pub fn sig_of(&self, name: &str) -> Option<&Sig> {
        if let Some(f) = self.func(name) {
            return Some(&f.sig);
        }
        self.externs.iter().find_map(|e| match e {
            Extern::Func(n, s) if n == name => Some(s),
            _ => None,
        })
    }
    /// The space a symbol lives in (functions live in PM).
    pub fn space_of(&self, name: &str) -> Option<Space> {
        if let Some(g) = self.global(name) {
            return Some(g.space);
        }
        if self.func(name).is_some() {
            return Some(Space::Pm);
        }
        self.externs.iter().find_map(|e| match e {
            Extern::Func(n, _) if n == name => Some(Space::Pm),
            Extern::Data(n, s) if n == name => Some(*s),
            _ => None,
        })
    }
}

impl Function {
    pub fn new(name: &str, sig: Sig) -> Function {
        let mut f = Function {
            name: name.to_string(),
            sig: sig.clone(),
            attrs: FuncAttrs::default(),
            values: Vec::new(),
            blocks: Vec::new(),
        };
        let b = f.add_block();
        for t in &sig.params {
            f.add_param(b, *t);
        }
        f
    }
    pub fn new_value(&mut self, t: Type) -> Value {
        self.values.push(t);
        Value(self.values.len() as u32 - 1)
    }
    pub fn ty(&self, v: Value) -> Type {
        self.values[v.0 as usize]
    }
    pub fn add_block(&mut self) -> Block {
        self.blocks.push(BlockData {
            params: Vec::new(),
            insts: Vec::new(),
            term: Term::Open,
            loop_count: None,
            prob: None,
            wcet_guard: None,
            private: Vec::new(),
        });
        Block(self.blocks.len() as u32 - 1)
    }
    pub fn add_param(&mut self, b: Block, t: Type) -> Value {
        let v = self.new_value(t);
        self.blocks[b.0 as usize].params.push(v);
        v
    }
    pub fn block(&self, b: Block) -> &BlockData {
        &self.blocks[b.0 as usize]
    }
    pub fn block_mut(&mut self, b: Block) -> &mut BlockData {
        &mut self.blocks[b.0 as usize]
    }
    pub fn params(&self) -> &[Value] {
        &self.blocks[0].params
    }
    // TRLC-LINKS: REQ-TC-450
    /// Predecessor lists, indexed by block.
    pub fn preds(&self) -> Vec<Vec<Block>> {
        let mut p = vec![Vec::new(); self.blocks.len()];
        for (i, b) in self.blocks.iter().enumerate() {
            let from = Block(i as u32);
            for t in b.term.targets() {
                push_once(&mut p[t.block.0 as usize], from);
            }
        }
        p
    }
    // TRLC-LINKS: REQ-TC-450
    /// Blocks in reverse post-order from the entry.
    pub fn rpo(&self) -> Vec<Block> {
        let n = self.blocks.len();
        let mut seen = vec![false; n];
        let mut post = Vec::with_capacity(n);
        let mut stack = vec![(Block(0), 0usize)];
        seen[0] = true;
        while let Some(top) = stack.last_mut() {
            let Some(s) = self.next_succ(top) else {
                post.push(top.0);
                stack.pop();
                continue;
            };
            if !seen[s.0 as usize] {
                seen[s.0 as usize] = true;
                stack.push((s, 0));
            }
        }
        post.reverse();
        post
    }
    // TRLC-LINKS: REQ-TC-450
    /// The successor `top.1` of block `top.0` (then advances `top.1`), none after the last.
    fn next_succ(&self, top: &mut (Block, usize)) -> Option<Block> {
        let s = self.block(top.0).term.targets().get(top.1)?.block;
        top.1 += 1;
        Some(s)
    }
}

// TRLC-LINKS: REQ-TC-450
/// Appends `b` to `list` unless it is already there.
fn push_once(list: &mut Vec<Block>, b: Block) {
    if !list.contains(&b) {
        list.push(b);
    }
}

#[cfg(test)]
mod opcode_name_tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn names_table_follows_the_declaration_order() {
        for op in Opcode::ALL {
            assert_eq!(OPCODE_NAMES[op as usize].0, op);
        }
    }
}
