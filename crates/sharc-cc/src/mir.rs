// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Machine IR: SHARC instructions over virtual or physical registers.
//!
//! One [`MI`] is one assembly instruction (later passes may pack several into a
//! multifunction instruction). Syntax follows PGR chapters 9 and 11.

use crate::modefill::FILLED;
use crate::regs::Regs;
use sir::arith::MulFmt;
use std::fmt::{self, Write};

/// MODE1 PEYEN: SIMD mode (PGR A-5).
pub const PEYEN: u32 = 1 << 21;
/// MODE1 BDCST9: loads through I9 from PM are broadcast to both processing elements (PGR
/// A-5, 6-28).
pub const BDCST9: u32 = 1 << 22;
/// MODE1 BDCST1: loads through I1 from DM are broadcast to both processing elements.
pub const BDCST1: u32 = 1 << 23;
/// MODE1 RND32: floats round to 32 bits, else to 40 (PGR A-5, 3-37).
pub const RND32: u32 = 1 << 16;

/// Register classes for virtual registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Class {
    /// Data register file R0-R15 (PGR 2-1).
    R,
    /// DAG1 index registers I0-I7 (DM addresses).
    I1,
    /// DAG2 index registers I8-I15 (PM addresses).
    I2,
    /// Multiplier result registers MRF, MRB (PGR 3-15).
    Mr,
    /// DAG1 modify registers (M0-M7 pair with I0-I7, PGR 6-3); allocatable: M4, M0, M1, M3.
    M1,
    /// DAG2 modify registers (M8-M15 pair with I8-I15); allocatable: M12, M8, M9, M11.
    M2,
}

/// A register operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Reg {
    V(u32),
    R(u8),
    I(u8),
    M(u8),
    /// false = MRF, true = MRB.
    Mr(bool),
    Sys(Sys),
    /// The immediate operand of DO, never allocated or read as a register.
    LoopImm(u16),
}

/// System and other non-data registers used by the backend.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Sys {
    Mode1,
    Mode2,
    Imask,
    Irptl,
    Lirptl,
    Mmask,
    Astatx,
    Astaty,
    Stkyx,
    Stkyy,
    Ustat1,
    Ustat2,
    Ustat3,
    Ustat4,
    Flags,
    Imaskp,
    Lcntr,
    Pc,
    L(u8),
    B(u8),
    /// Bus exchange register halves (PGR 2-9): PX2 = bits 63-32, PX1 = bits 31-0.
    Px1,
    Px2,
    /// The combined PX: register-file transfers move the upper 40 bits (PGR 2-10).
    Px,
}

/// The assembly names of the system registers without a number.
const SYS_NAMES: [(Sys, &str); 21] = [
    (Sys::Mode1, "MODE1"),
    (Sys::Mode2, "MODE2"),
    (Sys::Imask, "IMASK"),
    (Sys::Irptl, "IRPTL"),
    (Sys::Lirptl, "LIRPTL"),
    (Sys::Mmask, "MMASK"),
    (Sys::Astatx, "ASTATX"),
    (Sys::Astaty, "ASTATY"),
    (Sys::Stkyx, "STKYX"),
    (Sys::Stkyy, "STKYY"),
    (Sys::Ustat1, "USTAT1"),
    (Sys::Ustat2, "USTAT2"),
    (Sys::Ustat3, "USTAT3"),
    (Sys::Ustat4, "USTAT4"),
    (Sys::Flags, "FLAGS"),
    (Sys::Imaskp, "IMASKP"),
    (Sys::Lcntr, "LCNTR"),
    (Sys::Pc, "PC"),
    (Sys::Px1, "PX1"),
    (Sys::Px2, "PX2"),
    (Sys::Px, "PX"),
];

/// The system registers in the numbering of `__builtin_sysreg_*` (cfront's <sharc.h>).
const SYS_BY_INDEX: [Sys; 17] = [
    Sys::Mode1,
    Sys::Mode2,
    Sys::Imask,
    Sys::Irptl,
    Sys::Lirptl,
    Sys::Mmask,
    Sys::Astatx,
    Sys::Astaty,
    Sys::Stkyx,
    Sys::Stkyy,
    Sys::Ustat1,
    Sys::Ustat2,
    Sys::Ustat3,
    Sys::Ustat4,
    Sys::Flags,
    Sys::Imaskp,
    Sys::Lcntr,
];

impl Sys {
    // TRLC-LINKS: REQ-TC-052
    /// The assembly name of the register.
    pub fn name(self) -> String {
        match self {
            Sys::L(n) => format!("L{}", n),
            Sys::B(n) => format!("B{}", n),
            s => SYS_NAMES
                .iter()
                .find(|(x, _)| *x == s)
                .map(|(_, n)| n.to_string())
                .expect("every system register without a number is in SYS_NAMES"),
        }
    }
    // TRLC-LINKS: REQ-TC-052
    /// The sysreg numbering used by `__builtin_sysreg_*` (cfront's <sharc.h>).
    pub fn from_index(i: u32) -> Option<Sys> {
        SYS_BY_INDEX.get(i as usize).copied()
    }
    // TRLC-LINKS: REQ-TC-1622
    /// The number of [`Sys::from_index`].
    pub fn index(self) -> Option<u32> {
        let place = SYS_BY_INDEX.iter().position(|s| *s == self);
        place.map(|k| k as u32)
    }
    /// True for registers written by BIT SET/CLR/TGL (system registers, PGR 9-66).
    pub fn is_sreg(self) -> bool {
        !matches!(
            self,
            Sys::Pc | Sys::L(_) | Sys::B(_) | Sys::Lcntr | Sys::Px1 | Sys::Px2 | Sys::Px
        )
    }
}

impl Reg {
    pub fn is_virtual(self) -> bool {
        matches!(self, Reg::V(_))
    }
}

/// Status conditions (PGR Table 4-37). Only those the backend uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Cc {
    Eq,
    Ne,
    Lt,
    Ge,
    Le,
    Gt,
    /// ALU carry.
    Ac,
    NotAc,
    /// ALU overflow.
    Av,
    NotAv,
    /// Shifter zero (BTST).
    Sz,
    NotSz,
}

/// The conditions in declaration order (`cc as usize` indexes it); each one's inverse is its
/// neighbour (`index ^ 1`).
const CC_ALL: [Cc; 12] = [
    Cc::Eq,
    Cc::Ne,
    Cc::Lt,
    Cc::Ge,
    Cc::Le,
    Cc::Gt,
    Cc::Ac,
    Cc::NotAc,
    Cc::Av,
    Cc::NotAv,
    Cc::Sz,
    Cc::NotSz,
];

/// The assembly names of [`CC_ALL`].
const CC_NAMES: [&str; 12] = [
    "EQ", "NE", "LT", "GE", "LE", "GT", "AC", "NOT AC", "AV", "NOT AV", "SZ", "NOT SZ",
];

impl Cc {
    // TRLC-LINKS: REQ-TC-052
    pub fn name(self) -> &'static str {
        CC_NAMES[self as usize]
    }
    // TRLC-LINKS: REQ-TC-052
    pub fn invert(self) -> Cc {
        CC_ALL[self as usize ^ 1]
    }
}

/// ALU and shifter operations with two register operands `Rn = Rx op Ry`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op2 {
    Add,
    Sub,
    /// `Rn = Rx + Ry + CI` (PGR 11-5).
    AddCi,
    /// `Rn = Rx - Ry + CI - 1` (PGR 11-6).
    SubCi,
    And,
    Or,
    Xor,
    Min,
    Max,
    Clip,
    FAdd,
    FSub,
    FAbsAdd,
    FAbsSub,
    FMin,
    FMax,
    FCopysign,
    FClip,
    /// `Fn = FLOAT Rx BY Ry`.
    FloatBy,
    /// `Rn = FIX Fx BY Ry`.
    FixBy,
    /// `Rn = TRUNC Fx BY Ry`.
    TruncBy,
    /// `Fn = SCALB Fx BY Ry`.
    Scalb,
    Lshift,
    Ashift,
    Rot,
    /// `Rn = Rx * Ry (SSI)` and friends: integer/fractional multiply to Rn.
    Mul(MulFmt, bool),
    FMul,
}

/// One-operand operations `Rn = op Rx`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op1 {
    Pass,
    Neg,
    Abs,
    Not,
    Inc,
    Dec,
    FPass,
    FNeg,
    FAbs,
    /// `Fn = FLOAT Rx`.
    Float,
    /// `Rn = FIX Fx`.
    Fix,
    /// `Rn = TRUNC Fx`.
    Trunc,
    /// `Fn = RND Fx`.
    Rnd,
    /// `Fn = RECIPS Fx` (reciprocal seed, PGR 11-41).
    Recips,
    /// `Fn = RSQRTS Fx` (reciprocal square root seed, PGR 11-43).
    Rsqrts,
    /// `Rn = MANT Fx` (1.31 significand, PGR 11-35).
    Mant,
    /// `Rn = LOGB Fx` (unbiased exponent, PGR 11-36).
    Logb,
    Leftz,
    /// `Rn = LSHIFT Rx BY <imm>`.
    LshiftI(i8),
    AshiftI(i8),
    RotI(i8),
    /// `Rn = FEXT Rx BY pos:len [(SE)]`.
    Fext(u8, u8, bool),
    /// `Rn = FDEP Rx BY pos:len`.
    Fdep(u8, u8),
    BsetI(u8),
    BclrI(u8),
}

/// A computation (PGR chapter 11).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Comp {
    Op2(Op2, Reg, Reg, Reg),
    Op1(Op1, Reg, Reg),
    /// `COMP(Rx, Ry)`, `COMPU(Rx, Ry)`, `COMP(Fx, Fy)`.
    Comp(Reg, Reg),
    CompU(Reg, Reg),
    FComp(Reg, Reg),
    /// `BTST Rx BY <imm>`.
    Btst(Reg, u8),
    /// `MRx = Rx * Ry (mod)` (`acc` must be Reg::Mr or an Mr-class virtual).
    MrMul(Reg, Reg, Reg, MulFmt, bool),
    /// `MRx = MRx +/- Rx * Ry (mod)`; `sub` selects minus. Two-address: dst == src.
    MrMac(Reg, Reg, Reg, MulFmt, bool, bool),
    MrSat(Reg, MulFmt),
    MrRnd(Reg, MulFmt),
    /// `Rn = SAT MRx (fmt)`.
    MrSatTo(Reg, Reg, MulFmt),
    MrClear(Reg),
    /// `Rn = MRxF/B` part 0..2 (dst, acc, part).
    MrRead(Reg, Reg, u8),
    /// `MRxF/B = Rn` (acc, part, src). Two-address on acc.
    MrWrite(Reg, u8, Reg),
    /// `CALL <stub>`: the special-operand fix-up of an inline arithmetic operation
    /// (`dst`, operands `args`, see [`Fixup`]), always conditional (`IF cc CALL`). The stub is
    /// a leaf of this function emitted after its body ([`fixup_stub`]): it writes only `dst`
    /// and the status flags, uses no stack, loop or DAG register, and returns with
    /// `RTS (DB)`, so it is allowed inside hardware loops (PGR 4-74; docs/abi.md).
    Fixup(Fixup, Reg, Vec<Reg>),
    /// A SHARC+ 64-bit float operation (crate::dp, `-mcpu=adsp-2156x`): its operands in
    /// template order, a pair operand as two registers (low, high: even, odd after allocation).
    Dp(crate::dp::DpKind, Vec<Reg>),
}

/// The out-of-line fix-ups of [`Comp::Fixup`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Fixup {
    /// Unsigned conversion when the signed FLOAT result was negative.
    UnsignedFloat,
    /// `a / b` with `args = [a, b, MANT a]` when an operand is zero, denormal, infinite or
    /// NaN: `a * RECIPS b` if `a` is normal, else `RECIPS(RECIPS(a) * b)`.
    Div,
    /// `sqrt(x)` with `args = [x]` when `x` is not a positive normal number:
    /// `RECIPS(RSQRTS x)`.
    Sqrt,
    /// [`Fixup::Div`] of a SIMD loop (crate::simd), called when an operand of either
    /// processing element's division is special, with `args = [a, b, MANT a, n]`,
    /// `n = NOT MAX(MANT a, MANT b)` (`n <= 0` iff an operand is special, exactly when
    /// `MAX + 1` tests GE): each processing element replaces its `dst` by the result of
    /// [`Fixup::Div`] only where its own `n <= 0`, by conditional computations (PGR 4-93:
    /// they test each element's own flags), without a branch.
    DivLanes,
}

/// Memory address forms (PGR 6-9, types 3, 14, 15).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Addr {
    /// `DM(sym + off)`, absolute.
    Abs(String, i32),
    /// `DM(off, Ix)`: pre-modify by an immediate, no update.
    Off(Reg, i32),
    /// `DM(Ix, Mx)`: post-modify, Ix updated.
    Post(Reg, Reg),
    /// `DM(Ix, imm)`: post-modify immediate, Ix updated.
    PostImm(Reg, i32),
    /// Word `off` of stack slot `slot`; becomes `Off(I6, ..)` in the frame pass.
    Slot(u32, i32),
    /// `DM(Mx, Ix)`: pre-modify by an M register, no update (PGR 6-9, type 3).
    PreM(Reg, Reg),
}

/// Immediate source for `ureg = <data32>`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Imm {
    Num(u32),
    Sym(String, i32),
}

/// A machine instruction.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum MI {
    Label(u32),
    Comp(Option<Cc>, Comp),
    /// `[IF cond] dst = src` (type 5, ureg move).
    Mov(Option<Cc>, Reg, Reg),
    /// `dst = <data32>` (type 17).
    Li(Reg, Imm),
    Ld(Reg, bool, Addr),
    /// Predicated, non-updating offset load after allocation (type 4, PGR 9-4..9-22).
    LdIf(Cc, Reg, bool, Addr),
    St(Reg, bool, Addr),
    /// SIMD access naming the PEy complement of the data register (PGR 6-27, table 6-4):
    /// `Sd = DM(a)` loads PEy's `d` from `a` and PEx's `d` from `a + 1` (the reverse of
    /// [`MI::Ld`]); it lets a stream walked downwards meet an upward one in the same lanes.
    /// Only inside SIMD regions, only with `Post(I, M)` / `Off` addresses (type 3/15 ureg).
    LdC(Reg, bool, Addr),
    /// `DM(a) = Sd`: PEy's `d` to `a`, PEx's `d` to `a + 1`.
    StC(Reg, bool, Addr),
    /// `dst = address of word `off` of stack slot`; becomes a MODIFY of I6.
    SlotAddr(Reg, u32, i32),
    /// `[dst =] MODIFY(src, imm)` (types 7/19).
    Modify(Reg, Reg, i32),
    /// `MODIFY(dst, Mx)` style with an M register: dst = src + m (type 7).
    ModifyM(Reg, Reg, Reg),
    Jump(Option<Cc>, u32, bool),
    /// Direct call through CJUMP (docs/abi.md); `clobbers` the caller-saved set.
    Call(String),
    /// Indirect call; the target address is in the given register.
    CallInd(Reg),
    /// Function return sequence (docs/abi.md), filled in by the frame pass.
    Ret,
    Rti,
    /// `JUMP (Mx, Ix) [(DB)]` (type 9, indirect through DAG2).
    JumpInd(Reg, Reg, bool),
    /// `RFRAME` (type 25a): I7 = I6, I6 = DM(0, I6) (PGR 4-120).
    Rframe,
    /// `CALL __sharc_save_r<n>`: the shared prologue routine of libsharc-rt saves the first
    /// `n` registers of [`shared_regs`] at `DM(-2 - k, I6)` (docs/abi.md, -Os functions).
    SaveRegs(u8),
    /// `CALL __sharc_save_i<n>`: stores the first `n` registers of [`SHARED_ISAVE`] at
    /// `DM(-k, I4)` (the prologue sets I4 to the start of that part of the save area).
    SaveIRegs(u8),
    /// `CALL __sharc_restore_i<n>`: loads them back from `DM(-k, I4)`.
    RestoreIRegs(u8),
    /// `JUMP __sharc_restore_r<n>`: restores the first `n` registers of [`shared_regs`] from
    /// `DM(-2 - k, I6)` and returns (`I12 = DM(-1, I6)`, `JUMP (M14, I12) (DB)`, `RFRAME`).
    RestoreRet(u8),
    /// `LCNTR = count, DO end UNTIL LCE;`.
    Do(Reg, u32),
    /// Pseudo: the DO loop with this end label closes after the preceding instruction
    /// (resolved by `peep::finish_loops`).
    LoopEnd(u32),
    Bit(&'static str, Sys, u32),
    PushSts,
    PopSts,
    Nop,
    Idle,
    /// Verbatim assembly (inline asm, prologue fragments).
    Raw(String),
    /// Inline assembly with operands (`asm("..." : outputs : inputs : clobbers)`, the
    /// constraint syntax of [`crate::isel`]): template with `%N` / `%FN` operand references,
    /// the operands, and the physical registers it clobbers.
    Asm(Box<AsmBlock>),
    /// A multifunction instruction: one computation plus one or two data moves executing in
    /// the same cycle (types 1, 3, 4, 5; PGR 9-4..9-22). Parts are independent, so the
    /// listed order is also a valid sequential reading.
    Multi(Vec<MI>),
    /// A part of an instruction that makes a memory move of a volatile access, with the number
    /// of the move ([`crate::volorder`]): `Multi([Ld | St, Vol(n)])`. It has no code. No pass
    /// may move, drop, repeat or pair an instruction with a part it does not know.
    Vol(u32),
    /// Source position for the line table: `.loc` (file name resolved by the emitter).
    Loc(String, u32, u32),
    /// Start of a SIMD region (PGR 3-40): `(d, s)` copies the data register `s` into the PEy
    /// complement of `d` (`Sd = Rs`: loop invariants with `d == s`, zero partial sums of
    /// reductions), then `BIT SET MODE1 PEYEN | extra; NOP;` (one instruction of effect
    /// latency, PGR 3-41). `extra`: further MODE1 bits for the region, [`BDCST1`] and
    /// [`BDCST9`] (broadcast loads through I1 / I9, PGR 6-28).
    SimdOn(Vec<(Reg, Reg)>, u32),
    /// End of a SIMD region: `BIT CLR MODE1 PEYEN | extra; NOP;` (the same `extra` bits).
    SimdOff(u32),
    /// The copies of a SIMD start whose region is empty, without the region: `Sd = Rs` for each
    /// `(d, s)` in SISD mode (type 5 ureg transfers, PGR 2-6), as [`SimdOn`]'s copies run
    /// before its MODE1 write ([`crate::peep::drop_empty_simd`]).
    ToS(Vec<(Reg, Reg)>),
    /// `dst = Sn` with `Sn` the PEy complement of `src` (type 5 ureg transfer in SISD mode,
    /// PGR 2-6 table 2-3): reads a reduction's PEy partial sum after a SIMD region.
    FromS(Reg, Reg),
    /// `Rx <-> Sy`: exchanges PEx's data register `x` with PEy's data register `y` (type 5,
    /// PGR 2-7, 9-22; "does the same operation in SISD and SIMD modes"). Both operands are
    /// read and written, each in one half only: `x`'s PEy half and `y`'s PEx half keep their
    /// values. With a computation in the same instruction it forms a type 5 multifunction
    /// instruction. Moves values between lanes: the 2x2 transpose of two planar streams and
    /// the carried operand of a skewed cascade.
    Swap(Reg, Reg),
    /// Pseudo: accumulator copy `dst = src` through the data register `tmp` (MR parts,
    /// PGR 3-15); expanded after allocation, removed when both get the same register.
    MrCopy(Reg, Reg, Reg),
    /// Pseudo: keeps registers alive / defined here (lowered to nothing).
    Use(Vec<Reg>),
    Def(Vec<Reg>),
    /// Pseudo: a circular buffer starts in index register `i` (`CircSet(i, base, ptr, len)`),
    /// expanded after allocation ([`expand_circ`]) to `Bn = base; In = ptr; Ln = len`. The
    /// B write also loads In (PGR 6-23), so the I write follows it; with Ln non-zero every
    /// post-modify access and MODIFY through In wraps into `[Bn, Bn + Ln)` (PGR 6-22, 6-11).
    CircSet(Reg, Reg, Reg, Reg),
    /// Pseudo: the circular buffer in index register `i` ends: `Ln = 0` (docs/abi.md: every
    /// L register is 0 at a call, return and function boundary). Reads `i`, so the
    /// register stays reserved for the buffer until here.
    CircClr(Reg),
}

// TRLC-LINKS: REQ-TC-171
/// A direct call: `CJUMP f (DB)` (docs/abi.md), followed by the linkage pushes in its delay
/// slots. On SHARC+ the same effect is spelled out, `R2 = I6; I6 = I7; JUMP f (DB)`: CJUMP's
/// write of I6 and I7 stalls the push through I7 in its first delay slot six cycles (PRM
/// table 4-40 rows 1-2), register moves do not (an I6 address use of the callee is four
/// instructions later). The MIR keeps one call instruction with CJUMP's effect.
fn call_text(f: &str) -> String {
    if crate::target::cpu().has_dp() {
        format!("R2 = I6;\n    I6 = I7;\n    JUMP {} (DB)", f)
    } else {
        format!("CJUMP {} (DB)", f)
    }
}

/// Formats a data register as `R<n>` or `F<n>` (or `%v<n>` before allocation).
fn rf(r: Reg, float: bool) -> String {
    match r {
        Reg::R(n) => format!("{}{}", if float { 'F' } else { 'R' }, n),
        other => reg_name(other),
    }
}

/// The PEy complement name `S<n>` of a data register (`%v<n>` before allocation).
fn s_name(r: Reg) -> String {
    match r {
        Reg::R(n) => format!("S{}", n),
        other => format!("S({})", reg_name(other)),
    }
}

pub fn reg_name(r: Reg) -> String {
    match r {
        Reg::V(n) => format!("%v{}", n),
        Reg::R(n) => format!("R{}", n),
        Reg::I(n) => format!("I{}", n),
        Reg::M(n) => format!("M{}", n),
        Reg::Mr(_) => format!("MR{}", mr_suffix(r)),
        Reg::Sys(s) => s.name(),
        Reg::LoopImm(n) => n.to_string(),
    }
}

fn mr_suffix(acc: Reg) -> char {
    match acc {
        Reg::Mr(true) => 'B',
        _ => 'F',
    }
}

fn mod_str(f: MulFmt, rnd: bool) -> String {
    format!("({}{})", f.letters(), if rnd { "R" } else { "" })
}

/// One-input multiplier modifier (mod2/mod3, PGR Table 3-6).
fn mod1_str(f: MulFmt) -> String {
    format!(
        "({}{})",
        if f.signed() { 'S' } else { 'U' },
        if f.frac { 'F' } else { 'I' }
    )
}

/// Replaces each placeholder of `t` (`{d}`, `{a}`, `{b}`) by its text, once.
// TRLC-LINKS: REQ-TC-052
fn fill(t: &str, subs: &[(&str, String)]) -> String {
    subs.iter()
        .fold(t.to_string(), |s, (k, v)| s.replacen(k, v, 1))
}

/// The assembly forms of the two-operand operations other than `Mul`, with whether the
/// destination and the two operands are float registers.
const OP2_FORMS: [(Op2, &str, [bool; 3]); 26] = [
    (Op2::Add, "{d} = {a} + {b}", [false; 3]),
    (Op2::Sub, "{d} = {a} - {b}", [false; 3]),
    (Op2::AddCi, "{d} = {a} + {b} + CI", [false; 3]),
    (Op2::SubCi, "{d} = {a} - {b} + CI - 1", [false; 3]),
    (Op2::And, "{d} = {a} AND {b}", [false; 3]),
    (Op2::Or, "{d} = {a} OR {b}", [false; 3]),
    (Op2::Xor, "{d} = {a} XOR {b}", [false; 3]),
    (Op2::Min, "{d} = MIN({a}, {b})", [false; 3]),
    (Op2::Max, "{d} = MAX({a}, {b})", [false; 3]),
    (Op2::Clip, "{d} = CLIP {a} BY {b}", [false; 3]),
    (Op2::FAdd, "{d} = {a} + {b}", [true; 3]),
    (Op2::FSub, "{d} = {a} - {b}", [true; 3]),
    (Op2::FAbsAdd, "{d} = ABS ({a} + {b})", [true; 3]),
    (Op2::FAbsSub, "{d} = ABS ({a} - {b})", [true; 3]),
    (Op2::FMin, "{d} = MIN({a}, {b})", [true; 3]),
    (Op2::FMax, "{d} = MAX({a}, {b})", [true; 3]),
    (Op2::FCopysign, "{d} = {a} COPYSIGN {b}", [true; 3]),
    (Op2::FClip, "{d} = CLIP {a} BY {b}", [true; 3]),
    (Op2::FloatBy, "{d} = FLOAT {a} BY {b}", [true, false, false]),
    (Op2::FixBy, "{d} = FIX {a} BY {b}", [false, true, false]),
    (Op2::TruncBy, "{d} = TRUNC {a} BY {b}", [false, true, false]),
    (Op2::Scalb, "{d} = SCALB {a} BY {b}", [true, true, false]),
    (Op2::Lshift, "{d} = LSHIFT {a} BY {b}", [false; 3]),
    (Op2::Ashift, "{d} = ASHIFT {a} BY {b}", [false; 3]),
    (Op2::Rot, "{d} = ROT {a} BY {b}", [false; 3]),
    (Op2::FMul, "{d} = {a} * {b}", [true; 3]),
];

/// The assembly forms of the one-operand operations without an immediate, with whether the
/// destination and the operand are float registers.
const OP1_FORMS: [(Op1, &str, [bool; 2]); 18] = [
    (Op1::Pass, "{d} = PASS {a}", [false, false]),
    (Op1::Neg, "{d} = -{a}", [false, false]),
    (Op1::Abs, "{d} = ABS {a}", [false, false]),
    (Op1::Not, "{d} = NOT {a}", [false, false]),
    (Op1::Inc, "{d} = {a} + 1", [false, false]),
    (Op1::Dec, "{d} = {a} - 1", [false, false]),
    (Op1::FPass, "{d} = PASS {a}", [true, true]),
    (Op1::FNeg, "{d} = -{a}", [true, true]),
    (Op1::FAbs, "{d} = ABS {a}", [true, true]),
    (Op1::Float, "{d} = FLOAT {a}", [true, false]),
    (Op1::Fix, "{d} = FIX {a}", [false, true]),
    (Op1::Trunc, "{d} = TRUNC {a}", [false, true]),
    (Op1::Rnd, "{d} = RND {a}", [true, true]),
    (Op1::Recips, "{d} = RECIPS {a}", [true, true]),
    (Op1::Rsqrts, "{d} = RSQRTS {a}", [true, true]),
    (Op1::Mant, "{d} = MANT {a}", [false, true]),
    (Op1::Logb, "{d} = LOGB {a}", [false, true]),
    (Op1::Leftz, "{d} = LEFTZ {a}", [false, false]),
];

/// `Rd = Ra op Rb` in assembly syntax.
// TRLC-LINKS: REQ-TC-052, REQ-TC-056
fn op2_text(op: Op2, [d, a, b]: [Reg; 3]) -> String {
    if let Op2::Mul(m, rnd) = op {
        let r = |x: Reg| rf(x, false);
        return format!("{} = {} * {} {}", r(d), r(a), r(b), mod_str(m, rnd));
    }
    let (t, fl) = OP2_FORMS
        .iter()
        .find(|(o, ..)| *o == op)
        .map(|(_, t, fl)| (*t, *fl))
        .expect("every Op2 but Mul is in OP2_FORMS");
    fill(
        t,
        &[
            ("{d}", rf(d, fl[0])),
            ("{a}", rf(a, fl[1])),
            ("{b}", rf(b, fl[2])),
        ],
    )
}

/// `Rd = op Ra BY <field>` (FEXT, FDEP) in assembly syntax (`d`, `a` already named).
// TRLC-LINKS: REQ-TC-052
fn op1_field_text(op: Op1, d: &str, a: &str) -> String {
    match op {
        Op1::Fext(p, l, se) => format!(
            "{} = FEXT {} BY {}:{}{}",
            d,
            a,
            p,
            l,
            if se { " (SE)" } else { "" }
        ),
        Op1::Fdep(p, l) => format!("{} = FDEP {} BY {}:{}", d, a, p, l),
        _ => unreachable!("not a bit-field operation"),
    }
}

/// `Rd = op Ra BY <imm>` (shifts, rotations, bit set and clear) and the bit-field
/// operations in assembly syntax.
// TRLC-LINKS: REQ-TC-052
fn op1_imm_text(op: Op1, d: Reg, a: Reg) -> String {
    let (d, a) = (rf(d, false), rf(a, false));
    let (name, n) = match op {
        Op1::LshiftI(n) => ("LSHIFT", i32::from(n)),
        Op1::AshiftI(n) => ("ASHIFT", i32::from(n)),
        Op1::RotI(n) => ("ROT", i32::from(n)),
        Op1::BsetI(n) => ("BSET", i32::from(n)),
        Op1::BclrI(n) => ("BCLR", i32::from(n)),
        _ => return op1_field_text(op, &d, &a),
    };
    format!("{} = {} {} BY {}", d, name, a, n)
}

/// `Rd = op Ra` in assembly syntax.
// TRLC-LINKS: REQ-TC-052, REQ-TC-056
fn op1_text(op: Op1, d: Reg, a: Reg) -> String {
    match OP1_FORMS.iter().find(|(o, ..)| *o == op) {
        Some((_, t, fl)) => fill(t, &[("{d}", rf(d, fl[0])), ("{a}", rf(a, fl[1]))]),
        None => op1_imm_text(op, d, a),
    }
}

impl Comp {
    /// Comparisons and the bit test in assembly syntax.
    // TRLC-LINKS: REQ-TC-052
    fn compare_text(&self) -> String {
        match self {
            Comp::Comp(a, b) => format!("COMP({}, {})", rf(*a, false), rf(*b, false)),
            Comp::CompU(a, b) => format!("COMPU({}, {})", rf(*a, false), rf(*b, false)),
            Comp::FComp(a, b) => format!("COMP({}, {})", rf(*a, true), rf(*b, true)),
            Comp::Btst(a, n) => format!("BTST {} BY {}", rf(*a, false), n),
            _ => unreachable!("not a comparison"),
        }
    }

    /// The multiplier operations on an accumulator in assembly syntax.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn mr_text(&self) -> String {
        match self {
            Comp::MrMul(acc, a, b, m, rnd) => format!(
                "{} = {} * {} {}",
                reg_name(*acc),
                rf(*a, false),
                rf(*b, false),
                mod_str(*m, *rnd)
            ),
            Comp::MrMac(acc, a, b, m, sub, rnd) => format!(
                "{} = {} {} {} * {} {}",
                reg_name(*acc),
                reg_name(*acc),
                if *sub { '-' } else { '+' },
                rf(*a, false),
                rf(*b, false),
                mod_str(*m, *rnd)
            ),
            Comp::MrSat(acc, m) => format!(
                "{} = SAT {} {}",
                reg_name(*acc),
                reg_name(*acc),
                mod1_str(*m)
            ),
            Comp::MrRnd(acc, m) => format!(
                "{} = RND {} {}",
                reg_name(*acc),
                reg_name(*acc),
                mod1_str(*m)
            ),
            _ => self.mr_part_text(),
        }
    }

    /// Reads, writes and clears of an accumulator (or its parts) in assembly syntax.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn mr_part_text(&self) -> String {
        match self {
            Comp::MrSatTo(d, acc, m) => format!(
                "{} = SAT {} {}",
                rf(*d, false),
                reg_name(*acc),
                mod1_str(*m)
            ),
            Comp::MrClear(acc) => format!("{} = 0", reg_name(*acc)),
            Comp::MrRead(d, acc, p) => match acc {
                Reg::Mr(_) => format!("{} = MR{}{}", rf(*d, false), p, mr_suffix(*acc)),
                v => format!("{} = MR{}({})", rf(*d, false), p, reg_name(*v)),
            },
            Comp::MrWrite(acc, p, s) => match acc {
                Reg::Mr(_) => format!("MR{}{} = {}", p, mr_suffix(*acc), rf(*s, false)),
                v => format!("MR{}({}) = {}", p, reg_name(*v), rf(*s, false)),
            },
            _ => unreachable!("not an accumulator operation"),
        }
    }
}

impl fmt::Display for Comp {
    // TRLC-LINKS: REQ-TC-056, REQ-TC-170
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let text = match self {
            Comp::Op2(op, d, a, b) => op2_text(*op, [*d, *a, *b]),
            Comp::Op1(op, d, a) => op1_text(*op, *d, *a),
            Comp::Comp(..) | Comp::CompU(..) | Comp::FComp(..) | Comp::Btst(..) => {
                self.compare_text()
            }
            Comp::Fixup(k, d, a) => format!("CALL {}", fixup_label("", (*k, *d, a))),
            Comp::Dp(k, regs) => crate::dp::text(*k, regs),
            _ => self.mr_text(),
        };
        f.write_str(&text)
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-056
/// The label of the [`Comp::Fixup`] stub of function `func` for these registers: one stub per
/// distinct register assignment (a loop copied by the scheduler shares it).
pub fn fixup_label(func: &str, (k, d, args): (Fixup, Reg, &[Reg])) -> String {
    let mut s = format!(
        ".L{}_fx{}_{}",
        func,
        match k {
            Fixup::UnsignedFloat => "ufloat",
            Fixup::Div => "div",
            Fixup::Sqrt => "sqrt",
            Fixup::DivLanes => "divl",
        },
        reg_name(d)
    );
    for a in args {
        s.push('_');
        s.push_str(&reg_name(*a));
    }
    s
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-056
/// The stub of a [`Comp::Fixup`] (allocated registers), as assembly lines: label lines end
/// in `:`, instruction lines have no `;`. `dst` differs from every operand (it is live into
/// the conditional call with them), so it serves as the stub's scratch register. Results
/// are the same in either RND32 mode.
pub fn fixup_stub(func: &str, (k, d, args): (Fixup, Reg, &[Reg])) -> Vec<String> {
    let l = fixup_label(func, (k, d, args));
    let f = |r: Reg| rf(r, true);
    let r = |r: Reg| rf(r, false);
    match (k, args) {
        // Keep the low bit sticky. Rounding before exact doubling gives the
        // same binary32 result as FLOAT BY (scale + 1) without another scratch.
        (Fixup::UnsignedFloat, [x, scale]) => vec![
            format!("{}:", l),
            format!("{} = LSHIFT {} BY -1", r(d), r(*x)),
            format!("BTST {} BY 0", r(*x)),
            format!("IF NOT SZ {} = BSET {} BY 0", r(d), r(d)),
            format!("{} = FLOAT {} BY {}", f(d), r(d), r(*scale)),
            "RTS (DB)".into(),
            format!("{} = RND {}", f(d), f(d)),
            format!("{} = {} + {}", f(d), f(d), f(d)),
        ],
        (Fixup::Div, [a, b, ma]) => div_stub(&l, [d, *a, *b, *ma]),
        (Fixup::DivLanes, [a, b, ma, n]) => div_lanes_stub(&l, [d, *a, *b, *ma, *n]),
        // RSQRTS: +-0 -> +-inf, +inf -> +0, negative or NaN -> NaN; RECIPS maps them to
        // +-0, +inf and NaN (sir::arith::fsqrt).
        (Fixup::Sqrt, [x]) => vec![
            format!("{}:", l),
            format!("{} = RSQRTS {}", f(d), f(*x)),
            "RTS (DB)".into(),
            format!("{} = RECIPS {}", f(d), f(d)),
            "NOP".into(),
        ],
        _ => unreachable!("fix-up with the wrong operands"),
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-056
/// The stub of [`Fixup::Div`]. For a normal a (MANT a is neither 0 nor all ones, so MANT a + 1 < 0), b is the special
/// operand and a * RECIPS b gives the result; otherwise RECIPS(RECIPS(a) * b)
/// (a = inf with |b| >= 2^126: RECIPS b is 0, but RECIPS a * b is 0, RECIPS 0 = inf).
fn div_stub(l: &str, [d, a, b, ma]: [Reg; 4]) -> Vec<String> {
    let f = |r: Reg| rf(r, true);
    let r = |r: Reg| rf(r, false);
    vec![
        format!("{}:", l),
        format!("{} = {} + 1", r(d), r(ma)),
        format!("IF GE JUMP {}_b", l),
        format!("{} = RECIPS {}", f(d), f(b)),
        "RTS (DB)".into(),
        format!("{} = {} * {}", f(d), f(a), f(d)),
        "NOP".into(),
        format!("{}_b:", l),
        format!("{} = RECIPS {}", f(d), f(a)),
        format!("{} = {} * {}", f(d), f(d), f(b)),
        "RTS (DB)".into(),
        format!("{} = RECIPS {}", f(d), f(d)),
        "NOP".into(),
    ]
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-056
/// The stub of [`Fixup::DivLanes`]: per processing element, without branches (a SIMD branch tests both elements):
/// where n <= 0, d = a * RECIPS b; then where MANT a >= -1 (NOT MANT a <= 0; a is
/// special), d = RECIPS(RECIPS(a) * b), as [`Fixup::Div`]. Multiplications leave the
/// ALU flags; MANT a is restored (NOT twice), n is only passed.
fn div_lanes_stub(l: &str, [d, a, b, ma, n]: [Reg; 5]) -> Vec<String> {
    let f = |r: Reg| rf(r, true);
    let r = |r: Reg| rf(r, false);
    vec![
        format!("{}:", l),
        format!("{} = PASS {}", r(n), r(n)),
        format!("IF LE {} = RECIPS {}", f(d), f(b)),
        format!("{} = PASS {}", r(n), r(n)),
        format!("IF LE {} = {} * {}", f(d), f(a), f(d)),
        format!("{} = NOT {}", r(ma), r(ma)),
        format!("IF LE {} = RECIPS {}", f(d), f(a)),
        format!("{} = PASS {}", r(ma), r(ma)),
        format!("IF LE {} = {} * {}", f(d), f(d), f(b)),
        "RTS (DB)".into(),
        format!("IF LE {} = RECIPS {}", f(d), f(d)),
        format!("{} = NOT {}", r(ma), r(ma)),
    ]
}

fn space(pm: bool) -> &'static str {
    if pm {
        "PM"
    } else {
        "DM"
    }
}

/// The memory-mapped registers lie below this address and no memory does (PGR chapter 7, "IOP
/// register space": 0x0000 0000 to 0x0003 FFFF; `Cpu::low_registers`).
pub(crate) const REGISTERS_END: u32 = 0x4_0000;

// TRLC-LINKS: REQ-TC-052
/// The address of the memory-mapped register `n`: an absolute address without a symbol.
pub(crate) fn register(n: u32) -> Addr {
    Addr::Abs(String::new(), n as i32)
}

fn addr_str(pm: bool, a: &Addr) -> String {
    let place = match a {
        Addr::Abs(s, o) if s.is_empty() => format!("0x{:X}", o),
        Addr::Abs(s, o) => imm_str(&Imm::Sym(s.clone(), *o)),
        Addr::Off(i, o) => format!("{}, {}", o, reg_name(*i)),
        Addr::Post(a, b) | Addr::PreM(b, a) => format!("{}, {}", reg_name(*a), reg_name(*b)),
        Addr::PostImm(i, o) => format!("{}, {}", reg_name(*i), o),
        Addr::Slot(s, o) => format!("<slot{}+{}>", s, o),
    };
    format!("{}({place})", space(pm))
}

fn imm_str(i: &Imm) -> String {
    match i {
        Imm::Num(n) => format!("0x{:X}", n),
        Imm::Sym(s, 0) => s.clone(),
        Imm::Sym(s, o) => format!("{} + {}", s, o),
    }
}

/// Label name for a function-local label.
/// The callee-saved data registers in the order of the shared save/restore routines
/// (`__sharc_save_r<n>` / `__sharc_restore_r<n>`, libsharc-rt): the allocator's order, so
/// a function's saved registers are usually a prefix.
pub const SHARED_SAVE: [u8; 10] = [3, 5, 6, 7, 9, 10, 11, 13, 14, 15];

/// The callee-saved DAG index registers in the order of `__sharc_save_i<n>` /
/// `__sharc_restore_i<n>` (the allocator's order: DAG1, then DAG2).
pub const SHARED_ISAVE: [u8; 11] = [0, 1, 2, 3, 5, 8, 9, 10, 11, 14, 15];

/// The extended 2137x entries include DAG1 indices after the data registers.
pub(crate) fn shared_regs(n: u8) -> impl Iterator<Item = Reg> {
    SHARED_SAVE
        .into_iter()
        .map(Reg::R)
        .chain(SHARED_ISAVE.into_iter().map(Reg::I))
        .take(n as usize)
}

/// The file name of a [`MI::Loc`] that is not a line marker but a loop bound
/// (`#pragma loop_count`): `Loc(WCET_LOOP + id, max, min)`, placed after the label of the
/// loop's header block and kept inside the loop by every pass (the pipeliner puts it in its
/// kernel and its fallback loop). [`crate::emit`] turns it into a `.wcet.loops` entry for
/// the innermost loop around it.
pub const WCET_LOOP: &str = "\u{1}wcet-loop:";

/// `IF cc ` for a conditional instruction, nothing otherwise.
// TRLC-LINKS: REQ-TC-052
fn cond_text(c: &Option<Cc>) -> String {
    c.map_or(String::new(), |c| format!("IF {} ", c.name()))
}

/// The syntax rank of a part of a multifunction instruction (PGR 9-5, 11-92): compute
/// (multiplier before ALU), then the DM move, then the PM move.
// TRLC-LINKS: REQ-TC-053, REQ-TC-242
fn multi_rank(m: &MI) -> u8 {
    match m {
        MI::Comp(
            _,
            Comp::Op2(Op2::FMul | Op2::Mul(..), ..) | Comp::MrMac(..) | Comp::MrMul(..),
        ) => 0,
        // A dual add/subtract lists the addition first (PGR 12-13).
        MI::Comp(_, Comp::Op2(Op2::FSub | Op2::Sub, ..)) => 2,
        MI::Comp(..) => 1,
        MI::Ld(_, true, _) | MI::St(_, true, _) | MI::LdC(_, true, _) | MI::StC(_, true, _) => 4,
        _ => 3,
    }
}

/// A multifunction instruction as assembly, its parts in syntax order.
// TRLC-LINKS: REQ-TC-053, REQ-TC-242
fn multi_asm(v: &[MI], func: &str) -> String {
    let mut parts: Vec<&MI> = v.iter().collect();
    parts.sort_by_key(|m| multi_rank(m));
    parts
        .iter()
        .filter(|m| !matches!(m, MI::Vol(_)))
        .map(|m| m.asm(func))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The start of a SIMD region as assembly: the PEy copies, then the MODE1 write and its NOP.
// TRLC-LINKS: REQ-TC-053, REQ-TC-1280
fn simd_on_asm(rs: &[(Reg, Reg)], extra: u32) -> String {
    let mut v = s_copies_asm(rs);
    v.push(format!("BIT SET MODE1 0x{:X}", PEYEN | (extra & !FILLED)));
    v.extend(latency_nop(extra));
    v.join(";\n    ")
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-1280
/// The end of a SIMD region as assembly: the MODE1 write and its NOP.
fn simd_off_asm(extra: u32) -> String {
    let mut v = vec![format!("BIT CLR MODE1 0x{:X}", PEYEN | (extra & !FILLED))];
    v.extend(latency_nop(extra));
    v.join(";\n    ")
}

// TRLC-LINKS: REQ-TC-1280
/// The NOP of a SIMD toggle's effect latency, unless the next instruction fills the slot
/// ([`crate::modefill::FILLED`]).
fn latency_nop(extra: u32) -> Option<String> {
    (extra & FILLED == 0).then(|| "NOP".to_string())
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-697
/// The `Sd = Rs` copies of a SIMD start ([`MI::SimdOn`], [`MI::ToS`]).
fn s_copies_asm(rs: &[(Reg, Reg)]) -> Vec<String> {
    rs.iter()
        .map(|r| match r {
            (Reg::R(d), Reg::R(n)) => format!("S{} = R{}", d, n),
            (d, o) => format!("<simd copy {} {}>", reg_name(*d), reg_name(*o)),
        })
        .collect()
}

pub fn label(func: &str, n: u32) -> String {
    format!(".L{}_{}", func, n)
}

impl MI {
    // TRLC-LINKS: REQ-TC-1524
    /// A long-word move of PX, `PX = DM(a) (LW)` or `DM(a) = PX (LW)`: the load or store of
    /// an aligned 40-bit float (docs/abi.md, "40-bit values in memory"). It reads or writes
    /// the two words `a` and `a + 1`, PX1 at `a`, which must be even (the processor takes the
    /// pair below an odd address, PGR 6-8). Addresses: `Off`, `Abs`, `Post`, `PreM` (the
    /// type 3 and 15 forms of a universal register; no immediate post-modify, no frame slot).
    pub fn is_lw(&self) -> bool {
        matches!(
            self,
            MI::Ld(Reg::Sys(Sys::Px), ..) | MI::St(Reg::Sys(Sys::Px), ..)
        )
    }

    // TRLC-LINKS: REQ-TC-1524
    /// The words of memory a load or store touches from its address on: 2 for a long-word
    /// move of PX and for the SIMD forms, 1 otherwise.
    pub fn mem_words(&self) -> i32 {
        match self {
            MI::LdC(..) | MI::StC(..) => 2,
            m if m.is_lw() => 2,
            _ => 1,
        }
    }

    // TRLC-LINKS: REQ-TC-054, REQ-TC-056, REQ-TC-711
    /// Part of a 40-bit window of an inline exact division or square root: the MODE1 RND32
    /// clear or set, or the NOP of its effect latency. Both processing elements share MODE1,
    /// so the window means the same in SIMD mode.
    pub fn is_rnd_window_op(&self) -> bool {
        matches!(self, MI::Bit("SET" | "CLR", Sys::Mode1, RND32) | MI::Nop)
    }

    /// A loop-bound marker (see [`WCET_LOOP`]): (id, max, min).
    pub fn wcet_loop(&self) -> Option<(&str, u32, u32)> {
        match self {
            MI::Loc(f, max, min) => f.strip_prefix(WCET_LOOP).map(|id| (id, *max, *min)),
            _ => None,
        }
    }

    /// `Rd = Sn` (FromS) or `Rx <-> Sy` (Swap) in assembly syntax.
    fn s_transfer_asm(&self) -> String {
        let (d, x, op) = match self {
            MI::FromS(d, x) => (d, x, "="),
            MI::Swap(x, y) => (x, y, "<->"),
            _ => unreachable!("not an S-register transfer"),
        };
        match x {
            Reg::R(n) => format!("{} {} S{}", reg_name(*d), op, n),
            o => format!("{} {} <S of {}>", reg_name(*d), op, reg_name(*o)),
        }
    }

    // TRLC-LINKS: REQ-TC-056, REQ-TC-242, REQ-TC-171
    /// Formats the instruction as assembly (without the trailing `;`), for function `func`.
    pub fn asm(&self, func: &str) -> String {
        match self {
            MI::Label(_) | MI::Jump(..) | MI::Do(..) | MI::LoopEnd(_) => self.flow_asm(func),
            MI::Comp(..) | MI::Mov(..) | MI::Li(..) => self.compute_asm(func),
            MI::LdIf(cc, d, pm, a) => format!(
                "{}{} = {}",
                cond_text(&Some(*cc)),
                reg_name(*d),
                addr_str(*pm, a)
            ),
            MI::Ld(..)
            | MI::St(..)
            | MI::LdC(..)
            | MI::StC(..)
            | MI::SlotAddr(..)
            | MI::Modify(..)
            | MI::ModifyM(..) => self.mem_asm(),
            MI::Call(_)
            | MI::CallInd(_)
            | MI::Ret
            | MI::Rti
            | MI::JumpInd(..)
            | MI::Rframe
            | MI::SaveRegs(_)
            | MI::SaveIRegs(_)
            | MI::RestoreIRegs(_)
            | MI::RestoreRet(_) => self.call_asm(),
            MI::Multi(v) => multi_asm(v, func),
            _ => self.misc_asm(),
        }
    }

    /// Whether the assembly form is surely one statement: most instructions, told without
    /// writing the text (the cost estimates count the words of every instruction).
    // TRLC-LINKS: REQ-TC-330, REQ-TC-1312
    pub(crate) fn one_statement(&self) -> bool {
        match self {
            MI::Comp(_, c) => !matches!(c, Comp::Dp(..)),
            MI::Multi(v) => v.iter().all(MI::one_statement),
            MI::Mov(..)
            | MI::Li(..)
            | MI::Ld(..)
            | MI::St(..)
            | MI::LdIf(..)
            | MI::LdC(..)
            | MI::StC(..)
            | MI::Modify(..)
            | MI::ModifyM(..)
            | MI::Jump(..)
            | MI::Do(..)
            | MI::Bit(..)
            | MI::Nop => true,
            _ => false,
        }
    }

    /// Labels, jumps and hardware loops as assembly.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn flow_asm(&self, func: &str) -> String {
        match self {
            MI::Label(n) => format!("{}:", label(func, *n)),
            MI::Jump(c, l, db) => format!(
                "{}JUMP {}{}",
                cond_text(c),
                label(func, *l),
                if *db { " (DB)" } else { "" }
            ),
            MI::Do(c, l) => format!("LCNTR = {}, DO {} UNTIL LCE", reg_name(*c), label(func, *l)),
            MI::LoopEnd(l) => format!("// end of loop {}", label(func, *l)),
            _ => unreachable!("not a change of flow"),
        }
    }

    /// Computations, register moves and immediate loads as assembly.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-056
    fn compute_asm(&self, func: &str) -> String {
        match self {
            MI::Comp(c, Comp::Fixup(k, d, a)) => {
                format!("{}CALL {}", cond_text(c), fixup_label(func, (*k, *d, a)))
            }
            MI::Comp(c, comp) => format!("{}{}", cond_text(c), comp),
            MI::Mov(c, d, s) => format!("{}{} = {}", cond_text(c), reg_name(*d), reg_name(*s)),
            MI::Li(d, i) => format!("{} = {}", reg_name(*d), imm_str(i)),
            _ => unreachable!("not a computation or move"),
        }
    }

    /// Memory accesses and address computations as assembly.
    // TRLC-LINKS: REQ-TC-052
    fn mem_asm(&self) -> String {
        match self {
            // The whole PX moves as a long word (PGR 6-8): PX1 at the even address, PX2 above.
            MI::Ld(d, pm, a) => format!("{} = {}{}", reg_name(*d), addr_str(*pm, a), self.lw()),
            MI::St(s, pm, a) => format!("{} = {}{}", addr_str(*pm, a), reg_name(*s), self.lw()),
            MI::LdC(d, pm, a) => format!("{} = {}", s_name(*d), addr_str(*pm, a)),
            MI::StC(s, pm, a) => format!("{} = {}", addr_str(*pm, a), s_name(*s)),
            MI::SlotAddr(d, s, o) => format!("{} = <slot{}+{}>", reg_name(*d), s, o),
            _ => self.modify_asm(),
        }
    }

    /// The modifier of a long-word move, empty for any other access.
    fn lw(&self) -> &'static str {
        if self.is_lw() {
            " (LW)"
        } else {
            ""
        }
    }

    /// MODIFY instructions as assembly.
    // TRLC-LINKS: REQ-TC-052
    fn modify_asm(&self) -> String {
        match self {
            MI::Modify(d, s, imm) if d == s => format!("MODIFY({}, {})", reg_name(*s), imm),
            MI::Modify(d, s, imm) => {
                format!("{} = MODIFY({}, {})", reg_name(*d), reg_name(*s), imm)
            }
            MI::ModifyM(d, s, m) if d == s => format!("MODIFY({}, {})", reg_name(*s), reg_name(*m)),
            MI::ModifyM(d, s, m) => format!(
                "{} = MODIFY({}, {})",
                reg_name(*d),
                reg_name(*s),
                reg_name(*m)
            ),
            _ => unreachable!("not a MODIFY"),
        }
    }

    /// Calls, returns and indirect jumps as assembly.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-171
    fn call_asm(&self) -> String {
        match self {
            MI::Call(s) => call_text(s),
            MI::CallInd(r) => format!("<calli {}>", reg_name(*r)),
            MI::Ret => "<ret>".into(),
            MI::Rti => "RTI".into(),
            MI::JumpInd(m, i, db) => format!(
                "JUMP ({}, {}){}",
                reg_name(*m),
                reg_name(*i),
                if *db { " (DB)" } else { "" }
            ),
            _ => self.shared_frame_asm(),
        }
    }

    /// RFRAME and the calls of the shared save and restore routines as assembly.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-171
    fn shared_frame_asm(&self) -> String {
        match self {
            MI::Rframe => "RFRAME".into(),
            MI::SaveRegs(n) => format!("CALL __sharc_save_r{}", n),
            MI::SaveIRegs(n) => format!("CALL __sharc_save_i{}", n),
            MI::RestoreIRegs(n) => format!("CALL __sharc_restore_i{}", n),
            MI::RestoreRet(n) => format!("JUMP __sharc_restore_r{}", n),
            _ => unreachable!("not a frame instruction"),
        }
    }

    /// Mode and status instructions, verbatim and inline assembly as assembly.
    // TRLC-LINKS: REQ-TC-052
    fn misc_asm(&self) -> String {
        match self {
            MI::Bit(op, s, m) => format!("BIT {} {} 0x{:X}", op, s.name(), m),
            MI::PushSts => "PUSH STS".into(),
            MI::PopSts => "POP STS".into(),
            MI::Nop => "NOP".into(),
            MI::Idle => "IDLE".into(),
            MI::Raw(s) => s.clone(),
            _ => self.lane_asm(),
        }
    }

    /// Inline assembly, pseudos and the SIMD region and lane transfers as assembly.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn lane_asm(&self) -> String {
        match self {
            MI::Asm(a) => a.text(),
            MI::Use(_) | MI::Def(_) | MI::Vol(_) => String::new(),
            MI::SimdOn(rs, extra) => simd_on_asm(rs, *extra),
            MI::ToS(rs) => s_copies_asm(rs).join(";\n    "),
            MI::SimdOff(extra) => simd_off_asm(*extra),
            MI::FromS(..) | MI::Swap(..) => self.s_transfer_asm(),
            _ => self.pseudo_asm(),
        }
    }

    /// The pseudos expanded after allocation, and source positions, as assembly.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn pseudo_asm(&self) -> String {
        match self {
            MI::MrCopy(d, s, t) => format!(
                "<mrcopy {} = {} via {}>",
                reg_name(*d),
                reg_name(*s),
                reg_name(*t)
            ),
            MI::CircSet(i, b, p, l) => format!(
                "<circset {}: base {}, ptr {}, length {}>",
                reg_name(*i),
                reg_name(*b),
                reg_name(*p),
                reg_name(*l)
            ),
            MI::CircClr(i) => format!("<circclr {}>", reg_name(*i)),
            MI::Loc(f, l, c) => format!(".loc \"{}\" {} {}", f, l, c),
            _ => unreachable!("every instruction has an assembly form"),
        }
    }

    /// Registers of the shared save and restore sequences (`defs_uses`).
    fn frame_defs_uses(&self, d: &mut Regs, u: &mut Regs) {
        match self {
            MI::SaveRegs(n) => {
                u.extend(shared_regs(*n));
                if *n as usize > SHARED_SAVE.len() {
                    d.push(Reg::R(2));
                }
                u.push(Reg::I(6));
            }
            MI::SaveIRegs(n) => {
                u.extend(SHARED_ISAVE[..*n as usize].iter().map(|r| Reg::I(*r)));
                u.push(Reg::I(4));
                d.push(Reg::R(2));
            }
            MI::RestoreIRegs(n) => {
                d.extend(SHARED_ISAVE[..*n as usize].iter().map(|r| Reg::I(*r)));
                d.push(Reg::R(2));
                u.push(Reg::I(4));
            }
            MI::RestoreRet(n) => {
                d.extend(shared_regs(*n));
                if *n as usize > SHARED_SAVE.len() {
                    d.push(Reg::R(2));
                }
                d.extend([Reg::I(12), Reg::I(6), Reg::I(7)]);
                u.extend([Reg::I(6), Reg::M(14)]);
            }
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-242
    /// An access of memory over the PM bus.
    pub fn on_pm(&self) -> bool {
        matches!(
            self,
            MI::Ld(_, true, _)
                | MI::LdIf(_, _, true, _)
                | MI::St(_, true, _)
                | MI::LdC(_, true, _)
                | MI::StC(_, true, _)
        )
    }

    // TRLC-LINKS: REQ-TC-056, REQ-TC-170
    /// Registers read and written. Physical and virtual alike.
    pub fn defs_uses(&self) -> (Regs, Regs) {
        let mut d = Regs::default();
        let mut u = Regs::default();
        self.own_defs_uses(&mut d, &mut u);
        self.base_loads_index(&mut d, &mut u);
        (d, u)
    }

    /// The registers the instruction names (`defs_uses` before the B-to-I rule), appended
    /// to `d` (written) and `u` (read), both empty on entry.
    // TRLC-LINKS: REQ-TC-056, REQ-TC-170
    fn own_defs_uses(&self, d: &mut Regs, u: &mut Regs) {
        match self {
            MI::Comp(c, comp) => {
                comp.defs_uses_into(d, u);
                // A conditional compute may leave its destination unchanged.
                if c.is_some() {
                    u.extend(d.iter().copied());
                }
            }
            MI::Mov(..)
            | MI::Li(..)
            | MI::SlotAddr(..)
            | MI::LdIf(..)
            | MI::Ld(..)
            | MI::LdC(..)
            | MI::St(..)
            | MI::StC(..) => self.data_defs_uses(d, u),
            MI::Asm(a) => a.defs_uses_into(d, u),
            MI::Multi(v) => {
                for m in v {
                    let (a, b) = m.defs_uses();
                    d.extend(a);
                    u.extend(b);
                }
            }
            _ => self.other_defs_uses(d, u),
        }
    }

    /// `own_defs_uses` of register moves, immediate loads and memory accesses.
    // TRLC-LINKS: REQ-TC-052
    fn data_defs_uses(&self, d: &mut Regs, u: &mut Regs) {
        match self {
            MI::Mov(c, x, s) => {
                d.push(*x);
                u.push(*s);
                if c.is_some() {
                    u.push(*x);
                }
            }
            MI::Li(x, _) | MI::SlotAddr(x, ..) => d.push(*x),
            MI::Ld(x, _, a) | MI::LdC(x, _, a) | MI::LdIf(_, x, _, a) => {
                if matches!(self, MI::LdIf(..)) {
                    u.push(*x);
                }
                d.push(*x);
                addr_regs(a, d, u);
            }
            MI::St(s, _, a) | MI::StC(s, _, a) => {
                u.push(*s);
                addr_regs(a, d, u);
            }
            _ => {}
        }
    }

    /// `own_defs_uses` of MODIFY, calls, indirect jumps, the shared frame routines and the
    /// circular-buffer pseudos.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn other_defs_uses(&self, d: &mut Regs, u: &mut Regs) {
        match self {
            MI::Modify(x, s, _) => {
                d.push(*x);
                u.push(*s);
            }
            MI::ModifyM(x, s, m) => {
                d.push(*x);
                u.extend([*s, *m]);
            }
            MI::CallInd(r) => u.push(*r),
            MI::JumpInd(m, i, _) => u.extend([*m, *i]),
            MI::SaveRegs(_) | MI::SaveIRegs(_) | MI::RestoreIRegs(_) | MI::RestoreRet(_) => {
                self.frame_defs_uses(d, u)
            }
            MI::CircSet(..) | MI::CircClr(_) => self.circ_defs_uses(d, u),
            _ => self.pseudo_defs_uses(d, u),
        }
    }

    /// `own_defs_uses` of the register-list pseudos, the accumulator copy and SIMD starts.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn pseudo_defs_uses(&self, d: &mut Regs, u: &mut Regs) {
        match self {
            MI::Use(v) => u.extend(v.iter().copied()),
            MI::Def(v) => d.extend(v.iter().copied()),
            MI::MrCopy(x, s, t) => {
                d.extend([*x, *t]);
                u.push(*s);
            }
            MI::SimdOn(v, _) | MI::ToS(v) => {
                for (a, b) in v {
                    u.extend([*a, *b]);
                }
            }
            _ => self.lane_defs_uses(d, u),
        }
    }

    /// `own_defs_uses` of DO and of the transfers between the processing elements.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn lane_defs_uses(&self, d: &mut Regs, u: &mut Regs) {
        match self {
            MI::Do(Reg::LoopImm(_), _) => {}
            MI::Do(c, _) => u.push(*c),
            MI::FromS(x, y) => {
                d.push(*x);
                u.push(*y);
            }
            // Partial writes: each operand keeps its other half, so both are read too.
            MI::Swap(x, y) => {
                d.extend([*x, *y]);
                u.extend([*x, *y]);
            }
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// Registers of the circular-buffer pseudos (`defs_uses`): the index register, and once
    /// it is physical, the B and L registers its expansion writes.
    fn circ_defs_uses(&self, d: &mut Regs, u: &mut Regs) {
        match self {
            MI::CircSet(i, b, p, l) => {
                d.push(*i);
                u.extend([*b, *p, *l]);
                if let Reg::I(n) = i {
                    d.extend([Reg::Sys(Sys::B(*n)), Reg::Sys(Sys::L(*n))]);
                }
            }
            MI::CircClr(i) => {
                u.push(*i);
                if let Reg::I(n) = i {
                    d.push(Reg::Sys(Sys::L(*n)));
                }
            }
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// A write of Bn also loads In (PGR 6-23): In is written too (and, for a conditional
    /// write, read, as it may keep its value).
    fn base_loads_index(&self, d: &mut Regs, u: &mut Regs) {
        if !d.iter().any(|r| matches!(r, Reg::Sys(Sys::B(_)))) {
            return;
        }
        let cond = matches!(self, MI::Mov(Some(_), ..) | MI::Comp(Some(_), _));
        let loaded: Regs = d
            .iter()
            .filter_map(|r| match r {
                Reg::Sys(Sys::B(n)) => Some(Reg::I(*n)),
                _ => None,
            })
            .filter(|i| !d.contains(i))
            .collect();
        if cond {
            u.extend(loaded.iter().copied());
        }
        d.extend(loaded);
    }

    // TRLC-LINKS: REQ-TC-056, REQ-TC-170
    /// Rewrites every register operand.
    /// `bool` = is a definition. Two-address operands are mapped as uses first, then
    /// as defs; allocation assigns the same register to both.
    pub fn map_regs(&mut self, f: &mut dyn FnMut(Reg, bool) -> Reg) {
        match self {
            MI::Comp(_, comp) => comp.map_regs(f),
            MI::Mov(_, x, s) | MI::Modify(x, s, _) => {
                *s = f(*s, false);
                *x = f(*x, true);
            }
            MI::Ld(x, _, a) | MI::LdC(x, _, a) | MI::LdIf(_, x, _, a) => {
                map_addr_regs(a, f);
                *x = f(*x, true);
            }
            MI::St(s, _, a) | MI::StC(s, _, a) => {
                *s = f(*s, false);
                map_addr_regs(a, f);
            }
            MI::Multi(v) => {
                for m in v {
                    m.map_regs(f);
                }
            }
            _ => self.map_other_regs(f),
        }
    }

    /// `map_regs` of immediate loads, MODIFY by an M register, calls, loops and the pseudos
    /// expanded after allocation.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn map_other_regs(&mut self, f: &mut dyn FnMut(Reg, bool) -> Reg) {
        match self {
            MI::Li(x, _) | MI::SlotAddr(x, ..) => *x = f(*x, true),
            MI::ModifyM(x, s, m) => {
                *s = f(*s, false);
                *m = f(*m, false);
                *x = f(*x, true);
            }
            MI::Do(Reg::LoopImm(_), _) => {}
            MI::CallInd(r) | MI::Do(r, _) | MI::CircClr(r) => *r = f(*r, false),
            MI::CircSet(i, b, p, l) => {
                *b = f(*b, false);
                *p = f(*p, false);
                *l = f(*l, false);
                *i = f(*i, true);
            }
            MI::MrCopy(x, s, t) => {
                *s = f(*s, false);
                *x = f(*x, true);
                *t = f(*t, true);
            }
            _ => self.map_lane_regs(f),
        }
    }

    /// `map_regs` of SIMD starts, lane transfers and inline assembly.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn map_lane_regs(&mut self, f: &mut dyn FnMut(Reg, bool) -> Reg) {
        match self {
            MI::SimdOn(v, _) | MI::ToS(v) => {
                for (a, b) in v {
                    *a = f(*a, false);
                    *b = f(*b, false);
                }
            }
            MI::FromS(x, y) => {
                *y = f(*y, false);
                *x = f(*x, true);
            }
            // Two-address on both operands (like `MrMac`): mapped once, as definitions.
            MI::Swap(x, y) => {
                *x = f(*x, true);
                *y = f(*y, true);
            }
            MI::Asm(a) => a.map_regs(f),
            _ => self.map_list_regs(f),
        }
    }

    /// `map_regs` of the register-list pseudos.
    // TRLC-LINKS: REQ-TC-052
    fn map_list_regs(&mut self, f: &mut dyn FnMut(Reg, bool) -> Reg) {
        match self {
            MI::Use(v) => {
                for r in v {
                    *r = f(*r, false);
                }
            }
            MI::Def(v) => {
                for r in v {
                    *r = f(*r, true);
                }
            }
            _ => {}
        }
    }

    /// True if the instruction writes ASTAT (every computation does, PGR 3-1).
    pub fn sets_flags(&self) -> bool {
        matches!(self, MI::Comp(..)) || matches!(self, MI::Call(_) | MI::CallInd(_))
    }

    // TRLC-LINKS: REQ-TC-056
    /// True for any change of control flow (also the conditional call of a [`Comp::Fixup`]).
    pub fn is_branch(&self) -> bool {
        matches!(
            self,
            MI::Jump(..)
                | MI::Comp(_, Comp::Fixup(..))
                | MI::Call(_)
                | MI::CallInd(_)
                | MI::Ret
                | MI::Rti
                | MI::RestoreRet(_)
                | MI::Do(..)
                | MI::LoopEnd(_)
                | MI::JumpInd(..)
        )
    }
}

fn addr_regs(a: &Addr, d: &mut Regs, u: &mut Regs) {
    match a {
        Addr::Abs(..) | Addr::Slot(..) => {}
        Addr::Off(i, _) => u.push(*i),
        Addr::Post(i, m) => {
            u.extend([*i, *m]);
            d.push(*i);
        }
        Addr::PostImm(i, _) => {
            u.push(*i);
            d.push(*i);
        }
        Addr::PreM(i, m) => u.extend([*i, *m]),
    }
}

/// Rewrites the registers of an address (all of them uses).
// TRLC-LINKS: REQ-TC-052
fn map_addr_regs(a: &mut Addr, f: &mut dyn FnMut(Reg, bool) -> Reg) {
    match a {
        Addr::Abs(..) | Addr::Slot(..) => {}
        Addr::Off(i, _) => *i = f(*i, false),
        Addr::Post(i, m) => {
            *i = f(*i, false);
            *m = f(*m, false);
        }
        Addr::PostImm(i, _) => *i = f(*i, false),
        Addr::PreM(i, m) => {
            *i = f(*i, false);
            *m = f(*m, false);
        }
    }
}

impl Comp {
    /// The registers of a computation, appended to `d` (written) and `u` (read).
    // TRLC-LINKS: REQ-TC-056, REQ-TC-170
    fn defs_uses_into(&self, d: &mut Regs, u: &mut Regs) {
        match self {
            Comp::Op2(_, x, a, b) => {
                d.push(*x);
                u.extend([*a, *b]);
            }
            Comp::Op1(_, x, a) => {
                d.push(*x);
                u.push(*a);
            }
            Comp::Comp(a, b) | Comp::CompU(a, b) | Comp::FComp(a, b) => u.extend([*a, *b]),
            Comp::Btst(a, _) => u.push(*a),
            Comp::Fixup(_, x, a) => {
                d.push(*x);
                u.extend(a.iter().copied());
            }
            Comp::Dp(k, regs) => crate::dp::defs_uses(*k, regs, (d, u)),
            _ => self.mr_defs_uses(d, u),
        }
    }

    /// `defs_uses_into` of the accumulator operations.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn mr_defs_uses(&self, d: &mut Regs, u: &mut Regs) {
        match self {
            Comp::MrMul(acc, a, b, ..) => {
                d.push(*acc);
                u.extend([*a, *b]);
            }
            Comp::MrMac(acc, a, b, ..) => {
                d.push(*acc);
                u.extend([*acc, *a, *b]);
            }
            Comp::MrSat(acc, _) | Comp::MrRnd(acc, _) => {
                d.push(*acc);
                u.push(*acc);
            }
            Comp::MrSatTo(x, acc, _) | Comp::MrRead(x, acc, _) => {
                d.push(*x);
                u.push(*acc);
            }
            Comp::MrClear(acc) => d.push(*acc),
            Comp::MrWrite(acc, _, s) => {
                d.push(*acc);
                u.extend([*acc, *s]);
            }
            _ => {}
        }
    }

    /// Rewrites every register operand (`bool` = is a definition; two-address operands are
    /// mapped as uses first, then as defs).
    // TRLC-LINKS: REQ-TC-056, REQ-TC-170
    fn map_regs(&mut self, f: &mut dyn FnMut(Reg, bool) -> Reg) {
        match self {
            Comp::Op2(_, x, a, b) => {
                *a = f(*a, false);
                *b = f(*b, false);
                *x = f(*x, true);
            }
            Comp::Op1(_, x, a) => {
                *a = f(*a, false);
                *x = f(*x, true);
            }
            Comp::Comp(a, b) | Comp::CompU(a, b) | Comp::FComp(a, b) => {
                *a = f(*a, false);
                *b = f(*b, false);
            }
            Comp::Fixup(_, x, a) => {
                for r in a.iter_mut() {
                    *r = f(*r, false);
                }
                *x = f(*x, true);
            }
            Comp::Dp(k, regs) => crate::dp::map_regs(*k, regs, f),
            _ => self.map_mr_regs(f),
        }
    }

    /// `map_regs` of the bit test and the accumulator operations.
    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    fn map_mr_regs(&mut self, f: &mut dyn FnMut(Reg, bool) -> Reg) {
        match self {
            Comp::Btst(a, _) => *a = f(*a, false),
            Comp::MrMul(acc, a, b, ..) | Comp::MrMac(acc, a, b, ..) => {
                *a = f(*a, false);
                *b = f(*b, false);
                *acc = f(*acc, true);
            }
            Comp::MrSat(acc, _) | Comp::MrRnd(acc, _) | Comp::MrClear(acc) => *acc = f(*acc, true),
            Comp::MrSatTo(x, acc, _) | Comp::MrRead(x, acc, _) => {
                *acc = f(*acc, false);
                *x = f(*x, true);
            }
            Comp::MrWrite(acc, _, s) => {
                *s = f(*s, false);
                *acc = f(*acc, true);
            }
            _ => {}
        }
    }
}

/// One operand of an [`MI::Asm`] statement.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum AsmOperand {
    /// Read by the template.
    In(Reg),
    /// Written by the template.
    Out(Reg),
    /// Read and written (`+r`).
    InOut(Reg),
    /// A constant (`n`), substituted as a decimal number.
    Imm(i64),
}

/// An inline assembly statement with operands.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AsmBlock {
    pub template: String,
    pub ops: Vec<AsmOperand>,
    pub clobbers: Vec<Reg>,
}

impl AsmBlock {
    /// The template with operands substituted: `%N` is operand N's register (`R5`, `I3`) or
    /// number, `%FN` the float name of a data register (`F5`), `%%` a percent sign;
    /// statements separated by `;` or newlines.
    // TRLC-LINKS: REQ-TC-052
    pub fn text(&self) -> String {
        let mut out = String::new();
        let cs: Vec<char> = self.template.chars().collect();
        let mut k = 0;
        while k < cs.len() {
            let (piece, next) = self.piece(&cs, k);
            out.push_str(&piece);
            k = next;
        }
        out.split(['\n', ';'])
            .map(|l| l.trim())
            .filter(|l| !l.is_empty())
            .collect::<Vec<_>>()
            .join(";\n    ")
    }

    /// The text of the template from character `k` on: one character, `%%` or an operand
    /// reference; and the index after it.
    // TRLC-LINKS: REQ-TC-052
    fn piece(&self, cs: &[char], k: usize) -> (String, usize) {
        if cs[k] != '%' {
            return (cs[k].to_string(), k + 1);
        }
        if cs.get(k + 1) == Some(&'%') {
            return ("%".into(), k + 2);
        }
        self.operand_ref(cs, k)
    }

    /// The text of the operand reference `%N` / `%FN` at `k` (kept verbatim when it names
    /// no operand) and the index after it.
    // TRLC-LINKS: REQ-TC-052
    fn operand_ref(&self, cs: &[char], k: usize) -> (String, usize) {
        let float = cs.get(k + 1) == Some(&'F');
        let start = k + 1 + float as usize;
        let j = start
            + cs[start..]
                .iter()
                .take_while(|c| c.is_ascii_digit())
                .count();
        let n: String = cs[start..j].iter().collect();
        let text = match n.parse::<usize>().ok().and_then(|n| self.ops.get(n)) {
            Some(AsmOperand::Imm(v)) => v.to_string(),
            Some(AsmOperand::In(r) | AsmOperand::Out(r) | AsmOperand::InOut(r)) => {
                if float {
                    rf(*r, true)
                } else {
                    reg_name(*r)
                }
            }
            None => cs[k..j].iter().collect::<String>(),
        };
        (text, j)
    }

    /// The registers of the statement, appended to `d` (written: outputs and clobbers) and
    /// `u` (read).
    // TRLC-LINKS: REQ-TC-052
    fn defs_uses_into(&self, d: &mut Regs, u: &mut Regs) {
        for o in &self.ops {
            match o {
                AsmOperand::In(r) => u.push(*r),
                AsmOperand::Out(r) => d.push(*r),
                AsmOperand::InOut(r) => {
                    u.push(*r);
                    d.push(*r);
                }
                AsmOperand::Imm(_) => {}
            }
        }
        d.extend(self.clobbers.iter().copied());
    }

    /// Rewrites the register operands (`bool` = is a definition).
    // TRLC-LINKS: REQ-TC-052
    fn map_regs(&mut self, f: &mut dyn FnMut(Reg, bool) -> Reg) {
        for o in &mut self.ops {
            match o {
                AsmOperand::In(r) => *r = f(*r, false),
                AsmOperand::Out(r) => *r = f(*r, true),
                // Two-address like MrMac: mapped once, as a definition.
                AsmOperand::InOut(r) => *r = f(*r, true),
                AsmOperand::Imm(_) => {}
            }
        }
    }
}

/// A machine function: a flat instruction list with labels.
#[derive(Clone, Debug, Default)]
pub struct MFunc {
    pub name: String,
    pub export: bool,
    pub interrupt: bool,
    /// `interrupt("fast")`: runs on the alternate registers (docs/abi.md, [`crate::frame`]).
    pub fast_interrupt: bool,
    /// Every block of the function's IR that can run can go on to a return
    /// ([`crate::endcheck`]).
    pub returns: bool,
    /// Optimised for size (`-Os`, `cold`): the frame may use the shared save/restore
    /// routines (frame.rs).
    pub opt_size: bool,
    /// Use shared register saves even when scheduling the body for speed.
    pub compact_calls: bool,
    /// Acyclic cold-out-of-line layout from [`sir::FuncAttrs::cold_out_of_line`]: branch
    /// layout preserves the false-edge fall-through trace without loop-exit rotation.
    pub cold_out_of_line: bool,
    /// A kernel fire's routine: the callee-saved data registers (one bit per number) that
    /// are scratch ([`sir::FuncAttrs::fire_scratch`], REQ-TC-1150); the frame saves none of
    /// them.
    pub fire_scratch: u16,
    /// The callee-saved registers the frame saves and restores on every way out, set by
    /// [`crate::frame::finish`] (empty before): the lean kernel call reads them
    /// (crate::clockk_call, REQ-TC-1173).
    pub frame_saves: Vec<Reg>,
    pub insts: Vec<MI>,
    /// Class of each virtual register.
    pub vclass: Vec<Class>,
    /// Stack slots: size in words of each slot (index = slot id).
    pub slots: Vec<u32>,
    pub next_label: u32,
    /// Words of outgoing stack arguments needed by calls in this function.
    pub out_args: u32,
    /// Words of incoming stack arguments.
    pub in_stack_args: u32,
    /// Number of fixed stack argument words before variadic ones.
    pub va_offset: Option<u32>,
    /// Register preferences of virtual registers for the allocator: a mask of R0-R15 (bit
    /// n = Rn), or for the Mr class bit 0 = MRF (multifunction operand groups).
    pub prefs: std::collections::BTreeMap<u32, u16>,
    /// DO loops (by end label) that must keep their operation order (volatile accesses).
    pub no_pipeline: std::collections::BTreeSet<u32>,
    /// DO loops with the unbounded CCES `vector_for` independence assertion.
    pub vector_for: std::collections::BTreeSet<u32>,
    /// Loops interleaving or deinterleaving disjoint restricted streams.
    pub streams: std::collections::BTreeSet<u32>,
    /// The function accesses volatile memory (`load.vol`, `store.vol`), which the instructions
    /// do not say: no access is dropped or moved past another by the passes for 40-bit moves
    /// (crate::pxfwd, crate::sched::px_runs).
    pub has_volatile: bool,
    /// The order of the volatile accesses in the IR (crate::volorder).
    pub order: crate::volorder::Order,
    /// The function accesses volatile memory or runs an intrinsic (`idle`, a system register):
    /// it may wait there for an interrupt handler (crate::spillhome).
    pub waits: bool,
    /// Virtual registers holding 40-bit floats (`f40`): spilled through PX (all 40 bits).
    pub wide: std::collections::BTreeSet<u32>,
    /// Registers defined by reassociable float additions and subtractions (`add.fast`,
    /// `sub.fast` under `-ffast-math`): a loop reduction through them may be split into
    /// partial sums ([`crate::simd`]).
    pub reassoc: std::collections::BTreeSet<Reg>,
    /// Registers a directly called function may write (transitively), by callee symbol of
    /// `MI::Call`, where the whole program is known (crate::wp). A callee without an entry
    /// (unknown, assembly, reachable from an interrupt; and every `CallInd`) clobbers the
    /// whole caller-saved set of docs/abi.md. Empty by default: the ABI set everywhere.
    pub call_clobbers: std::collections::BTreeMap<String, std::collections::BTreeSet<Reg>>,
    /// The objects of the module in a default data section (none named by the source), and
    /// whether that is `.pmdata` (else `.data`, `.bss` or `.rodata`): the stack, `.pmdata`
    /// and the DM data sections lie in three different internal blocks
    /// (ADR-TC-PMDATA-BLOCK), which crate::slotfill uses to pair their accesses.
    pub data_syms: std::collections::BTreeMap<String, bool>,
    /// Default DM objects broadcast alongside a different DM stream. The linker may
    /// separate them; this is not a bank guarantee for the scheduler.
    pub prefer_pm: std::collections::BTreeSet<String>,
    /// Set by the register allocator when its checker rejected an allocation that puts stack
    /// accesses into a SIMD region: such a trial is always discarded (`simd::regions_clean`),
    /// and using it anyway is an error.
    pub ra_check_failed: Option<String>,
    /// Virtual index registers holding a circular buffer (`MI::CircSet`, crate::circ): their
    /// B and L registers belong to the physical register, so the allocator never spills,
    /// splits, coalesces or moves them (it fails with [`crate::regalloc::CIRC_SPILLED`]
    /// instead), and address arithmetic never treats them as linear.
    pub circ: std::collections::BTreeSet<u32>,
    /// Frequency of the code after each label of a sir block, in thousandths of an iteration
    /// of its loop (`sir::freq`, from the producer's `cbr.pN`; 1000 without hints): the
    /// allocator's spill weights and the execution estimates count cold code that much less.
    pub label_freq: std::collections::BTreeMap<u32, u16>,
    /// What the producer's hints say about a loop, at the label of its header block
    /// (`sir::freq::loop_hints`, with `SIR_LOOP_TRIPS`): its expected trips when its back
    /// edges are rare, and the thousandths of its context's runs that enter it. The cycle
    /// estimate counts these (crate::regalloc::estimate_frequencies).
    pub loop_hints: std::collections::BTreeMap<u32, sir::freq::LoopHint>,
    /// The function runs from external memory (a `.exttext*` section): MODE1 changes have two
    /// instructions of effect latency there (PGR table A-11, sharc-as hazards).
    pub external_code: bool,
    /// Versioning guards (sir `guard`): (fallback label, guard kind code) of each fallback
    /// block that only its guard's test blocks enter, so every jump to the label is a failed
    /// test. [`crate::emit`] turns them into the `.wcet.guards` section (crate::wcet).
    pub guards: Vec<(u32, u32)>,
    /// Fallback labels of software-pipelined loops whose only test is the trip count
    /// (`if n < S goto fallback`, crate::sched): the fallback runs only for fewer passes than
    /// the pipeline has stages, so the execution estimate counts it as cold code
    /// (crate::regalloc::cold_blocks).
    pub short_fallbacks: Vec<u32>,
    /// Pointer parameters with `noalias N` (sir): the register the entry copies each into and
    /// N. During the call the N words from it are accessed only through pointers based on it
    /// ([`crate::addrspan`]).
    pub noalias: std::collections::BTreeMap<Reg, u32>,
    /// Pointer parameters that point into a global at every call (sir `objects`): the
    /// register the entry copies each into and the global (crate::ptr_roots).
    pub objects: std::collections::BTreeMap<Reg, String>,
    /// Where the globals lie, on a target whose SIMD accesses do not reach external memory
    /// ([`crate::extmem`]).
    pub places: Option<crate::extmem::Places>,
    /// The index registers a SIMD access may not use ([`crate::extmem::far_pointers`]), found
    /// before the lanes are paired.
    pub far: std::collections::BTreeSet<Reg>,
    /// The globals the function's long-word moves of PX may address (crate::isel::internal):
    /// the linker checks that each is in internal memory (`.sharc.lw`, crate::emit).
    pub lw_objects: std::collections::BTreeSet<String>,
    /// Index windows (crate::window): `(Iw, B, c)` with `Iw = B + c` wherever `Iw` is used
    /// (the loop it serves, which does not write `B`).
    pub windows: Vec<(Reg, Reg, i32)>,
    /// Words a loop keeps to itself (sir `private`, loop versioning): the loop the block
    /// with label `label` heads, or the DO loop that block sets up, has no access other than
    /// `DM(off, root)` that writes the word (with `loads`: or reads it). [`crate::spillhome`].
    pub private: Vec<PrivateWord>,
    /// The memory words the allocation's spill code uses as spill locations besides the
    /// stack slots ([`crate::spillhome`]), for the allocation checker.
    pub spill_homes: Vec<crate::spillhome::Home>,
    /// Words only `DM(off, base)` accesses (a register defined once) touch, in the whole
    /// function or in a DO loop ([`crate::spillhome::Exclusive`]): spill code there may
    /// move past other accesses as stack slot code does.
    pub exclusive: Vec<crate::spillhome::Exclusive>,
    /// Frame streams (crate::fstream), one per DO loop that reads its frame words in order.
    pub fstreams: Vec<FrameStream>,
    /// The loops of 40-bit values whose iterations were paired (crate::simd, `mixed`), by
    /// end label: twice the kernel length planned for the unpaired loop, and the form (its
    /// bit in [`MFunc::no_pair40`]).
    pub pair40: std::collections::BTreeMap<u32, (i32, u8)>,
    /// The forms of pairing refused for a loop (end label) of 40-bit values, as bits: the
    /// loop's kernel in that form came out no shorter than the plain one's.
    pub no_pair40: std::collections::BTreeMap<u32, u8>,
    /// No loop of 40-bit values is paired: the function as it is without, to compare with.
    pub pair40_off: bool,
}

/// One entry of [`MFunc::private`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrivateWord {
    pub label: u32,
    pub root: Reg,
    pub off: i32,
    pub loads: bool,
}

/// A frame stream (crate::fstream): the words of stack slot `slot`, in the order the spine of
/// the DO loop ending at label `label` first loads them, read there through `index`
/// (post-modify +1; the last read steps back by `1 - words`); every other access of the
/// loop to them is relative to `index`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameStream {
    pub slot: u32,
    pub words: u32,
    pub label: u32,
    pub index: Reg,
    /// The modify register holding `1 - words` for the last read's step back, when that
    /// does not fit a six-bit immediate (more than 33 words); set before the DO.
    pub back: Option<Reg>,
    /// Word 0 of the slot as (base register, offset), set by crate::frame::finish.
    pub at: Option<(Reg, i32)>,
    /// Set by crate::fstream::apply when the loop's accesses were rewritten: then `index` is
    /// `base + offset + (stream position)` wherever the loop uses it.
    pub applied: bool,
}

impl MFunc {
    pub fn vreg(&mut self, c: Class) -> Reg {
        self.vclass.push(c);
        Reg::V(self.vclass.len() as u32 - 1)
    }
    // TRLC-LINKS: REQ-TC-1608
    /// A fresh virtual register for a value of the virtual register `r`: its class and its
    /// width. A copy or a renaming made with [`MFunc::vreg`] alone would be a 32-bit register,
    /// and a 40-bit value in it loses its low bits where it is spilled.
    pub fn vreg_like(&mut self, r: Reg) -> Reg {
        let c = self.class_of(r).expect("a register with a class");
        let new = self.vreg(c);
        self.copy_width(new, r);
        new
    }
    // TRLC-LINKS: REQ-TC-1608
    /// The data register `to` receives the value of `from`: 40 bits wide if that is.
    pub fn copy_width(&mut self, to: Reg, from: Reg) {
        if let (true, Some(Class::R), Reg::V(n)) = (self.is_wide(from), self.class_of(to), to) {
            self.wide.insert(n);
        }
    }
    // TRLC-LINKS: REQ-TC-438
    /// The frequency factor (0..=1) of every instruction: that of the last sir block label
    /// before it ([`MFunc::label_freq`]; labels the backend made keep the current one).
    pub fn freq_factors(&self) -> Vec<f64> {
        let mut cur = 1.0;
        self.insts
            .iter()
            .map(|mi| {
                if let MI::Label(l) = mi {
                    if let Some(fr) = self.label_freq.get(l) {
                        cur = f64::from(*fr) / 1000.0;
                    }
                }
                cur
            })
            .collect()
    }
    pub fn new_label(&mut self) -> u32 {
        self.next_label += 1;
        self.next_label
    }
    pub fn slot(&mut self, words: u32) -> u32 {
        self.slots.push(words);
        self.slots.len() as u32 - 1
    }
    // TRLC-LINKS: REQ-TC-053
    /// Whether `r` is a circular-buffer index register ([`MFunc::circ`]).
    pub fn is_circ(&self, r: Reg) -> bool {
        matches!(r, Reg::V(n) if self.circ.contains(&n))
    }
    // TRLC-LINKS: REQ-TC-053
    /// Whether any of `insts` names a circular-buffer index register.
    pub fn names_circ(&self, insts: &[MI]) -> bool {
        insts.iter().any(|m| {
            let (d, u) = m.defs_uses();
            d.iter().chain(&u).any(|r| self.is_circ(*r))
        })
    }
    // TRLC-LINKS: REQ-TC-1527
    /// A virtual register that holds 40 bits (`MFunc::wide`).
    pub fn is_wide(&self, r: Reg) -> bool {
        matches!(r, Reg::V(n) if self.wide.contains(&n))
    }
    pub fn class_of(&self, r: Reg) -> Option<Class> {
        match r {
            Reg::V(n) => Some(self.vclass[n as usize]),
            Reg::R(_) => Some(Class::R),
            Reg::I(n) if n < 8 => Some(Class::I1),
            Reg::I(_) => Some(Class::I2),
            Reg::Mr(_) => Some(Class::Mr),
            _ => None,
        }
    }
    /// Text listing (for debugging and `-S` before register allocation).
    pub fn listing(&self) -> String {
        let mut s = String::new();
        for i in &self.insts {
            let t = i.asm(&self.name);
            if !t.is_empty() {
                let _ = writeln!(s, "    {}", t);
            }
        }
        s
    }
}

// TRLC-LINKS: REQ-TC-053
/// After allocation: the circular-buffer pseudos become register writes. `CircSet(In, b,
/// p, l)`: `Bn = b` (which loads In too, PGR 6-23), `In = p` unless it is the same register
/// as `b`, `Ln = l` (PGR 6-21, steps 2 and 3); `CircClr(In)`: `Ln = 0`.
pub fn expand_circ(mf: &mut MFunc) {
    let old = std::mem::take(&mut mf.insts);
    mf.insts = old.into_iter().flat_map(circ_expansion).collect();
}

// TRLC-LINKS: REQ-TC-053
/// The instructions an allocated circular-buffer pseudo stands for (any other instruction:
/// itself).
fn circ_expansion(mi: MI) -> Vec<MI> {
    match mi {
        MI::CircSet(Reg::I(n), b, p, l) => {
            let mut v = vec![MI::Mov(None, Reg::Sys(Sys::B(n)), b)];
            if p != b {
                v.push(MI::Mov(None, Reg::I(n), p));
            }
            v.push(MI::Mov(None, Reg::Sys(Sys::L(n)), l));
            v
        }
        MI::CircClr(Reg::I(n)) => vec![MI::Li(Reg::Sys(Sys::L(n)), Imm::Num(0))],
        m => vec![m],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-052
    /// The condition tables follow the declaration order of `Cc`, and each condition's
    /// inverse is its neighbour.
    #[test]
    fn condition_tables_follow_the_declaration_order() {
        let pairs = [
            (Cc::Eq, Cc::Ne, ["EQ", "NE"]),
            (Cc::Lt, Cc::Ge, ["LT", "GE"]),
            (Cc::Le, Cc::Gt, ["LE", "GT"]),
            (Cc::Ac, Cc::NotAc, ["AC", "NOT AC"]),
            (Cc::Av, Cc::NotAv, ["AV", "NOT AV"]),
            (Cc::Sz, Cc::NotSz, ["SZ", "NOT SZ"]),
        ];
        for (c, inv, names) in pairs {
            assert_eq!((c.invert(), inv.invert()), (inv, c));
            assert_eq!([c.name(), inv.name()], names);
        }
    }
}
