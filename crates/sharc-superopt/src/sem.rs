// ENGMODEL-OWNER-UNIT: FU-TC-SUPEROPT
//! Semantics of the straight-line instruction subset the superoptimiser works on, in two
//! forms: a concrete executor ([`exec`]) and an SMT-LIB2 encoding ([`Smt`]), both following
//! sharc-cc's `mirsim` (40-bit data registers whose fixed-point value is bits 39..8, the
//! ALU flags AZ AN AC AV and the shifter's SZ, MODE1 ALUSAT as an input).
//!
//! The `semantics` test runs every supported instruction in mirsim and in [`exec`], and
//! evaluates the encoding on the same states, so all three agree.
//!
//! Scope of a proof: data registers and the flags above. Sticky status bits (STKYx), the
//! multiplier flags and the shifter's SV/SS are not compared; the compiler never tests
//! them (docs/abi.md), and every rule requires the flags it may change to be dead.

use sharc_cc::mir::{Cc, Comp, Imm, Op1, Op2, Reg, MI};
use sir::arith::{self, MulFmt};

/// A machine state for the subset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State {
    pub r: [u64; 16],
    pub az: bool,
    pub an: bool,
    pub ac: bool,
    pub av: bool,
    pub sz: bool,
    /// MODE1 ALUSAT (an input; the subset never writes MODE1).
    pub alusat: bool,
}

const M40: u64 = 0xFF_FFFF_FFFF;

// TRLC-LINKS: REQ-TC-106
fn fixr(v: u64) -> u32 {
    (v >> 8) as u32
}
// TRLC-LINKS: REQ-TC-106
fn rfix(v: u32) -> u64 {
    (v as u64) << 8
}

// TRLC-LINKS: REQ-TC-106
fn rn(r: &Reg) -> usize {
    match r {
        Reg::R(n) => *n as usize,
        _ => panic!("not a data register: {:?}", r),
    }
}

// TRLC-LINKS: REQ-TC-106
fn data_regs(rs: &[&Reg]) -> bool {
    rs.iter().all(|x| matches!(x, Reg::R(_)))
}

// TRLC-LINKS: REQ-TC-106
fn op2_supported(op: &Op2) -> bool {
    matches!(
        op,
        Op2::Add
            | Op2::Sub
            | Op2::And
            | Op2::Or
            | Op2::Xor
            | Op2::Min
            | Op2::Max
            | Op2::Clip
            | Op2::Lshift
            | Op2::Ashift
            | Op2::Rot
            | Op2::Mul(..)
    )
}

// TRLC-LINKS: REQ-TC-106
fn op1_supported(op: &Op1) -> bool {
    matches!(
        op,
        Op1::Pass
            | Op1::Neg
            | Op1::Abs
            | Op1::Not
            | Op1::Inc
            | Op1::Dec
            | Op1::Leftz
            | Op1::LshiftI(_)
            | Op1::AshiftI(_)
            | Op1::RotI(_)
            | Op1::Fext(..)
            | Op1::Fdep(..)
            | Op1::BsetI(_)
            | Op1::BclrI(_)
    )
}

// TRLC-LINKS: REQ-TC-106
/// Whether the subset covers `mi`.
pub fn supported(mi: &MI) -> bool {
    match mi {
        MI::Comp(_, comp) => comp_supported(comp),
        MI::Mov(_, d, s) => data_regs(&[d, s]),
        MI::Li(d, Imm::Num(_)) => data_regs(&[d]),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-106
fn comp_supported(comp: &Comp) -> bool {
    match comp {
        Comp::Op2(op, d, a, b) => data_regs(&[d, a, b]) && op2_supported(op),
        Comp::Op1(op, d, a) => data_regs(&[d, a]) && op1_supported(op),
        Comp::Comp(a, b) | Comp::CompU(a, b) => data_regs(&[a, b]),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-106
/// Signed less than (PGR Table 4-37 footnote 2, p. 4-93): a fixed-point overflow without
/// ALUSAT (AV set: only fixed-point operations set it here) inverts AN; otherwise AN and
/// not AZ.
fn lt(s: &State) -> bool {
    if s.av && !s.alusat {
        !s.an
    } else {
        s.an && !s.az
    }
}

// TRLC-LINKS: REQ-TC-106
/// Signed less or equal (footnote 4): LT's sign term or AZ.
fn le(s: &State) -> bool {
    let neg = if s.av && !s.alusat { !s.an } else { s.an };
    neg || s.az
}

// TRLC-LINKS: REQ-TC-106
pub fn cond(s: &State, c: Cc) -> bool {
    match c {
        Cc::Eq | Cc::Ne | Cc::Lt | Cc::Ge | Cc::Le | Cc::Gt => cond_sign(s, c),
        _ => cond_flag(s, c),
    }
}

// TRLC-LINKS: REQ-TC-106
fn cond_sign(s: &State, c: Cc) -> bool {
    match c {
        Cc::Eq => s.az,
        Cc::Ne => !s.az,
        Cc::Lt => lt(s),
        Cc::Ge => !lt(s),
        Cc::Le => le(s),
        _ => !le(s),
    }
}

// TRLC-LINKS: REQ-TC-106
fn cond_flag(s: &State, c: Cc) -> bool {
    match c {
        Cc::Ac => s.ac,
        Cc::NotAc => !s.ac,
        Cc::Av => s.av,
        Cc::NotAv => !s.av,
        Cc::Sz => s.sz,
        _ => !s.sz,
    }
}

// TRLC-LINKS: REQ-TC-106
fn set_fix(s: &mut State, v: u32) {
    s.az = v == 0;
    s.an = v >> 31 == 1;
    s.ac = false;
    s.av = false;
}

// TRLC-LINKS: REQ-TC-106
/// Executes one supported instruction (as `mirsim::Sim::exec_simple` and `comp`).
pub fn exec(s: &mut State, mi: &MI) {
    match mi {
        MI::Comp(c, comp) => {
            if c.is_none_or(|c| cond(s, c)) {
                comp_exec(s, comp);
            }
        }
        MI::Mov(c, d, a) => {
            if c.is_none_or(|c| cond(s, c)) {
                s.r[rn(d)] = s.r[rn(a)];
            }
        }
        MI::Li(d, Imm::Num(n)) => s.r[rn(d)] = rfix(*n),
        _ => panic!("unsupported {:?}", mi),
    }
}

// TRLC-LINKS: REQ-TC-106
fn comp_exec(s: &mut State, c: &Comp) {
    match c {
        Comp::Op2(op, d, a, b) => {
            let (x, y) = (fixr(s.r[rn(a)]), fixr(s.r[rn(b)]));
            op2_exec(s, op, (rn(d), x, y));
        }
        Comp::Op1(op, d, a) => {
            let x = fixr(s.r[rn(a)]);
            op1_exec(s, op, (rn(d), x));
        }
        Comp::Comp(a, b) => {
            let (x, y) = (fixr(s.r[rn(a)]) as i32, fixr(s.r[rn(b)]) as i32);
            set_compare(s, x == y, x < y);
        }
        Comp::CompU(a, b) => {
            let (x, y) = (fixr(s.r[rn(a)]), fixr(s.r[rn(b)]));
            set_compare(s, x == y, x < y);
        }
        _ => panic!("unsupported {:?}", c),
    }
    for r in &mut s.r {
        *r &= M40;
    }
}

// TRLC-LINKS: REQ-TC-106
/// The flags of a compare: AZ and AN from the comparison, AC and AV cleared, SZ kept (a
/// compare sets ALU flags only, PGR 11-8; the simulator's `alu::compare`).
fn set_compare(s: &mut State, eq: bool, less: bool) {
    s.az = eq;
    s.an = less;
    s.ac = false;
    s.av = false;
}

// TRLC-LINKS: REQ-TC-106
/// A two-operand operation into register `d` on the fixed-point values `x`, `y`.
fn op2_exec(s: &mut State, op: &Op2, dxy: (usize, u32, u32)) {
    let (d, x, y) = dxy;
    match op {
        Op2::Add | Op2::Sub => add_sub(s, *op == Op2::Add, dxy),
        Op2::And | Op2::Or | Op2::Xor | Op2::Min | Op2::Max | Op2::Clip => {
            let r = logic(op, x, y);
            s.r[d] = rfix(r);
            set_fix(s, r);
        }
        Op2::Lshift | Op2::Ashift | Op2::Rot => {
            let r = shift(op, x, y as i32);
            s.r[d] = rfix(r);
            s.sz = r == 0;
        }
        Op2::Mul(f, rnd) => s.r[d] = rfix(arith::mul32((x, y), *f, *rnd)),
        _ => panic!("unsupported {:?}", op),
    }
}

// TRLC-LINKS: REQ-TC-106
fn add_sub(s: &mut State, add: bool, dxy: (usize, u32, u32)) {
    let (d, x, y) = dxy;
    let wide = if add {
        x as u64 + y as u64
    } else {
        x as u64 + (!y) as u64 + 1
    };
    let r = wide as u32;
    let (sx, sy) = (x as i32 as i64, y as i32 as i64);
    let exact = if add { sx + sy } else { sx - sy };
    let ov = exact != r as i32 as i64;
    let out = match (s.alusat && ov, exact < 0) {
        (false, _) => r,
        (true, true) => 0x8000_0000,
        (true, false) => 0x7FFF_FFFF,
    };
    s.r[d] = rfix(out);
    s.az = out == 0;
    s.an = out >> 31 == 1;
    s.ac = wide >> 32 != 0;
    s.av = ov;
}

// TRLC-LINKS: REQ-TC-106
fn logic(op: &Op2, x: u32, y: u32) -> u32 {
    match op {
        Op2::And => x & y,
        Op2::Or => x | y,
        Op2::Xor => x ^ y,
        Op2::Min => arith::min(x, y),
        Op2::Max => arith::max(x, y),
        _ => arith::clip(x, y),
    }
}

// TRLC-LINKS: REQ-TC-106
fn shift(op: &Op2, x: u32, n: i32) -> u32 {
    match op {
        Op2::Lshift => arith::lshift(x, n),
        Op2::Ashift => arith::ashift(x, n),
        _ => arith::rot(x, n),
    }
}

// TRLC-LINKS: REQ-TC-106
/// A one-operand operation into register `d` on the fixed-point value `x`.
fn op1_exec(s: &mut State, op: &Op1, dx: (usize, u32)) {
    let (d, x) = dx;
    match op {
        Op1::Pass | Op1::Neg | Op1::Abs | Op1::Not | Op1::Inc | Op1::Dec => {
            let (r, ov, ac) = alu1(op, x, s.alusat);
            s.r[d] = rfix(r);
            set_fix(s, r);
            s.av = ov;
            s.ac = ac;
        }
        _ => {
            let r = shifter1(op, x);
            s.r[d] = rfix(r);
            s.sz = r == 0;
        }
    }
}

// TRLC-LINKS: REQ-TC-106
/// An ALU one-operand result with its overflow and carry flags.
fn alu1(op: &Op1, x: u32, sat: bool) -> (u32, bool, bool) {
    match op {
        Op1::Pass => (x, false, false),
        Op1::Neg => (arith::neg(x, sat), x == 0x8000_0000, x == 0),
        Op1::Abs => (arith::abs(x, sat), x == 0x8000_0000, false),
        Op1::Not => (!x, false, false),
        Op1::Inc => (arith::add(x, 1, sat), x == 0x7FFF_FFFF, x == u32::MAX),
        _ => (arith::sub(x, 1, sat), x == 0x8000_0000, x != 0),
    }
}

// TRLC-LINKS: REQ-TC-106
/// A shifter one-operand result (its SZ is `result == 0`, PGR Table A-1).
fn shifter1(op: &Op1, x: u32) -> u32 {
    match op {
        Op1::Leftz => arith::leftz(x),
        Op1::LshiftI(n) => arith::lshift(x, *n as i32),
        Op1::AshiftI(n) => arith::ashift(x, *n as i32),
        Op1::RotI(n) => arith::rot(x, *n as i32),
        _ => bitfield1(op, x),
    }
}

// TRLC-LINKS: REQ-TC-106
fn bitfield1(op: &Op1, x: u32) -> u32 {
    match op {
        Op1::Fext(p, l, se) => arith::fext(x, (*p as u32, *l as u32), *se),
        Op1::Fdep(p, l) => arith::fdep(x, (*p as u32, *l as u32), false),
        Op1::BsetI(n) => x | bit(*n),
        Op1::BclrI(n) => x & !bit(*n),
        _ => panic!("unsupported {:?}", op),
    }
}

// TRLC-LINKS: REQ-TC-106
/// The mask of bit `n` (none above bit 31, PGR 11-61).
fn bit(n: u8) -> u32 {
    1u32.checked_shl(u32::from(n)).unwrap_or(0)
}

/// Unused-format guard: the multiplier formats the subset supports.
pub fn mul_ok(f: MulFmt) -> bool {
    [MulFmt::SSI, MulFmt::SSF, MulFmt::UUI, MulFmt::UUF].contains(&f)
}
