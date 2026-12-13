// ENGMODEL-OWNER-UNIT: FU-TC-SUPEROPT
//! Symbolic execution of instruction windows into `sir_smt` terms, and the equivalence
//! claim of a rewrite, proven by `sir_smt::solver` with two independent solvers (its own
//! bit-blaster with z3 as a pure SAT solver, and cvc5).
//!
//! State: 16 data registers as 40-bit vectors, the flags AZ AN AC AV SZ as Booleans, and
//! MODE1 ALUSAT as a Boolean input. Two encodings of an instruction:
//!
//! * exact ([`Mode::Exact`]): the mirsim semantics of the instructions the rules produce or
//!   match (immediate loads, moves, COMP/COMPU, PASS, x-1, AND, OR, FEXT, BSET, BCLR),
//!   checked against `sem::exec` and mirsim by the `semantics` test;
//! * generic ([`Mode::Generic`]): any computation is an uninterpreted function of its
//!   operand registers, all flags and ALUSAT (one function per operation and immediate,
//!   one per result and per flag it may write). A rewrite proven this way holds for every
//!   operation of that shape, whatever its exact semantics, as long as it reads only its
//!   operands, the flags and the mode: this proves the rules that only rename registers or
//!   delete dead instructions.

use sharc_cc::mir::{Comp, Imm, Op1, Op2, Reg, MI};
use sharc_cc::peep_proven::{comp_may_write, AC, AN, AV, AZ, SZ};
use sir_smt::term::{Ctx, Sort, T};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Exact,
    Generic,
}

pub const FLAG_BITS: [u32; 5] = [AZ, AN, AC, AV, SZ];
const FLAG_NAMES: [&str; 5] = ["az", "an", "ac", "av", "sz"];

/// A symbolic state.
#[derive(Clone, Debug)]
pub struct St {
    pub r: Vec<T>,
    /// AZ AN AC AV SZ.
    pub f: [T; 5],
    pub sat: T,
}

impl St {
    // TRLC-LINKS: REQ-TC-104
    pub fn initial(c: &mut Ctx) -> St {
        St {
            r: (0..16)
                .map(|k| c.var(&format!("r{}", k), Sort::Bv(40)))
                .collect(),
            f: FLAG_NAMES.map(|n| c.var(n, Sort::Bool)),
            sat: c.var("alusat", Sort::Bool),
        }
    }
}

// TRLC-LINKS: REQ-TC-104
fn rn(r: &Reg) -> usize {
    match r {
        Reg::R(n) => *n as usize,
        _ => panic!("not a data register {:?}", r),
    }
}

// TRLC-LINKS: REQ-TC-104
fn fx(c: &mut Ctx, t: T) -> T {
    c.extract(39, 8, t)
}

// TRLC-LINKS: REQ-TC-104
fn rfix(c: &mut Ctx, v: T) -> T {
    let z = c.bv(0, 8);
    c.concat(v, z)
}

// TRLC-LINKS: REQ-TC-104
fn key(comp: &Comp) -> String {
    let inner = match comp {
        Comp::Op2(op, ..) => format!("op2_{:?}", op),
        Comp::Op1(op, ..) => format!("op1_{:?}", op),
        other => format!("{:?}", other)
            .split('(')
            .next()
            .unwrap_or("")
            .to_string(),
    };
    inner
        .chars()
        .map(|ch| if ch.is_ascii_alphanumeric() { ch } else { '_' })
        .collect()
}

impl Mode {
    // TRLC-LINKS: REQ-TC-104
    /// One instruction.
    pub fn step(self, c: &mut Ctx, s: &St, mi: &MI) -> Result<St, String> {
        let mut n = s.clone();
        match mi {
            MI::Li(d, Imm::Num(v)) => {
                let w = c.bv(*v as u128, 32);
                n.r[rn(d)] = rfix(c, w);
            }
            MI::Mov(None, d, a) => n.r[rn(d)] = s.r[rn(a)],
            MI::Comp(None, comp) if self == Mode::Generic => generic(c, (s, &mut n), (mi, comp)),
            MI::Comp(None, comp) => exact(c, (s, &mut n), comp)?,
            _ => return Err(format!("no encoding for {:?}", mi)),
        }
        Ok(n)
    }

    // TRLC-LINKS: REQ-TC-104
    /// The state after `prog` from `s`.
    fn run(self, c: &mut Ctx, s: St, prog: &[MI]) -> Result<St, String> {
        let mut a = s;
        for mi in prog {
            a = self.step(c, &a, mi)?;
        }
        Ok(a)
    }
}

// TRLC-LINKS: REQ-TC-104
/// A computation as uninterpreted functions of its operands, the flags and ALUSAT.
fn generic(c: &mut Ctx, sn: (&St, &mut St), m: (&MI, &Comp)) {
    let ((s, n), (mi, comp)) = (sn, m);
    let k = key(comp);
    let (d, u) = mi.defs_uses();
    let mut args: Vec<T> = u.iter().map(|r| s.r[rn(r)]).collect();
    args.extend(s.f.iter().copied());
    args.push(s.sat);
    for r in &d {
        n.r[rn(r)] = c.app(&format!("res_{}", k), &args, Sort::Bv(40));
    }
    let w = comp_may_write(comp);
    for (i, _) in FLAG_BITS.iter().enumerate().filter(|(_, b)| w & **b != 0) {
        n.f[i] = c.app(&format!("{}_{}", FLAG_NAMES[i], k), &args, Sort::Bool);
    }
}

// TRLC-LINKS: REQ-TC-104
fn set_fix(c: &mut Ctx, n: &mut St, v: T) {
    let z = c.bv(0, 32);
    n.f[0] = c.eq(v, z);
    n.f[1] = c.bit(v, 31);
    n.f[2] = c.ff();
    n.f[3] = c.ff();
}

// TRLC-LINKS: REQ-TC-104
fn exact(c: &mut Ctx, sn: (&St, &mut St), comp: &Comp) -> Result<(), String> {
    let (s, n) = sn;
    let done = match comp {
        Comp::Comp(a, b) | Comp::CompU(a, b) => {
            let signed = matches!(comp, Comp::Comp(..));
            compare(c, (s, n), (signed, a, b));
            Some(())
        }
        Comp::Op1(op, d, a) => op1_exact(c, (s, n), (op, d, a)),
        Comp::Op2(op @ (Op2::And | Op2::Or), d, a, b) => {
            let (x, y) = (fx(c, s.r[rn(a)]), fx(c, s.r[rn(b)]));
            let r = if *op == Op2::And {
                c.band(x, y)
            } else {
                c.bor(x, y)
            };
            n.r[rn(d)] = rfix(c, r);
            set_fix(c, n, r);
            Some(())
        }
        _ => None,
    };
    done.ok_or_else(|| format!("no exact encoding for {:?}", comp))
}

// TRLC-LINKS: REQ-TC-104
/// A signed or unsigned compare: AZ and AN from the comparison, AC and AV cleared, SZ kept
/// (`sem::set_compare`).
fn compare(c: &mut Ctx, sn: (&St, &mut St), ab: (bool, &Reg, &Reg)) {
    let ((s, n), (signed, a, b)) = (sn, ab);
    let (x, y) = (fx(c, s.r[rn(a)]), fx(c, s.r[rn(b)]));
    let lt = if signed { c.slt(x, y) } else { c.ult(x, y) };
    let ff = c.ff();
    n.f = [c.eq(x, y), lt, ff, ff, s.f[4]];
}

// TRLC-LINKS: REQ-TC-104
/// A one-operand operation, if it has an exact encoding.
fn op1_exact(c: &mut Ctx, sn: (&St, &mut St), op: (&Op1, &Reg, &Reg)) -> Option<()> {
    let ((s, n), (op, d, a)) = (sn, op);
    match op {
        Op1::Pass => {
            let x = fx(c, s.r[rn(a)]);
            n.r[rn(d)] = rfix(c, x);
            set_fix(c, n, x);
        }
        Op1::Dec => dec(c, (s, n), (d, a)),
        _ => {
            let (m, and) = bit_mask(op)?;
            let x = fx(c, s.r[rn(a)]);
            let m = c.bv(m, 32);
            let r = if and { c.band(x, m) } else { c.bor(x, m) };
            n.r[rn(d)] = rfix(c, r);
            let z = c.bv(0, 32);
            n.f[4] = c.eq(r, z);
        }
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-104
/// `arith::sub(x, 1, sat)`: saturates only at the most negative value.
fn dec(c: &mut Ctx, sn: (&St, &mut St), da: (&Reg, &Reg)) {
    let ((s, n), (d, a)) = (sn, da);
    let x = fx(c, s.r[rn(a)]);
    let (one, min, zero) = (c.bv(1, 32), c.bv(0x8000_0000, 32), c.bv(0, 32));
    let is_min = c.eq(x, min);
    let dec = c.sub(x, one);
    let sat_min = c.and2(s.sat, is_min);
    let r = c.ite(sat_min, min, dec);
    n.r[rn(d)] = rfix(c, r);
    set_fix(c, n, r);
    n.f[3] = is_min;
    n.f[2] = c.ne(x, zero);
}

// TRLC-LINKS: REQ-TC-104
/// The mask of a field extract from bit 0 (and), a bit set (or) or a bit clear (and); each
/// sets SZ to `result == 0`.
fn bit_mask(op: &Op1) -> Option<(u128, bool)> {
    match op {
        Op1::Fext(0, l, false) if (1..=31).contains(l) => Some((((1u64 << l) - 1) as u128, true)),
        Op1::BsetI(k) if *k < 32 => Some((1u128 << k, false)),
        Op1::BclrI(k) if *k < 32 => Some((!(1u32 << k) as u128, true)),
        _ => None,
    }
}

/// A rewrite to prove: `to` equals `from` on every register outside `dead` and every
/// flag outside `dead` (bits as in `peep_proven`).
#[derive(Clone, Copy, Debug)]
pub struct Claim<'a> {
    pub from: &'a [MI],
    pub to: &'a [MI],
    pub dead: u32,
    pub mode: Mode,
}

// TRLC-LINKS: REQ-TC-104
/// The claim as a Boolean term in `c`.
pub fn claim(c: &mut Ctx, cl: Claim) -> Result<T, String> {
    let s0 = St::initial(c);
    let a = cl.mode.run(c, s0.clone(), cl.from)?;
    let b = cl.mode.run(c, s0, cl.to)?;
    let mut eqs: Vec<T> = (0..16)
        .filter(|k| cl.dead & (1 << k) == 0)
        .map(|k| c.eq(a.r[k], b.r[k]))
        .collect();
    for (i, _) in FLAG_BITS
        .iter()
        .enumerate()
        .filter(|(_, bit)| cl.dead & **bit == 0)
    {
        eqs.push(c.eq(a.f[i], b.f[i]));
    }
    Ok(c.and(&eqs))
}
