// ENGMODEL-OWNER-UNIT: FU-TC-SUPEROPT
//! Enumerative search for a shorter replacement of a window: every single instruction (and
//! the empty sequence) over the window's registers and immediates, from a vocabulary of
//! ALU, shifter and move operations, filtered on random states with [`crate::sem::exec`].
//! Survivors are candidates only; a rule needs its proof (`rules`).

use crate::sem::{exec, supported, State};
use sharc_cc::mir::{Comp, Imm, Op1, Op2, Reg, MI};
use sharc_cc::peep_proven::FLAGS;

/// A small deterministic generator.
#[derive(Debug, Clone)]
pub struct Rng(pub u64);
impl Rng {
    // TRLC-LINKS: REQ-TC-106
    pub fn next_u64(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

// TRLC-LINKS: REQ-TC-106
fn regs_of(w: &[MI]) -> Vec<Reg> {
    let mut v: Vec<Reg> = Vec::new();
    let regs = w.iter().flat_map(|mi| {
        let (d, u) = mi.defs_uses();
        u.into_iter().chain(d)
    });
    for r in regs {
        if matches!(r, Reg::R(_)) && !v.contains(&r) {
            v.push(r);
        }
    }
    v
}

// TRLC-LINKS: REQ-TC-106
fn imms_of(w: &[MI]) -> Vec<u32> {
    let mut v = vec![0, 1, u32::MAX];
    for mi in w {
        if let MI::Li(_, Imm::Num(n)) = mi {
            v.push(*n);
        }
    }
    v.sort();
    v.dedup();
    v
}

// TRLC-LINKS: REQ-TC-106
/// The unary operations with immediate `m` of the window built in.
fn imm_ops(m: u32, o1: &mut Vec<Op1>) {
    if m != 0 && m != u32::MAX && (m.wrapping_add(1) & m) == 0 {
        o1.push(Op1::Fext(0, m.count_ones() as u8, false));
    }
    if m.count_ones() == 1 {
        o1.push(Op1::BsetI(m.trailing_zeros() as u8));
        o1.push(Op1::LshiftI(m.trailing_zeros() as i8));
    }
    if (!m).count_ones() == 1 {
        o1.push(Op1::BclrI((!m).trailing_zeros() as u8));
    }
    if m < 32 {
        o1.push(Op1::LshiftI(m as i8));
        o1.push(Op1::LshiftI(-(m as i8)));
        o1.push(Op1::AshiftI(-(m as i8)));
    }
}

const OP2S: [Op2; 11] = [
    Op2::Add,
    Op2::Sub,
    Op2::And,
    Op2::Or,
    Op2::Xor,
    Op2::Min,
    Op2::Max,
    Op2::Clip,
    Op2::Lshift,
    Op2::Ashift,
    Op2::Mul(sir::arith::MulFmt::SSI, false),
];

// TRLC-LINKS: REQ-TC-106
/// The instructions into `d` from `a`: unary operations, the move, and binary operations
/// with every register `rs` as the second operand.
fn insts_from(d: Reg, a: Reg, ops: (&[Reg], &[Op1])) -> Vec<MI> {
    let (rs, o1) = ops;
    let mut out: Vec<MI> = o1
        .iter()
        .map(|op| MI::Comp(None, Comp::Op1(*op, d, a)))
        .collect();
    out.push(MI::Mov(None, d, a));
    for &b in rs {
        out.extend(
            OP2S.iter()
                .map(|op| MI::Comp(None, Comp::Op2(*op, d, a, b))),
        );
    }
    out
}

// TRLC-LINKS: REQ-TC-106
/// The signed and unsigned compares of every pair of registers.
fn compares(rs: &[Reg]) -> Vec<MI> {
    let mut out = Vec::new();
    for &a in rs {
        for &b in rs {
            out.push(MI::Comp(None, Comp::Comp(a, b)));
            out.push(MI::Comp(None, Comp::CompU(a, b)));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-106
/// Candidate single instructions.
pub fn vocabulary(w: &[MI]) -> Vec<MI> {
    let rs = regs_of(w);
    let mut out = Vec::new();
    let mut o1 = vec![
        Op1::Pass,
        Op1::Neg,
        Op1::Abs,
        Op1::Not,
        Op1::Inc,
        Op1::Dec,
        Op1::Leftz,
    ];
    for m in imms_of(w) {
        imm_ops(m, &mut o1);
    }
    for &d in &rs {
        for &a in &rs {
            out.extend(insts_from(d, a, (&rs, &o1)));
        }
        out.extend(imms_of(w).into_iter().map(|m| MI::Li(d, Imm::Num(m))));
    }
    out.extend(compares(&rs));
    out.retain(supported);
    out
}

// TRLC-LINKS: REQ-TC-106
fn random_state(r: &mut Rng) -> State {
    let mut s = State {
        r: [0; 16],
        az: false,
        an: false,
        ac: false,
        av: false,
        sz: false,
        alusat: r.next_u64() & 7 == 0,
    };
    for x in &mut s.r {
        let v = r.next_u64();
        *x = match v % 6 {
            0 => (v >> 8) & 0xFF_FFFF_FFFF,
            1 => ((v >> 20) % 5) << 8,
            2 => 0xFF_FFFF_FF00 - (((v >> 20) % 3) << 8),
            3 => 0x80_0000_0000 + (((v >> 20) % 3) << 8),
            4 => 0x7F_FFFF_FF00,
            _ => (v >> 16) & 0xFF_FFFF_FF00,
        };
    }
    let f = r.next_u64();
    s.az = f & 1 != 0;
    s.an = f & 2 != 0;
    s.ac = f & 4 != 0;
    s.av = f & 8 != 0;
    s.sz = f & 16 != 0;
    s
}

// TRLC-LINKS: REQ-TC-106
fn agree(a: &State, b: &State, dead: u32) -> bool {
    for k in 0..16 {
        if dead & (1 << k) == 0 && a.r[k] != b.r[k] {
            return false;
        }
    }
    let fl = [
        (a.az, b.az, 16),
        (a.an, b.an, 17),
        (a.ac, b.ac, 18),
        (a.av, b.av, 19),
        (a.sz, b.sz, 20),
    ];
    fl.iter()
        .all(|(x, y, bit)| dead & (1 << bit) != 0 || x == y)
}

// TRLC-LINKS: REQ-TC-106
/// `s` after running `prog`.
fn run(s: &State, prog: &[MI]) -> State {
    let mut t = *s;
    for mi in prog {
        exec(&mut t, mi);
    }
    t
}

/// The random test states and the window's results on them.
struct Oracle<'a> {
    w: &'a [MI],
    dead: u32,
    states: Vec<State>,
    outs: Vec<State>,
}

impl Oracle<'_> {
    // TRLC-LINKS: REQ-TC-106
    /// Whether `cand` agrees with the window on every test state.
    fn fits(&self, cand: &[MI]) -> bool {
        // Never read what the window does not read.
        let ex = sharc_cc::peep_proven::exposed;
        if ex(cand) & !ex(self.w) != 0 {
            return false;
        }
        let d = self.dead & (0xFFFF | FLAGS);
        self.states
            .iter()
            .zip(&self.outs)
            .all(|(s, o)| agree(&run(s, cand), o, d))
    }
}

// TRLC-LINKS: REQ-TC-106
/// The shortest replacement found for `w` given what is dead after it (only sequences
/// shorter than `w`; ties: vocabulary order), or `None`. SZ is treated as live whenever a
/// shifter operation is involved and not dead, since mirsim and the hardware differ on it.
pub fn search(w: &[MI], dead: u32, tests: usize) -> Option<Vec<MI>> {
    if !w.iter().all(supported) {
        return None;
    }
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let states: Vec<State> = (0..tests).map(|_| random_state(&mut rng)).collect();
    let outs: Vec<State> = states.iter().map(|s| run(s, w)).collect();
    let o = Oracle {
        w,
        dead,
        states,
        outs,
    };
    if o.fits(&[]) {
        return Some(vec![]);
    }
    if w.len() < 2 {
        return None;
    }
    vocabulary(w)
        .into_iter()
        .find(|c| o.fits(std::slice::from_ref(c)))
        .map(|c| vec![c])
}
