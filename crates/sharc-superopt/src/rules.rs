// ENGMODEL-OWNER-UNIT: FU-TC-SUPEROPT
//! Every instance of each `sharc_cc::peep_proven` rule, and its proof.
//!
//! A rule's `apply` decides only by register equality, the operation and the immediate, so
//! windows over the registers R0..R(n-1) with every pattern of register equalities (all
//! set partitions of the operand slots), every operation of the shapes the rule matches
//! and every immediate it accepts cover every window it can match anywhere. Each window it
//! rewrites gives one query: the rewrite equals the window on every register and flag that
//! may be live after it.

use crate::smt::{Claim, Mode};
use sharc_cc::mir::{Comp, Imm, Op1, Op2, Reg, MI};
use sharc_cc::peep_proven::{Rule, RULES, SZ};
use sir::arith::MulFmt;

// TRLC-LINKS: REQ-TC-104
/// Assignments of `n` slots to registers, one per set partition (restricted growth
/// strings): slot k gets register `R(a[k])`.
pub fn partitions(n: usize) -> Vec<Vec<u8>> {
    let mut g = Growth {
        n,
        a: Vec::new(),
        out: Vec::new(),
    };
    g.go(0);
    g.out
}

/// The restricted growth strings of length `n`, extended from the prefix `a`.
struct Growth {
    n: usize,
    a: Vec<u8>,
    out: Vec<Vec<u8>>,
}

impl Growth {
    // TRLC-LINKS: REQ-TC-104
    /// Extends the prefix; `next` is the largest value the next slot may take.
    fn go(&mut self, next: u8) {
        if self.a.len() == self.n {
            self.out.push(self.a.clone());
            return;
        }
        for v in 0..=next {
            self.a.push(v);
            self.go(if v == next { next + 1 } else { next });
            self.a.pop();
        }
    }
}

// TRLC-LINKS: REQ-TC-104
fn r(n: u8) -> Reg {
    Reg::R(n)
}

// TRLC-LINKS: REQ-TC-104
/// Two-operand operations of every kind the backend emits.
pub fn op2s() -> Vec<Op2> {
    let mut v = vec![
        Op2::Add,
        Op2::Sub,
        Op2::AddCi,
        Op2::SubCi,
        Op2::And,
        Op2::Or,
        Op2::Xor,
        Op2::Min,
        Op2::Max,
        Op2::Clip,
        Op2::FAdd,
        Op2::FSub,
        Op2::FMin,
        Op2::FMax,
        Op2::FCopysign,
        Op2::FClip,
        Op2::FloatBy,
        Op2::FixBy,
        Op2::TruncBy,
        Op2::Scalb,
        Op2::Lshift,
        Op2::Ashift,
        Op2::Rot,
        Op2::FMul,
    ];
    for f in [MulFmt::SSI, MulFmt::UUI, MulFmt::SSF, MulFmt::UUF] {
        for rnd in [false, true] {
            v.push(Op2::Mul(f, rnd));
        }
    }
    v
}

// TRLC-LINKS: REQ-TC-104
pub fn op1s() -> Vec<Op1> {
    vec![
        Op1::Pass,
        Op1::Neg,
        Op1::Abs,
        Op1::Not,
        Op1::Inc,
        Op1::Dec,
        Op1::FPass,
        Op1::FNeg,
        Op1::FAbs,
        Op1::Float,
        Op1::Fix,
        Op1::Trunc,
        Op1::Rnd,
        Op1::Recips,
        Op1::Leftz,
        Op1::LshiftI(-3),
        Op1::AshiftI(5),
        Op1::RotI(7),
        Op1::Fext(4, 8, true),
        Op1::Fdep(3, 5),
        Op1::BsetI(9),
        Op1::BclrI(30),
    ]
}

// TRLC-LINKS: REQ-TC-104
/// Immediates worth trying: every mask, bit and inverted bit, and others.
pub fn imms() -> Vec<u32> {
    let mut v = vec![
        0,
        1,
        2,
        3,
        5,
        0x8000_0000,
        u32::MAX,
        0x7FFF_FFFF,
        0x1234_5678,
    ];
    for k in 0..32 {
        v.push(1 << k);
        v.push(!(1u32 << k));
        v.push(((1u64 << k) - 1) as u32);
    }
    v.sort();
    v.dedup();
    v
}

// TRLC-LINKS: REQ-TC-104
/// Every computation over the slots `a` (destination, then operands).
fn comps(a: &[u8]) -> Vec<Comp> {
    let mut v: Vec<Comp> = op2s()
        .into_iter()
        .map(|op| Comp::Op2(op, r(a[0]), r(a[1]), r(a[2])))
        .collect();
    v.extend(op1s().into_iter().map(|op| Comp::Op1(op, r(a[0]), r(a[1]))));
    v.push(Comp::Comp(r(a[1]), r(a[2])));
    v.push(Comp::CompU(r(a[1]), r(a[2])));
    v
}

// TRLC-LINKS: REQ-TC-104
/// Whether a computation may follow an immediate load in a window.
fn after_li(c: &Comp) -> bool {
    matches!(
        c,
        Comp::Op2(Op2::And | Op2::Or | Op2::Add, ..) | Comp::Comp(..) | Comp::CompU(..)
    )
}

// TRLC-LINKS: REQ-TC-104
/// Every window of length 1 and 2 the generator considers (a superset of every rule's
/// shape).
pub fn windows() -> Vec<Vec<MI>> {
    let mut out = Vec::new();
    // First instruction: a move (slots d, s) or an immediate load (slot t).
    for p in partitions(5) {
        let mov = MI::Mov(None, r(p[0]), r(p[1]));
        out.extend(
            comps(&p[2..5])
                .into_iter()
                .map(|c| vec![mov.clone(), MI::Comp(None, c)]),
        );
    }
    for p in partitions(4) {
        for m in imms() {
            let li = MI::Li(r(p[0]), Imm::Num(m));
            let cs = comps(&p[1..4]).into_iter().filter(after_li);
            out.extend(cs.map(|c| vec![li.clone(), MI::Comp(None, c)]));
        }
    }
    for p in partitions(3) {
        out.extend(singles(&p));
    }
    out
}

// TRLC-LINKS: REQ-TC-104
/// The windows over the three slots `p` that start with a load or are one instruction.
fn singles(p: &[u8]) -> Vec<Vec<MI>> {
    let mut out: Vec<Vec<MI>> = [0u32, 1, 0x8000_0000, 0x1234_5678]
        .into_iter()
        .map(|m| {
            vec![
                MI::Li(r(p[0]), Imm::Num(m)),
                MI::Mov(None, r(p[1]), r(p[2])),
            ]
        })
        .collect();
    out.extend(comps(p).into_iter().map(|c| vec![MI::Comp(None, c)]));
    out.push(vec![MI::Mov(None, r(p[0]), r(p[1]))]);
    out.push(vec![MI::Li(r(p[0]), Imm::Num(7))]);
    out
}

// TRLC-LINKS: REQ-TC-104
/// Rules whose proof is generic (uninterpreted operations): they only rename registers or
/// delete dead instructions.
pub fn generic(rule: &Rule) -> bool {
    matches!(rule.name, "mov-op" | "mov-fwd" | "dead")
}

/// A proof obligation of one rule instance: `to` equals `from` outside `dead`.
#[derive(Debug, Clone)]
pub struct Obligation {
    pub rule: &'static str,
    pub from: Vec<MI>,
    pub to: Vec<MI>,
    pub dead: u32,
    pub mode: Mode,
}

impl Obligation {
    // TRLC-LINKS: REQ-TC-104
    fn claim(&self) -> Claim<'_> {
        Claim {
            from: &self.from,
            to: &self.to,
            dead: self.dead,
            mode: self.mode,
        }
    }

    // TRLC-LINKS: REQ-TC-104, REQ-TC-102
    /// Proves the obligation with both solver legs; `Ok` only on `unsat` from both.
    pub fn prove(&self, timeout_ms: u64) -> Result<(), String> {
        let mut c = sir_smt::term::Ctx::new();
        let t = crate::smt::claim(&mut c, self.claim())?;
        match sir_smt::solver::prove(&mut c, t, timeout_ms) {
            sir_smt::solver::Answer::Unsat => Ok(()),
            sir_smt::solver::Answer::Sat(m) => Err(format!("refuted ({:?})", m.values)),
            sir_smt::solver::Answer::Unknown(w) => Err(format!("unknown: {}", w)),
        }
    }
}

// TRLC-LINKS: REQ-TC-104
/// Every instance of every rule with its query; an error names a rule instance that cannot
/// be encoded or that keeps a flag whose hardware behaviour mirsim does not model.
pub fn obligations() -> Result<Vec<Obligation>, String> {
    let mut out = Vec::new();
    let ws = windows();
    for rule in RULES {
        for w in ws.iter().filter(|w| w.len() == rule.len) {
            out.extend(instance(rule, w)?);
        }
    }
    Ok(out)
}

// TRLC-LINKS: REQ-TC-104
/// The obligation of `rule` on window `w`, if it rewrites it.
fn instance(rule: &Rule, w: &[MI]) -> Result<Option<Obligation>, String> {
    let Some(rw) = (rule.apply)(w) else {
        return Ok(None);
    };
    let mode = if generic(rule) {
        Mode::Generic
    } else {
        Mode::Exact
    };
    // SZ: mirsim clears it on COMP and leaves it on shifter Op1s, the hardware the
    // reverse; an exact proof may not rely on it.
    if mode == Mode::Exact && rw.kept_flags & SZ != 0 {
        return Err(format!("{}: keeps SZ in an exact proof", rule.name));
    }
    let dead = rw.needs_dead(w);
    let ob = Obligation {
        rule: rule.name,
        from: w.to_vec(),
        to: rw.to,
        dead,
        mode,
    };
    // Encodable?
    crate::smt::claim(&mut sir_smt::term::Ctx::new(), ob.claim())
        .map_err(|e| format!("{}: {:?}: {}", rule.name, w, e))?;
    Ok(Some(ob))
}
