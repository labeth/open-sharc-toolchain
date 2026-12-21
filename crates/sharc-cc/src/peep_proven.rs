// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Proven peephole rules (`-fproven-peep`): short straight-line windows of machine IR
//! rewritten into shorter equivalent ones. The rule shapes come from the superoptimiser in
//! `crates/sharc-superopt` (searched on windows mined from compiled firmware), and every
//! rule is proven there for every instance it can match (all register alias patterns,
//! operations and immediates), against `mirsim`'s semantics, as a test.
//!
//! Applicability is decided by a conservative liveness analysis of the data registers
//! R0-R15 and the status flags AZ, AN, AC, AV and SZ over the function: labels and jumps
//! and hardware loops (DO and its loop end) are followed; everything else that is not a
//! plain computation, register move, immediate load, memory access or NOP (calls, returns,
//! mode and status writes, inline assembly, multifunction instructions) makes every
//! register and flag live.
//! A rule fires only when the registers and flags in which the replacement may differ are
//! dead after the window, and the replacement reads nothing the window did not read (so
//! the liveness facts of the other windows stay true and one pass can apply many
//! rewrites).

use crate::hooks::MirPass;
use crate::mir::{Cc, Comp, Imm, MFunc, Op1, Op2, Reg, MI};
use std::collections::BTreeMap;

/// The pass registered as `proven-peep`.
#[derive(Debug)]
pub struct ProvenPeep;

impl MirPass for ProvenPeep {
    // TRLC-LINKS: REQ-TC-104
    fn name(&self) -> &str {
        "proven-peep"
    }
    // TRLC-LINKS: REQ-TC-104
    fn run(&self, f: &mut MFunc) {
        run(f);
    }
}

pub const AZ: u32 = 1 << 16;
pub const AN: u32 = 1 << 17;
pub const AC: u32 = 1 << 18;
pub const AV: u32 = 1 << 19;
pub const SZ: u32 = 1 << 20;
pub const ALU: u32 = AZ | AN | AC | AV;
pub const FLAGS: u32 = ALU | SZ;
pub const ALL: u32 = 0xFFFF | FLAGS;

// TRLC-LINKS: REQ-TC-104
pub fn rbit(r: Reg) -> u32 {
    match r {
        Reg::R(n) => 1 << n,
        _ => 0,
    }
}

/// Flags a condition reads.
// TRLC-LINKS: REQ-TC-104
pub fn cc_reads(c: Cc) -> u32 {
    match c {
        Cc::Eq | Cc::Ne => AZ,
        // PGR Table 4-37 footnotes 1-4: AV (with ALUSAT clear) inverts AN
        Cc::Lt | Cc::Ge | Cc::Le | Cc::Gt => AZ | AN | AV,
        Cc::Ac | Cc::NotAc => AC,
        Cc::Av | Cc::NotAv => AV,
        Cc::Sz | Cc::NotSz => SZ,
    }
}

// TRLC-LINKS: REQ-TC-104
fn shifter1(op: &Op1) -> bool {
    matches!(
        op,
        Op1::LshiftI(_)
            | Op1::AshiftI(_)
            | Op1::RotI(_)
            | Op1::Fext(..)
            | Op1::Fdep(..)
            | Op1::BsetI(_)
            | Op1::BclrI(_)
            | Op1::Leftz
    )
}

/// Flags a two-operand computation writes (the same on the hardware and in mirsim):
/// shifter operations SZ, multiplications none, ALU operations AZ AN AC AV.
// TRLC-LINKS: REQ-TC-104
fn op2_flags(op: &Op2) -> u32 {
    match op {
        Op2::Lshift | Op2::Ashift | Op2::Rot => SZ,
        Op2::Mul(..) | Op2::FMul => 0,
        _ => ALU,
    }
}

/// Flags a computation may write (PGR chapter 11: ALU operations set AZ AN AC AV, shifter
/// operations SZ). A compare keeps SZ on the hardware and in mirsim; SZ stays in its set
/// here, conservatively, so the rules fire exactly where they did when mirsim cleared it.
// TRLC-LINKS: REQ-TC-104
pub fn comp_may_write(c: &Comp) -> u32 {
    match c {
        Comp::Op2(op, ..) => op2_flags(op),
        Comp::Op1(op, ..) if shifter1(op) => SZ,
        Comp::Op1(..) => ALU,
        Comp::Comp(..) | Comp::CompU(..) | Comp::FComp(..) => ALU | SZ,
        Comp::Btst(..) => SZ,
        _ => FLAGS,
    }
}

/// Flags a computation certainly writes on both the hardware and mirsim (it kills their
/// liveness when unconditional).
// TRLC-LINKS: REQ-TC-104
fn comp_kills(c: &Comp) -> u32 {
    match c {
        Comp::Op2(op, ..) => op2_flags(op),
        Comp::Op1(op, ..) if shifter1(op) => 0,
        Comp::Op1(..) => ALU,
        Comp::Comp(..) | Comp::CompU(..) | Comp::FComp(..) => ALU,
        Comp::Btst(..) => SZ,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-104
fn comp_flag_reads(c: &Comp) -> u32 {
    match c {
        Comp::Op2(Op2::AddCi | Op2::SubCi, ..) => AC,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-104
fn is_r(r: &Reg) -> bool {
    matches!(r, Reg::R(_))
}

// TRLC-LINKS: REQ-TC-104
fn regs(v: &[Reg]) -> u32 {
    v.iter().fold(0u32, |m, r| m | rbit(*r))
}

/// The liveness effect of a computation `mi` (condition `c`, operation `comp`): only data
/// and MR registers, else a barrier.
// TRLC-LINKS: REQ-TC-104
fn comp_effect(mi: &MI, c: &Option<Cc>, comp: &Comp) -> Option<(u32, u32)> {
    let (d, u) = mi.defs_uses();
    let mr = |r: &Reg| matches!(r, Reg::Mr(_));
    if !d.iter().chain(u.iter()).all(|r| is_r(r) || mr(r)) {
        return None;
    }
    let uses = regs(&u) | comp_flag_reads(comp) | c.map_or(0, cc_reads);
    let kills = if c.is_none() {
        regs(&d) | comp_kills(comp)
    } else {
        0
    };
    Some((uses, kills))
}

/// The liveness effect of a register move `mi` (condition `c`, destination and source
/// `ds`): a barrier for system registers.
// TRLC-LINKS: REQ-TC-104
fn mov_effect(mi: &MI, c: &Option<Cc>, ds: (&Reg, &Reg)) -> Option<(u32, u32)> {
    if matches!(ds.0, Reg::Sys(_)) || matches!(ds.1, Reg::Sys(_)) {
        return None;
    }
    let (dd, u) = mi.defs_uses();
    let uses = regs(&u) | c.map_or(0, cc_reads);
    let kills = if c.is_none() { regs(&dd) } else { 0 };
    Some((uses, kills))
}

/// The liveness effect of a memory access or address computation: a barrier when it
/// involves a system or MR register.
// TRLC-LINKS: REQ-TC-104
fn mem_effect(mi: &MI) -> Option<(u32, u32)> {
    let (d, u) = mi.defs_uses();
    if d.iter()
        .chain(u.iter())
        .any(|r| matches!(r, Reg::Sys(_) | Reg::Mr(_)))
    {
        return None;
    }
    Some((regs(&u), regs(&d)))
}

/// The effect of an instruction on register/flag liveness: `Some((uses, kills))`, or
/// `None` for a barrier (everything live before it).
// TRLC-LINKS: REQ-TC-104
pub fn effect(mi: &MI) -> Option<(u32, u32)> {
    match mi {
        MI::Comp(c, comp) => comp_effect(mi, c, comp),
        MI::Mov(c, d, s) => mov_effect(mi, c, (d, s)),
        MI::Li(d, _) => (!matches!(d, Reg::Sys(_))).then(|| (0, rbit(*d))),
        MI::Ld(..) | MI::St(..) | MI::Modify(..) | MI::ModifyM(..) | MI::SlotAddr(..) => {
            mem_effect(mi)
        }
        MI::Label(_) | MI::Loc(..) => Some((0, 0)),
        _ => None,
    }
}

/// The control flow `liveness` follows: label positions, and per hardware loop its first
/// body instruction and the instruction after its `LoopEnd`.
struct Flow<'a> {
    insts: &'a [MI],
    label_at: BTreeMap<u32, usize>,
    body_start: BTreeMap<u32, usize>,
    after_end: BTreeMap<u32, usize>,
}

impl<'a> Flow<'a> {
    // TRLC-LINKS: REQ-TC-104
    fn new(insts: &'a [MI]) -> Flow<'a> {
        let at = |f: fn(&MI) -> Option<u32>, off: usize| -> BTreeMap<u32, usize> {
            insts
                .iter()
                .enumerate()
                .filter_map(|(k, mi)| f(mi).map(|l| (l, k + off)))
                .collect()
        };
        // Hardware loops: `LCNTR = Rc, DO end UNTIL LCE` falls into its body; after the
        // body's last instruction (the `LoopEnd` pseudo that follows it) control returns to
        // the first body instruction or leaves the loop (PGR 4-45). The loop counter is not
        // a data register.
        Flow {
            insts,
            label_at: at(
                |mi| {
                    if let MI::Label(l) = mi {
                        Some(*l)
                    } else {
                        None
                    }
                },
                0,
            ),
            body_start: at(
                |mi| {
                    if let MI::Do(_, l) = mi {
                        Some(*l)
                    } else {
                        None
                    }
                },
                1,
            ),
            after_end: at(
                |mi| {
                    if let MI::LoopEnd(l) = mi {
                        Some(*l)
                    } else {
                        None
                    }
                },
                1,
            ),
        }
    }

    /// Live registers and flags (after, before) instruction `k`, given those before each
    /// instruction (`live_in`).
    // TRLC-LINKS: REQ-TC-104
    fn transfer(&self, k: usize, live_in: &[u32]) -> (u32, u32) {
        let at = |m: &BTreeMap<u32, usize>, l: &u32| m.get(l).map_or(ALL, |&t| live_in[t]);
        let next = live_in[k + 1];
        match &self.insts[k] {
            MI::Jump(c, l, false) => {
                let t = at(&self.label_at, l);
                let lo = if c.is_some() { t | next } else { t };
                (lo, lo | c.map_or(0, cc_reads))
            }
            MI::Do(c, l) => {
                // Also as if the body were skipped (conservative for a zero count).
                let lo = next | at(&self.after_end, l);
                (lo, lo | rbit(*c))
            }
            MI::LoopEnd(l) => {
                let lo = at(&self.body_start, l) | next;
                (lo, lo)
            }
            MI::Nop => (next, next),
            mi => (next, through(mi, next)),
        }
    }

    /// One backward sweep; whether anything changed.
    // TRLC-LINKS: REQ-TC-104
    fn sweep(&self, live_in: &mut [u32], out: &mut [u32]) -> bool {
        let mut changed = false;
        for k in (0..self.insts.len()).rev() {
            let (lo, li) = self.transfer(k, live_in);
            if out[k] != lo || live_in[k] != li {
                out[k] = lo;
                live_in[k] = li;
                changed = true;
            }
        }
        changed
    }
}

/// What is live before a straight-line instruction `mi` with `lo` live after it.
// TRLC-LINKS: REQ-TC-104
fn through(mi: &MI, lo: u32) -> u32 {
    match effect(mi) {
        Some((u, kill)) => (lo & !kill) | u,
        None => ALL,
    }
}

/// Live registers and flags after each instruction.
// TRLC-LINKS: REQ-TC-104
pub fn liveness(insts: &[MI]) -> Vec<u32> {
    let n = insts.len();
    let flow = Flow::new(insts);
    let mut live_in = vec![0u32; n + 1];
    live_in[n] = ALL;
    let mut out = vec![0u32; n];
    while flow.sweep(&mut live_in, &mut out) {}
    out
}

/// Registers and flags a sequence reads before writing them (upward-exposed uses).
// TRLC-LINKS: REQ-TC-104
pub fn exposed(seq: &[MI]) -> u32 {
    let mut written = 0u32;
    let mut used = 0u32;
    for mi in seq {
        let (u, k) = effect(mi).unwrap_or((ALL, 0));
        used |= u & !written;
        written |= k;
    }
    used
}

/// Flags a sequence may write.
// TRLC-LINKS: REQ-TC-104
pub fn may_write(seq: &[MI]) -> u32 {
    seq.iter()
        .map(|mi| match mi {
            MI::Comp(_, c) => comp_may_write(c),
            _ => 0,
        })
        .fold(0, |a, b| a | b)
}

/// A rule's rewrite of one window.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rewrite {
    pub to: Vec<MI>,
    /// Registers that must be dead after the window.
    pub dead_regs: u32,
    /// Flags the proof shows equal (they may be live); the other flags either sequence
    /// may write must be dead.
    pub kept_flags: u32,
}

impl Rewrite {
    /// What must be dead after `from` for this rewrite.
    // TRLC-LINKS: REQ-TC-104
    pub fn needs_dead(&self, from: &[MI]) -> u32 {
        self.dead_regs | ((may_write(from) | may_write(&self.to)) & !self.kept_flags)
    }
}

/// A rule: its name, its window length, and its rewrite of a matching window.
#[derive(Debug)]
pub struct Rule {
    pub name: &'static str,
    pub len: usize,
    pub apply: fn(&[MI]) -> Option<Rewrite>,
}

// TRLC-LINKS: REQ-TC-104
fn op1(op: Op1, d: Reg, a: Reg) -> MI {
    MI::Comp(None, Comp::Op1(op, d, a))
}

/// Both operands are data registers.
// TRLC-LINKS: REQ-TC-104
fn all_r(a: &Reg, b: &Reg) -> bool {
    is_r(a) && is_r(b)
}

/// One of the data-register operands `a`, `b` is `d`.
// TRLC-LINKS: REQ-TC-104
fn uses_r(d: Reg, a: &Reg, b: &Reg) -> bool {
    (*a == d || *b == d) && all_r(a, b)
}

/// `c` with the copy `d = s` folded in, when `c` writes `d` and reads it.
// TRLC-LINKS: REQ-TC-104
fn fold_copy(c: &Comp, d: Reg, s: Reg) -> Option<MI> {
    let sub = |r: &Reg| if *r == d { s } else { *r };
    match c {
        Comp::Op2(op, x, a, b) if *x == d && uses_r(d, a, b) => {
            Some(MI::Comp(None, Comp::Op2(*op, d, sub(a), sub(b))))
        }
        Comp::Op1(op, x, a) if *x == d && *a == d => Some(op1(*op, d, s)),
        _ => None,
    }
}

/// `Rd = Rs; Rd = Rd op Ry` (or `Ry op Rd`, or one-operand `op Rd`) -> the operation on
/// Rs: the copy is folded into its only reader.
// TRLC-LINKS: REQ-TC-104
fn mov_op(w: &[MI]) -> Option<Rewrite> {
    let (MI::Mov(None, d, s), MI::Comp(None, c)) = (&w[0], &w[1]) else {
        return None;
    };
    if !is_r(d) || !is_r(s) {
        return None;
    }
    let to = fold_copy(c, *d, *s)?;
    Some(Rewrite {
        to: vec![to],
        dead_regs: 0,
        kept_flags: FLAGS,
    })
}

/// `c` reading `s` instead of the copy `d` it reads, when it writes another data register.
// TRLC-LINKS: REQ-TC-104
fn forward_copy(c: &Comp, d: Reg, s: Reg) -> Option<MI> {
    let sub = |r: &Reg| if *r == d { s } else { *r };
    match c {
        Comp::Op2(op, x, a, b) if *x != d && is_r(x) && uses_r(d, a, b) => {
            Some(MI::Comp(None, Comp::Op2(*op, *x, sub(a), sub(b))))
        }
        Comp::Op1(op, x, a) if *x != d && *a == d && is_r(x) => Some(op1(*op, *x, s)),
        _ => None,
    }
}

/// `Rd = Rs; Re = Rd op Ry` (Re != Rd) with Rd dead afterwards -> `Re = Rs op Ry`.
// TRLC-LINKS: REQ-TC-104
fn mov_fwd(w: &[MI]) -> Option<Rewrite> {
    let (MI::Mov(None, d, s), MI::Comp(None, c)) = (&w[0], &w[1]) else {
        return None;
    };
    if !is_r(d) || !is_r(s) || d == s {
        return None;
    }
    let to = forward_copy(c, *d, *s)?;
    Some(Rewrite {
        to: vec![to],
        dead_regs: rbit(*d),
        kept_flags: FLAGS,
    })
}

/// `Rt = 0; COMP(Rx, Rt)` with Rt dead -> `Rt = PASS Rx` (AZ AN AC AV equal; for COMPU
/// AN differs, so it must be dead).
// TRLC-LINKS: REQ-TC-104
fn li0_comp(w: &[MI]) -> Option<Rewrite> {
    let (MI::Li(t, Imm::Num(0)), MI::Comp(None, c)) = (&w[0], &w[1]) else {
        return None;
    };
    let (x, signed) = match c {
        Comp::Comp(x, y) if y == t => (x, true),
        Comp::CompU(x, y) if y == t => (x, false),
        _ => return None,
    };
    if !is_r(t) || !is_r(x) || x == t {
        return None;
    }
    Some(Rewrite {
        to: vec![op1(Op1::Pass, *t, *x)],
        dead_regs: rbit(*t),
        kept_flags: if signed { ALU } else { AZ | AC | AV },
    })
}

/// `Rt = 1; COMP(Rx, Rt)` (or COMPU) with Rt dead -> `Rt = Rx - 1`: AZ equal (x == 1).
// TRLC-LINKS: REQ-TC-104
fn li1_comp(w: &[MI]) -> Option<Rewrite> {
    let (MI::Li(t, Imm::Num(1)), MI::Comp(None, Comp::Comp(x, y) | Comp::CompU(x, y))) =
        (&w[0], &w[1])
    else {
        return None;
    };
    if y != t || x == t {
        return None;
    }
    if !is_r(t) || !is_r(x) {
        return None;
    }
    Some(Rewrite {
        to: vec![op1(Op1::Dec, *t, *x)],
        dead_regs: rbit(*t),
        kept_flags: AZ,
    })
}

/// The operand of `a`, `b` that is not `t`, when exactly one of them is `t`.
// TRLC-LINKS: REQ-TC-104
fn other_operand<'a>(a: &'a Reg, b: &'a Reg, t: &Reg) -> Option<&'a Reg> {
    if b == t && a != t {
        Some(a)
    } else if a == t && b != t {
        Some(b)
    } else {
        None
    }
}

/// The shifter operation that computes `x op m` for the mask `m`: FEXT for an AND with
/// 2^k - 1, BCLR for an AND with ~2^k, BSET for an OR with 2^k.
// TRLC-LINKS: REQ-TC-104
fn bit_op(op: &Op2, m: u32) -> Option<Op1> {
    match op {
        Op2::And if m != 0 && m != u32::MAX && (m.wrapping_add(1) & m) == 0 => {
            Some(Op1::Fext(0, m.count_ones() as u8, false))
        }
        Op2::And if (!m).count_ones() == 1 => Some(Op1::BclrI((!m).trailing_zeros() as u8)),
        Op2::Or if m.count_ones() == 1 => Some(Op1::BsetI(m.trailing_zeros() as u8)),
        _ => None,
    }
}

/// `Rt = 2^k - 1; Rd = Rx AND Rt` (k in 1..=31) -> `Rd = FEXT Rx BY 0:k`;
/// `Rt = 2^k; Rd = Rx OR Rt` -> `Rd = BSET Rx BY k`; `Rt = ~2^k; Rd = Rx AND Rt` ->
/// `Rd = BCLR Rx BY k`. Rt must be dead (or be Rd); the flags differ (ALU against
/// shifter), so all of them must be dead.
// TRLC-LINKS: REQ-TC-104
fn li_bits(w: &[MI]) -> Option<Rewrite> {
    let (MI::Li(t, Imm::Num(m)), MI::Comp(None, Comp::Op2(op, d, a, b))) = (&w[0], &w[1]) else {
        return None;
    };
    let x = other_operand(a, b, t)?;
    if !is_r(t) || !is_r(d) || !is_r(x) {
        return None;
    }
    let new = bit_op(op, *m)?;
    Some(Rewrite {
        to: vec![op1(new, *d, *x)],
        dead_regs: if t == d { 0 } else { rbit(*t) },
        kept_flags: 0,
    })
}

/// `Rt = k; Rd = Rt` with Rt dead (Rt != Rd) -> `Rd = k`.
// TRLC-LINKS: REQ-TC-104
fn li_mov(w: &[MI]) -> Option<Rewrite> {
    let (MI::Li(t, k), MI::Mov(None, d, s)) = (&w[0], &w[1]) else {
        return None;
    };
    if s != t || d == t {
        return None;
    }
    if !is_r(t) || !is_r(d) {
        return None;
    }
    Some(Rewrite {
        to: vec![MI::Li(*d, k.clone())],
        dead_regs: rbit(*t),
        // Neither instruction writes a flag.
        kept_flags: 0,
    })
}

/// A computation on data registers only (no carry input).
// TRLC-LINKS: REQ-TC-104
fn comp_on_r(c: &Comp) -> bool {
    match c {
        Comp::Op2(op, d, a, b) => is_r(d) && all_r(a, b) && !matches!(op, Op2::AddCi | Op2::SubCi),
        Comp::Op1(_, d, a) => all_r(d, a),
        _ => false,
    }
}

/// An unconditional immediate load, register move or computation on data registers only.
// TRLC-LINKS: REQ-TC-104
fn removable(mi: &MI) -> bool {
    match mi {
        MI::Li(d, _) => is_r(d),
        MI::Mov(None, d, s) => all_r(d, s),
        MI::Comp(None, c) => comp_on_r(c),
        _ => false,
    }
}

/// An immediate load, register move or computation on data registers whose results and
/// flags are all dead.
// TRLC-LINKS: REQ-TC-104
fn dead(w: &[MI]) -> Option<Rewrite> {
    let mi = &w[0];
    if !removable(mi) {
        return None;
    }
    let (d, _) = mi.defs_uses();
    Some(Rewrite {
        to: vec![],
        dead_regs: regs(&d),
        kept_flags: 0,
    })
}

/// Every rule, in the order they are tried at a position.
pub const RULES: &[Rule] = &[
    Rule {
        name: "mov-op",
        len: 2,
        apply: mov_op,
    },
    Rule {
        name: "mov-fwd",
        len: 2,
        apply: mov_fwd,
    },
    Rule {
        name: "li0-comp",
        len: 2,
        apply: li0_comp,
    },
    Rule {
        name: "li1-comp",
        len: 2,
        apply: li1_comp,
    },
    Rule {
        name: "li-bits",
        len: 2,
        apply: li_bits,
    },
    Rule {
        name: "li-mov",
        len: 2,
        apply: li_mov,
    },
    Rule {
        name: "dead",
        len: 1,
        apply: dead,
    },
];

/// A function's instructions with the liveness after each of them ([`liveness`]).
#[derive(Debug)]
pub struct Site<'a> {
    pub insts: &'a [MI],
    pub live: &'a [u32],
}

/// The rewrite rule `r` makes at `site.insts[i..]` given the liveness after each
/// instruction, if it applies there.
// TRLC-LINKS: REQ-TC-104
pub fn try_rule(r: &Rule, site: &Site, i: usize) -> Option<Rewrite> {
    let (insts, live) = (site.insts, site.live);
    if i + r.len > insts.len() {
        return None;
    }
    let w = &insts[i..i + r.len];
    let rw = (r.apply)(w)?;
    if live[i + r.len - 1] & rw.needs_dead(w) != 0 {
        return None;
    }
    if exposed(&rw.to) & !exposed(w) != 0 {
        return None;
    }
    Some(rw)
}

thread_local! {
    pub(crate) static STATS: std::cell::RefCell<BTreeMap<&'static str, u64>> = const {
        std::cell::RefCell::new(BTreeMap::new())
    };
}

/// Rewrite counts per rule applied in this thread so far (for measurement).
// TRLC-LINKS: REQ-TC-104
pub fn stats() -> BTreeMap<&'static str, u64> {
    STATS.with(|s| s.borrow().clone())
}

/// One pass: computes liveness once and rewrites non-overlapping windows from left to
/// right; whether anything changed.
// TRLC-LINKS: REQ-TC-104
fn pass(f: &mut MFunc) -> bool {
    let live = liveness(&f.insts);
    let site = Site {
        insts: &f.insts,
        live: &live,
    };
    let mut out = Vec::with_capacity(f.insts.len());
    let mut i = 0;
    let mut changed = false;
    while i < f.insts.len() {
        let hit = RULES
            .iter()
            .find_map(|r| try_rule(r, &site, i).map(|rw| (r, rw)));
        match hit {
            Some((r, rw)) => {
                STATS.with(|s| *s.borrow_mut().entry(r.name).or_default() += 1);
                out.extend(rw.to);
                i += r.len;
                changed = true;
            }
            None => {
                out.push(f.insts[i].clone());
                i += 1;
            }
        }
    }
    f.insts = out;
    changed
}

/// Applies the rules until none matches (at most eight passes). Each pass computes liveness
/// once and rewrites non-overlapping windows from left to right (sound: see the module
/// comment).
// TRLC-LINKS: REQ-TC-104
pub fn run(f: &mut MFunc) {
    for _ in 0..8 {
        if !pass(f) {
            return;
        }
    }
}
