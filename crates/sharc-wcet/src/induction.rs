// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Bounds of branch-controlled loops from an induction variable.
//!
//! A loop is bounded when one conditional branch that every iteration passes decides on a
//! comparison of a register `r` with a loop-invariant value `c`, and `r` changes in the loop
//! only by one unconditional `r = r + d` (constant `d`) that every iteration passes exactly
//! once. With `r` in `[i0, i1]` at the loop entry and `c` in `[c0, c1]`, the number of
//! header executions follows from the first value that fails the stay condition; the
//! intervals make it hold for every initial value and limit. Anything else (other writes of
//! `r`, conditional increments, possible wrap-around) gives no bound.

use crate::explore::{decode_at, Func, Key};
use crate::state::{FlagSrc, Rhs, State, Tri};
use crate::val::{Val, MAX, MIN};
use crate::wcet::Loop;
use crate::Analyzer;
use sharc_isa::compute::{AluOp, Compute, MulOp, ShiftOp};
use sharc_isa::{Insn, Kind, MoveReg, Op};
use std::collections::BTreeSet;

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Register `r`'s bit if `cond`.
fn bit_if(cond: bool, r: u8) -> u16 {
    if cond {
        1 << r
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
fn mul_writes_rn(op: MulOp) -> bool {
    op.writes_rn() || matches!(op, MulOp::FMul)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Data registers a compute may write.
fn compute_writes(c: Compute) -> u16 {
    match c {
        Compute::Alu { op, rn, .. } => {
            bit_if(!matches!(op, AluOp::Comp | AluOp::CompU | AluOp::FComp), rn)
        }
        Compute::Mul { op, rn, .. } => bit_if(mul_writes_rn(op), rn),
        Compute::Shift { op, rn, .. } => bit_if(op != ShiftOp::Btst, rn),
        Compute::DualAddSub { ra: a, rs: b, .. } | Compute::MulAlu { rm: a, ra: b, .. } => {
            1 << a | 1 << b
        }
        Compute::MrMove { to_mr, dreg, .. } => bit_if(!to_mr, dreg),
        Compute::MulDualAddSub { rm, ra, rs, .. } => 1 << rm | 1 << ra | 1 << rs,
        Compute::Nop | Compute::Invalid(_) => 0,
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
fn op_writes(op: &Op) -> u16 {
    match *op {
        Op::Compute(c) => compute_writes(c),
        Op::Short(s) => compute_writes(s.to_compute()),
        Op::ShiftImm(sharc_isa::compute::ShiftImm::Op { op, rn, .. }) => {
            bit_if(op != ShiftOp::Btst, rn)
        }
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Data registers the loads of an instruction write (S registers: no effect on R).
fn move_writes(insn: &Insn) -> u16 {
    let mut w = 0u16;
    for mv in insn.mv.iter().flatten().filter(|m| !m.write) {
        let MoveReg::Reg(u) = mv.reg else { continue };
        if u.group() != 0 {
            continue;
        }
        w |= 1 << u.index();
        if mv.lw {
            w |= 1 << (u.index() ^ 1);
        }
    }
    w
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
fn kind_writes(insn: &Insn) -> u16 {
    match insn.kind {
        Kind::UregMove { dst, .. } | Kind::LoadImm { dst, .. } if dst.group() == 0 => {
            1 << dst.index()
        }
        Kind::Swap { dreg, .. } => 1 << dreg,
        Kind::Cjump(_) => 1 << 2,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Data registers an instruction may write (syntactically).
pub fn r_writes(insn: &Insn) -> u16 {
    op_writes(&insn.op) | move_writes(insn) | kind_writes(insn)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
fn insn_at(an: &Analyzer, f: &Func, u: usize) -> Option<Insn> {
    f.nodes[u].pc().and_then(|p| decode_at(an, p).ok())
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Dominators within the loop body (header dominates all).
fn dominated_by(f: &Func, l: &Loop, d: usize) -> BTreeSet<usize> {
    if d == l.header {
        return l.body.clone();
    }
    // nodes reachable from the header inside the body without passing d
    let mut seen = BTreeSet::from([l.header]);
    let mut st = vec![l.header];
    while let Some(u) = st.pop() {
        let new: Vec<usize> = f.nodes[u]
            .succs
            .keys()
            .copied()
            .filter(|&v| v != d && v != l.header)
            .filter(|v| l.body.contains(v) && seen.insert(*v))
            .collect();
        st.extend(new);
    }
    l.body
        .iter()
        .copied()
        .filter(|u| !seen.contains(u))
        .collect()
}

/// A conditional branch that may decide the loop: where, its comparison and when the loop
/// continues.
struct Cand {
    x: usize,
    xi: Insn,
    fl: FlagSrc,
    stay_when: bool,
}

impl Cand {
    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// The registers the comparison tests.
    fn regs(&self) -> Vec<u8> {
        std::iter::once(self.fl.x).chain(self.fl.alias).collect()
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// The base relation (0 EQ, 1 LT, 2 LE) and whether the loop continues while it holds.
    fn relation(&self) -> Option<(u8, bool)> {
        let cond = self.xi.cond.0;
        let (code, neg) = if cond >= 16 {
            (cond - 16, true)
        } else {
            (cond, false)
        };
        if self.fl.eq_only && code != 0 {
            return None;
        }
        Some((code, self.stay_when ^ neg))
    }
}

fn trace_candidate(an: &Analyzer, (f, l): (&Func, &Loop), x: usize) {
    if std::env::var_os("SHARC_WCET_DEBUG").is_none() {
        return;
    }
    let st = f.nodes[x].state.as_ref();
    eprintln!(
        "induction: x={:?} flags={:?} stay={:?} hdr={:?}",
        f.nodes[x].key,
        st.and_then(|s| s.flags),
        stay_truth(f, l, x),
        insn_at(an, f, l.header).map(|i| i.op)
    );
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// The branch at `x`, if it is a SISD conditional branch on tracked flags that leaves the
/// loop in one direction and is on every iteration.
fn branch_candidate(an: &Analyzer, (f, l): (&Func, &Loop), x: usize) -> Option<Cand> {
    let xi = insn_at(an, f, x)?;
    if !matches!(xi.kind, Kind::Branch { .. }) || xi.cond.is_true() {
        return None;
    }
    let st = f.nodes[x].state.as_ref()?;
    if st.simd != Tri::No {
        return None;
    }
    trace_candidate(an, (f, l), x);
    let fl = st.flags?;
    let stay_when = stay_truth(f, l, x)?;
    // x must be on every iteration
    let dom = dominated_by(f, l, x);
    if !l.latches.iter().all(|u| dom.contains(u)) {
        return None;
    }
    Some(Cand {
        x,
        xi,
        fl,
        stay_when,
    })
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// `b` replaces the best bound if it is smaller.
fn keep_best(best: &mut Option<(u64, String)>, b: Option<(u64, String)>) {
    let Some(b) = b else { return };
    if best.as_ref().is_none_or(|(c, _)| b.0 < *c) {
        *best = Some(b);
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Header executions per entry, and a description.
pub fn bound(an: &Analyzer, f: &Func, l: &Loop) -> Option<(u64, String)> {
    // calls inside: callee writes are not visible syntactically; allowed only if r is
    // callee-saved: checked per candidate
    let mut best: Option<(u64, String)> = None;
    for &x in &l.body {
        let Some(c) = branch_candidate(an, (f, l), x) else {
            continue;
        };
        for r in c.regs() {
            keep_best(&mut best, try_reg(an, (f, l), (&c, r)));
        }
    }
    best
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// A branch successor in the delay slots of the branch (context `xctx`).
fn in_slot(key: &Key, xctx: &crate::explore::Ctx) -> bool {
    matches!(key, Key::Insn(_, c) if c.delay.is_some() && xctx.delay.is_none())
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Final destinations of a successor (following the delay slots of the branch).
fn final_dests(f: &Func, (s, xctx): (usize, &crate::explore::Ctx)) -> Vec<usize> {
    let mut out = vec![];
    let mut st = vec![(s, 0)];
    while let Some((u, depth)) = st.pop() {
        if in_slot(&f.nodes[u].key, xctx) && depth < 3 {
            st.extend(f.nodes[u].succs.keys().map(|&v| (v, depth + 1)));
        } else {
            out.push(u);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Whether successor `s` leaves the loop (None: it may both leave and stay).
fn leaves_loop(f: &Func, l: &Loop, (s, xctx): (usize, &crate::explore::Ctx)) -> Option<bool> {
    let dests = final_dests(f, (s, xctx));
    let exits = dests.iter().any(|d| !l.body.contains(d));
    let stays = dests.iter().any(|d| l.body.contains(d));
    (!(exits && stays)).then_some(exits)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Whether a successor of the branch at `pc` is its taken side.
fn is_taken(key: &Key, (pc, xctx): (u32, &crate::explore::Ctx)) -> bool {
    match key {
        Key::Insn(p, c) => c.delay.is_some() && xctx.delay.is_none() || *p != pc + 1,
        _ => true,
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Whether the loop continues when the condition of the branch at `x` is true (`Some(true)`)
/// or false; `None` if neither direction leaves the loop.
fn stay_truth(f: &Func, l: &Loop, x: usize) -> Option<bool> {
    let pc = f.nodes[x].pc()?;
    let Key::Insn(_, xctx) = &f.nodes[x].key else {
        return None;
    };
    let mut taken_exit = None;
    let mut fall_exit = None;
    for &s in f.nodes[x].succs.keys() {
        let exits = leaves_loop(f, l, (s, xctx))?;
        if is_taken(&f.nodes[s].key, (pc, xctx)) {
            taken_exit = Some(exits);
        } else {
            fall_exit = Some(exits);
        }
    }
    match (taken_exit, fall_exit) {
        (Some(true), Some(false)) | (Some(true), None) => Some(false),
        (Some(false), Some(true)) | (None, Some(true)) => Some(true),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Register `q` keeps its value in the loop (no write; calls only if it is callee-saved).
fn unchanged(an: &Analyzer, (f, l): (&Func, &Loop), q: u8) -> bool {
    l.body.iter().all(|&u| match &f.nodes[u].key {
        Key::Insn(..) => insn_at(an, f, u).is_some_and(|i| r_writes(&i) >> q & 1 == 0),
        Key::Call(..) => callee_saved(q),
        _ => true,
    })
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// The limit `c` of the comparison: a constant, or a loop-invariant register.
fn limit(
    an: &Analyzer,
    (f, l): (&Func, &Loop),
    (fl, st_x): (FlagSrc, &State),
) -> Option<(i64, i64)> {
    match fl.rhs {
        Rhs::Const(c) => Some((c, c)),
        Rhs::Reg(q) if unchanged(an, (f, l), q) => st_x.r[q as usize].interval(),
        Rhs::Reg(_) => None,
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// The step of `r` at node `u` (None inside: `u` does not write `r`; outer None: a write
/// that is not a constant step).
fn step_at(an: &Analyzer, (f, u): (&Func, usize), r: u8) -> Option<Option<i64>> {
    let ui = insn_at(an, f, u)?;
    if r_writes(&ui) >> r & 1 == 0 {
        return Some(None);
    }
    step_of(&ui, r, f.nodes[u].state.as_ref()?).map(Some)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// The one increment of `r` in the loop: its node and step.
fn increment(an: &Analyzer, (f, l): (&Func, &Loop), r: u8) -> Option<(usize, i64)> {
    let mut inc: Option<(usize, i64)> = None;
    for &u in &l.body {
        let step = match &f.nodes[u].key {
            Key::Insn(..) => step_at(an, (f, u), r)?,
            Key::Call(..) if !callee_saved(r) => return None,
            _ => None,
        };
        let Some(d) = step else { continue };
        if inc.is_some_and(|(v, _)| v != u) {
            return None;
        }
        inc = Some((u, d));
    }
    inc
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// The value of `r` leaving entry node `e` (it may set r: `r = 0x1F` before the loop).
fn exit_value(an: &Analyzer, (f, e): (&Func, usize), r: u8) -> Option<Val> {
    let en = &f.nodes[e];
    let s = en.state.as_ref()?;
    let Some(ei) = insn_at(an, f, e) else {
        return callee_saved(r).then(|| s.r[r as usize]);
    };
    let mut o = s.clone();
    o.exec(&ei, en.pc()?, &an.facts);
    Some(if ei.cond.is_true() {
        o.r[r as usize]
    } else {
        o.r[r as usize].join(s.r[r as usize])
    })
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// The value of `r` on entry to the loop.
fn entry_value(an: &Analyzer, (f, l): (&Func, &Loop), r: u8) -> Option<Val> {
    let mut init: Option<Val> = None;
    for &e in &l.entries {
        let v = exit_value(an, (f, e), r)?;
        init = Some(init.map_or(v, |i| i.join(v)));
    }
    init
}

/// An induction: `r` in `i0..=i1` on entry, tested `off` after the step `d`, limit in
/// `c0..=c1`.
struct Ind {
    i0: i64,
    i1: i64,
    off: i64,
    d: i64,
    c0: i64,
    c1: i64,
}

impl Ind {
    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// Header executions for the base relation `code` continuing while it is `truth`; value
    /// tested at header execution k (1-based): init + (k-1) d + off.
    fn count(&self, code: u8, truth: bool) -> Option<u64> {
        if code == 0 {
            self.not_equal(truth)
        } else {
            self.ordered(code, truth)
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    fn ordered(&self, code: u8, truth: bool) -> Option<u64> {
        let Ind {
            i0,
            i1,
            off,
            d,
            c0,
            c1,
        } = *self;
        match (code, truth, d > 0) {
            // continue while x < c, rising: exit when x >= c
            (1, true, true) => steps_up(i0 + off, c1, d),
            // continue while x <= c, rising
            (2, true, true) => steps_up(i0 + off, c1 + 1, d),
            // continue while x >= c (not LT), falling: exit when x < c
            (1, false, false) => steps_up(-(i1 + off), -c0 + 1, -d),
            // continue while x > c (not LE), falling
            (2, false, false) => steps_up(-(i1 + off), -c0, -d),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// Continue while x != c: exactly hits c only for |d| = 1 and the right side.
    fn not_equal(&self, truth: bool) -> Option<u64> {
        let Ind {
            i0,
            i1,
            off,
            d,
            c0,
            c1,
        } = *self;
        if truth {
            return None;
        }
        let up = d == 1 && i1 + off <= c0;
        let down = d == -1 && i0 + off >= c1;
        if up {
            steps_up(i0 + off, c1, 1)
        } else if down {
            steps_up(-(i1 + off), -c0, 1)
        } else {
            None
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111
    /// The value may wrap around before the exit after `n` header executions.
    fn wraps(&self, n: u64) -> bool {
        let last = (self.i0.min(self.i1) + self.off).abs() + (n as i64 + 1) * self.d.abs();
        last > MAX || -last < MIN
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// The induction of `r` for the branch candidate `c`: a loop-invariant limit, one
/// unconditional constant step on every iteration (not in an inner cycle), a known entry
/// value.
fn induction(an: &Analyzer, (f, l): (&Func, &Loop), (c, r): (&Cand, u8)) -> Option<Ind> {
    let st_x = f.nodes[c.x].state.as_ref()?;
    // the limit
    let (c0, c1) = limit(an, (f, l), (c.fl, st_x))?;
    // the increment
    let (iu, d) = increment(an, (f, l), r)?;
    if d == 0 {
        return None;
    }
    let idom = dominated_by(f, l, iu);
    if !l.latches.iter().all(|u| idom.contains(u)) {
        return None;
    }
    // the increment is not inside an inner cycle: every path from it back to itself passes
    // the header (it is in this loop's own level if no other latch-free cycle contains it)
    if reaches_without_header(f, l, iu) {
        return None;
    }
    // the value tested is the new one when the branch follows the increment (also when the
    // flags come from the increment itself: `r = r - 1` then the branch)
    let after = iu != c.x && idom.contains(&c.x);
    let (i0, i1) = entry_value(an, (f, l), r)?.interval()?;
    Some(Ind {
        i0,
        i1,
        off: if after { d } else { 0 },
        d,
        c0,
        c1,
    })
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
fn try_reg(an: &Analyzer, (f, l): (&Func, &Loop), (c, r): (&Cand, u8)) -> Option<(u64, String)> {
    let ind = induction(an, (f, l), (c, r))?;
    let Ind {
        i0, i1, d, c0, c1, ..
    } = ind;
    if c.fl.unsigned && (i0 < 0 || c0 < 0) {
        return None;
    }
    if r != c.fl.x && c.fl.alias != Some(r) {
        return None;
    }
    // relation from the branch condition and the stay direction: x REL c continues
    let (code, truth) = c.relation()?;
    let n = ind.count(code, truth)?;
    // no wrap-around before the exit
    if ind.wraps(n) {
        return None;
    }
    Some((
        n,
        format!(
            "induction R{r} from {i0}..={i1} step {d} to {c0}..={c1} at {}",
            an.im.name(f.nodes[c.x].pc().unwrap_or(0))
        ),
    ))
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Header executions while `v = start + (k-1) d < limit` holds, plus the failing one.
fn steps_up(start: i64, limit: i64, d: i64) -> Option<u64> {
    if d <= 0 {
        return None;
    }
    if start >= limit {
        return Some(1);
    }
    Some(((limit - start + d - 1) / d) as u64 + 1)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
fn callee_saved(r: u8) -> bool {
    matches!(r, 3 | 5 | 6 | 7 | 9 | 10 | 11 | 13 | 14 | 15)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// `r = r + d` with constant `d` (unconditional, no other write of r).
fn step_of(insn: &Insn, r: u8, s: &State) -> Option<i64> {
    if !insn.cond.is_true() {
        return None;
    }
    // only the compute may write r
    let mut probe = *insn;
    probe.op = Op::None;
    if r_writes(&probe) >> r & 1 != 0 {
        return None;
    }
    let c = match insn.op {
        Op::Compute(c) => c,
        Op::Short(sc) => sc.to_compute(),
        _ => return None,
    };
    compute_step(c, r, s)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
fn compute_step(c: Compute, r: u8, s: &State) -> Option<i64> {
    match c {
        Compute::Alu { op, rn, rx, ry } if rn == r && rx == r => alu_step(op, (r, ry), s),
        Compute::Alu {
            op: AluOp::Add,
            rn,
            rx,
            ry,
        } if rn == r && ry == r && rx != r => s.r[rx as usize].konst(),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// `r = r op ry` as a step.
fn alu_step(op: AluOp, (r, ry): (u8, u8), s: &State) -> Option<i64> {
    match op {
        AluOp::Inc => Some(1),
        AluOp::Dec => Some(-1),
        AluOp::Add if ry != r => s.r[ry as usize].konst(),
        AluOp::Sub if ry != r => s.r[ry as usize].konst().map(|v| -v),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Whether `u` lies on a cycle inside the loop that avoids the header (an inner loop).
fn reaches_without_header(f: &Func, l: &Loop, u: usize) -> bool {
    let mut seen = BTreeSet::new();
    let mut st: Vec<usize> = f.nodes[u].succs.keys().copied().collect();
    if u == l.header {
        return false;
    }
    while let Some(v) = st.pop() {
        if v == l.header {
            continue;
        }
        if v == u {
            return true;
        }
        if !l.body.contains(&v) || !seen.insert(v) {
            continue;
        }
        st.extend(f.nodes[v].succs.keys().copied());
    }
    false
}
