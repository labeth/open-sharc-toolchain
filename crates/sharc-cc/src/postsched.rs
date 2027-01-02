// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! Bundling list scheduler of allocated straight-line code for SHARC+ (`-mcpu=adsp-2156x`).
//!
//! [`crate::listsched`] orders straight-line code before allocation; the passes after it
//! (spills, frame code, peepholes, packing) put back-to-back dependences into that order: the
//! packer merges an operation with the independent one that filled the stall cycle of its
//! predecessor, so the consumer moves up next to its producer. This pass runs on the finished
//! order of each straight-line run (bundles flattened into their parts) and builds it again
//! cycle by cycle: at each cycle the ready parts (every predecessor placed and its latency
//! from the shared timing model covered) join one instruction in critical-path order as long
//! as the instruction stays encodable (bundle::realize: one computation or a multiplier/ALU
//! pair whose registers fit, plus moves). No NOP is inserted (the SHARC+ interlocks).
//!
//! A run keeps its new order only when the timing model counts fewer cycles for it (for a
//! hardware loop body: two passes, so the latencies into the next iteration count), and a
//! loop body keeps its length when it is short (exit flushes of short loops, PRM table 4-41).
//! The ADSP-2146x is untouched (its output is held byte-identical by the golden guard).

use crate::mir::{Addr, MFunc, Reg, MI};
use crate::peep::Objs;
use crate::spillhome::ExclusiveIndex;
use memo::Asked;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

mod deps;
pub(crate) mod memo;
mod rename;
mod webs;

/// Loop bodies shorter than this keep their instruction count (PRM 4-37: an F1-active
/// loop whose unrolled length is below eleven instructions runs E2-active).
const SHORT_BODY: usize = 12;

/// Maximum post-allocation MF rename+bundle rounds per straight-line run.
const RENAME_ROUNDS: usize = 2;

// TRLC-LINKS: REQ-TC-500
/// Whether `SHARC_CC_POSTSCHED=0` disables post-allocation scheduling (measurements).
fn postsched_off() -> bool {
    static OFF: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *OFF.get_or_init(|| std::env::var("SHARC_CC_POSTSCHED").as_deref() == Ok("0"))
}

// TRLC-LINKS: REQ-TC-500
/// Whether the SHARC+ latency-hiding post-scheduler runs: on SHARC+, unless
/// `SHARC_CC_POSTSCHED=0` (measurements).
pub fn enabled() -> bool {
    crate::target::cpu().has_dp() && !postsched_off()
}

// TRLC-LINKS: REQ-TC-500
/// The straight-line runs this thread has scheduled afresh: a count of the work of a
/// compile that does not depend on the computer.
pub fn runs_scheduled() -> u64 {
    memo::FRESH.with(|n| n.get())
}

/// Function-wide alias, liveness, allowed-register, and SIMD facts computed once before scheduling.
struct RunFacts {
    objs: Vec<Objs>,
    private: bool,
    excl: ExclusiveIndex,
    simd: Vec<bool>,
    live_out: Vec<rename::Live>,
    allowed_r: u16,
}

impl RunFacts {
    // TRLC-LINKS: REQ-TC-500
    /// The facts of `mf` as it is now.
    fn of(mf: &MFunc) -> RunFacts {
        let simd = simd_flags(mf);
        let live_out = rename::live_out_table(mf, &simd);
        RunFacts {
            objs: crate::peep::pointer_objects(mf),
            private: crate::slotfill::frame_private(mf),
            excl: ExclusiveIndex::of(mf),
            simd,
            live_out,
            allowed_r: rename::allowed_r_mask(mf),
        }
    }
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-503, REQ-TC-517, REQ-TC-605, REQ-TC-606, REQ-TC-640
/// Schedules straight-line runs of the allocated function `mf` (full latency-hiding and
/// post-RA MF pairing on SHARC+; post-RA MF pairing and SIMD bundling on ADSP-2146x).
pub fn run(mf: &mut MFunc) {
    if postsched_off() {
        return;
    }
    let sharc_plus = crate::target::cpu().has_dp();
    let check_pm = !sharc_plus && mf.insts.iter().any(crate::is_pm_access);
    let orig = check_pm.then(|| (crate::ordered_cost(mf), mf.insts.clone()));
    let facts = RunFacts::of(mf);
    let around = memo::surroundings(mf);
    let number = memo::number_of(&around);
    // From the last run back, so the facts keep their indices.
    for (k, n) in runs(mf).into_iter().rev() {
        let asked = asked(mf, (k, n), (&facts, number));
        let new = memo::remembered(asked, |a| reschedule(&around, a));
        mf.insts.splice(k..k + n, new);
    }
    maybe_revert_pm(mf, orig);
}

// TRLC-LINKS: REQ-TC-640
/// On ADSP-2146x functions with PM accesses, re-balances PM cache or restores the original
/// instructions if post-scheduling raised `ordered_cost`.
fn maybe_revert_pm(mf: &mut MFunc, orig: Option<(u64, Vec<MI>)>) {
    let Some((orig_cost, orig_insts)) = orig else {
        return;
    };
    if mf.insts == orig_insts || crate::ordered_cost(mf) <= orig_cost {
        return;
    }
    crate::slotfill::balance_pm_cache(mf);
    if crate::ordered_cost(mf) > orig_cost {
        mf.insts = orig_insts;
    }
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-641
/// Function-wide conservative `R0..R15` live-out bitmask per instruction and mask of
/// `R0..R15` already written by `mf` (shared with `crate::slotfill`).
pub(crate) fn live_out_and_allowed(mf: &MFunc) -> (Vec<u16>, u16) {
    let simd = simd_flags(mf);
    let live = rename::live_out_table(mf, &simd)
        .into_iter()
        .map(|l| l.r)
        .collect();
    (live, rename::allowed_r_mask(mf))
}

// TRLC-LINKS: REQ-TC-500
/// Per instruction: whether it executes inside a `SimdOn..SimdOff` region.
fn simd_flags(mf: &MFunc) -> Vec<bool> {
    let mut on = false;
    mf.insts
        .iter()
        .map(|mi| {
            match mi {
                MI::SimdOn(..) => on = true,
                MI::SimdOff(_) => on = false,
                _ => {}
            }
            on
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-500
/// The straight-line runs of at least two instructions: (start, length).
fn runs(mf: &MFunc) -> Vec<(usize, usize)> {
    let mut v = Vec::new();
    let mut k = 0;
    while k < mf.insts.len() {
        let n = mf.insts[k..].iter().take_while(|mi| run_member(mi)).count();
        if n >= 2 {
            v.push((k, n));
        }
        k += n.max(1);
    }
    v
}

// TRLC-LINKS: REQ-TC-500
/// An instruction a run may hold: a simple operation (crate::sched::straight_op) or a
/// bundle of them.
fn run_member(mi: &MI) -> bool {
    let free = |p: &MI| crate::sched::straight_op(p) && !frame_link(p);
    match mi {
        MI::Multi(parts) => parts.iter().all(free),
        mi => free(mi),
    }
}

// TRLC-LINKS: REQ-TC-500
/// Whether `mi` writes the frame or stack pointer (I6, I7) or copies one as a value: the
/// linkage sequences keep their order (docs/abi.md), only accesses through them move.
fn frame_link(mi: &MI) -> bool {
    let fp = |r: &Reg| matches!(r, Reg::I(6 | 7));
    let (defs, _) = mi.defs_uses();
    defs.iter().any(fp) || matches!(mi, MI::Mov(_, _, s) if fp(s))
}

// TRLC-LINKS: REQ-TC-500
/// The parts of the instructions `insts`, in order.
fn flatten(insts: &[MI]) -> Vec<MI> {
    insts
        .iter()
        .flat_map(|mi| match mi {
            MI::Multi(p) => p.clone(),
            mi => vec![mi.clone()],
        })
        .collect()
}

/// Where a run sits: inside a hardware loop body (from the DO to its end) or not.
struct Place {
    /// The run is the whole body of a hardware loop.
    body: bool,
    /// Instructions of the enclosing loop body, if any.
    body_len: Option<usize>,
}

// TRLC-LINKS: REQ-TC-500
/// The position facts of the run `insts[k..k + n]`.
fn place(mf: &MFunc, k: usize, n: usize) -> Place {
    let before = mf.insts[..k].iter().rev().find(|m| !is_marker(m));
    let after = mf.insts[k + n..].iter().find(|m| !is_marker(m));
    let body = matches!(before, Some(MI::Do(..))) && matches!(after, Some(MI::LoopEnd(_)));
    Place {
        body,
        body_len: enclosing_body_len(mf, k),
    }
}

// TRLC-LINKS: REQ-TC-500
/// The instruction count of the innermost DO loop body around `k`, if any.
fn enclosing_body_len(mf: &MFunc, k: usize) -> Option<usize> {
    let d = mf.insts[..k]
        .iter()
        .rposition(|m| matches!(m, MI::Do(..)))?;
    let MI::Do(_, end) = mf.insts[d] else {
        return None;
    };
    let e = d + mf.insts[d..].iter().position(|m| *m == MI::LoopEnd(end))?;
    (e > k).then(|| mf.insts[d + 1..e].iter().filter(|m| !is_marker(m)).count())
}

/// What a run is scheduled against: the function, pointer objects, frame privacy,
/// exclusive home words, and whether the run is inside a SIMD region.
pub(crate) struct Cx<'a> {
    pub mf: &'a MFunc,
    pub objs: &'a Objs,
    pub private: bool,
    pub excl: BTreeMap<(Reg, i32), bool>,
    pub simd: bool,
}

// TRLC-LINKS: REQ-TC-500
/// Pseudo instructions that issue nothing.
fn is_marker(m: &MI) -> bool {
    matches!(m, MI::Label(_) | MI::Loc(..) | MI::Use(_) | MI::Def(_))
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-503, REQ-TC-517, REQ-TC-640
/// The run `insts[k..k + n]` with everything its schedule depends on; `number` stands for
/// the function around it ([`memo`]).
fn asked(mf: &MFunc, (k, n): (usize, usize), (facts, number): (&RunFacts, usize)) -> Asked {
    let run = mf.insts[k..k + n].to_vec();
    let at = place(mf, k, n);
    let simd = facts.simd[k];
    let objs = stable_objects(&flatten(&run), &facts.objs[k]);
    let excl = if simd {
        BTreeMap::new()
    } else {
        facts.excl.at(k)
    };
    Asked {
        around: number,
        run,
        objs,
        excl,
        private: facts.private,
        simd,
        short: at.body_len.is_some_and(|l| l < SHORT_BODY),
        reps: if at.body { 2 } else { 1 },
        live_out: facts.live_out[k + n - 1],
        allowed_r: facts.allowed_r,
    }
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-503, REQ-TC-517, REQ-TC-640
/// The run `a` scheduled, or as it was when that is not estimated faster. `mf` is the
/// function without its instructions ([`memo::surroundings`]).
fn reschedule(mf: &MFunc, a: &Asked) -> Vec<MI> {
    let old = a.run.clone();
    let flat = flatten(&old);
    let (simd, short, reps) = (a.simd, a.short, a.reps);
    let cx = Cx {
        mf,
        objs: &a.objs,
        private: a.private,
        excl: a.excl.clone(),
        simd,
    };
    let old_cyc = cycles(&cx, &old, reps);
    let (mut best, mut best_cyc) =
        pick_faster((old, old_cyc), (&cx, bundles(&cx, &flat)), (short, reps));
    let (mut unbroken, locked, _) = rename::flatten_with_mf_locks(&best);
    let locked_defs = rename::existing_mf_defs(&unbroken, &locked, simd);
    if webs::break_anti_deps(&mut unbroken, &locked_defs, (simd, a.live_out, a.allowed_r)) {
        let cand = bundles(&cx, &unbroken);
        (best, best_cyc) = pick_faster((best, best_cyc), (&cx, cand), (short, reps));
    }
    best = rename_rounds(
        (best, best_cyc),
        (&cx, (a.live_out, a.allowed_r)),
        (short, reps),
    );
    if crate::target::five_stage() && !short && !simd {
        pair_sums(mf, &mut best);
        separate_fixed_compare(mf, &mut best);
    }
    best
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-503, REQ-TC-517, REQ-TC-640
/// `best` with its registers renamed for multifunction instructions, for as long as that is
/// estimated faster.
fn rename_rounds(
    (mut best, mut best_cyc): (Vec<MI>, i32),
    (cx, regs): (&Cx, (rename::Live, u16)),
    rule: (bool, usize),
) -> Vec<MI> {
    for _ in 0..RENAME_ROUNDS {
        let Some(renamed) = rename::rename_for_mf(cx, &best, regs) else {
            break;
        };
        let prev = (best_cyc, best.len());
        let cand = bundles(cx, &renamed);
        (best, best_cyc) = pick_faster((best, best_cyc), (cx, cand), rule);
        if (best_cyc, best.len()) == prev {
            break;
        }
    }
    best
}

// TRLC-LINKS: REQ-TC-500
/// Avoid a fixed-point operand immediately after FMUL (PGR 4-118).
/// Move only the compare, leaving the memory operations in order. A parallel
/// load still lets the compare read the old value of its destination.
fn separate_fixed_compare(mf: &MFunc, ops: &mut [MI]) {
    use crate::mir::{Comp, Op2, Reg::R};
    for i in 1..ops.len().saturating_sub(1) {
        let [MI::Comp(None, Comp::Op2(Op2::FMul, ..)), MI::Multi(parts), load @ MI::Ld(R(_), _, Addr::Off(..))] =
            &ops[i - 1..=i + 1]
        else {
            continue;
        };
        let (store, cmp) = match parts.as_slice() {
            [store @ MI::St(R(_), _, Addr::Off(..)), cmp]
            | [cmp, store @ MI::St(R(_), _, Addr::Off(..))] => (store, cmp),
            _ => continue,
        };
        if !matches!(
            cmp,
            MI::Comp(None, Comp::CompU(R(_), R(_)) | Comp::Comp(R(_), R(_)))
        ) {
            continue;
        }
        if let Some(next) = crate::bundle::realize(mf, &[cmp.clone(), load.clone()]) {
            ops[i] = store.clone();
            ops[i + 1] = MI::Multi(next);
        }
    }
}

// TRLC-LINKS: REQ-TC-242, REQ-TC-500
/// Dual add/sub ORs the ALU flags (PGR 3-33). Require the next instruction
/// to overwrite them unconditionally. Preserve floating operand order and
/// reject a sum that would feed the subtraction in the sequential version.
fn pair_sums(mf: &MFunc, ops: &mut Vec<MI>) {
    use crate::mir::{
        Comp::Op2 as Bin,
        Op2::{FAdd, FSub},
    };
    let mut i = 0;
    while i + 2 < ops.len() {
        let dual = matches!(&ops[i..i+3], [
            MI::Comp(None, Bin(FAdd, d, x, y)),
            MI::Comp(None, Bin(FSub, _, a, b)),
            MI::Comp(None, Bin(FAdd | FSub, ..)),
        ] if x == a && y == b && d != x && d != y);
        let parts = dual.then(|| crate::bundle::realize(mf, &ops[i..i + 2]));
        if let Some(parts) = parts.flatten() {
            ops[i] = MI::Multi(parts);
            ops.remove(i + 1);
        }
        i += 1;
    }
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-502
/// Keeps `cand` over `best` when it respects the short-loop length rule and reduces cycles
/// (or matches cycles with fewer instructions).
fn pick_faster(
    (best, best_cyc): (Vec<MI>, i32),
    (cx, cand): (&Cx, Vec<MI>),
    (short, reps): (bool, usize),
) -> (Vec<MI>, i32) {
    if short && cand.len() != best.len() {
        return (best, best_cyc);
    }
    let cand_cyc = cycles(cx, &cand, reps);
    if cand_cyc < best_cyc || (cand_cyc == best_cyc && cand.len() < best.len()) {
        (cand, cand_cyc)
    } else {
        (best, best_cyc)
    }
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-556
/// Issue cycles of `insts` repeated `reps` times under the timing model: each instruction
/// issues one cycle after the previous one, or later when an operand's latency is not covered.
pub(crate) fn cycles(cx: &Cx, insts: &[MI], reps: usize) -> i32 {
    let seq: Vec<MI> = (0..reps).flat_map(|_| insts.iter().cloned()).collect();
    let into = deps::waits(cx, &seq).unwrap_or_else(|| waits(cx, &seq));
    last_issue(&into)
}

// TRLC-LINKS: REQ-TC-500
/// The issue cycles of instructions that wait for `into` (per instruction: earlier
/// instruction, latency), one cycle after the previous one at the earliest.
fn last_issue(into: &[Vec<(usize, i32)>]) -> i32 {
    let mut issue = vec![0i32; into.len()];
    for b in 0..into.len() {
        let prev = if b == 0 { 0 } else { issue[b - 1] + 1 };
        let wait = into[b].iter().map(|&(f, lat)| issue[f] + lat).max();
        issue[b] = wait.map_or(prev, |w| w.max(prev));
    }
    issue.last().map_or(0, |i| i + 1)
}

// TRLC-LINKS: REQ-TC-500
/// Per instruction of `seq`: the earlier instructions it depends on, with the latency (every
/// pair; deps::waits gives the same cycles from the few that can stall).
fn waits(cx: &Cx, seq: &[MI]) -> Vec<Vec<(usize, i32)>> {
    let owner: Vec<usize> = seq
        .iter()
        .enumerate()
        .flat_map(|(b, mi)| std::iter::repeat_n(b, part_count(mi)))
        .collect();
    let mut into: Vec<Vec<(usize, i32)>> = vec![Vec::new(); seq.len()];
    let cross = fallback_deps(cx, &flatten(seq))
        .into_iter()
        .filter(|d| owner[d.0] != owner[d.1]);
    for (f, t, lat) in cross {
        into[owner[t]].push((owner[f], lat));
    }
    into
}

// TRLC-LINKS: REQ-TC-503, REQ-TC-640
/// Fallback pairwise dependences when `deps::graph` returns `None` (rebased virtual accesses).
fn fallback_deps(cx: &Cx, ops: &[MI]) -> Vec<(usize, usize, i32)> {
    let mut v = crate::sched::straight_deps(cx.mf, (ops, cx.simd));
    v.retain(|&(f, t, _)| !apart(&ops[f], &ops[t], cx.objs));
    if !crate::target::cpu().has_dp() {
        deps::extend_flag_order(ops, &mut v);
    }
    v
}

// TRLC-LINKS: REQ-TC-503
/// Whether `x` and `y` are memory accesses with no register in common, one to the frame and
/// the other into a known global.
fn apart(x: &MI, y: &MI, objs: &Objs) -> bool {
    let (Some(a), Some(b)) = (access(x), access(y)) else {
        return false;
    };
    let global = |a: &Addr| crate::peep::object_of(a, objs).is_some();
    let one_way = |p: &Addr, q: &Addr| frame(p) && global(q);
    let split = one_way(a, b) || one_way(b, a);
    split && !share_registers(x, y)
}

// TRLC-LINKS: REQ-TC-503
/// Whether one of `x`, `y` writes a register the other reads or writes.
fn share_registers(x: &MI, y: &MI) -> bool {
    let (dx, ux) = x.defs_uses();
    let (dy, uy) = y.defs_uses();
    let hit = |d: &[Reg], o: &[Reg]| d.iter().any(|r| o.contains(r));
    hit(&dx, &uy) || hit(&dx, &dy) || hit(&dy, &ux)
}

// TRLC-LINKS: REQ-TC-503
/// The address of a plain load or store.
fn access(mi: &MI) -> Option<&Addr> {
    match mi {
        MI::Ld(_, _, a) | MI::St(_, _, a) => Some(a),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-503
/// An address through the frame or stack pointer.
fn frame(a: &Addr) -> bool {
    matches!(a, Addr::Off(r, _) | Addr::Post(r, _) | Addr::PostImm(r, _) | Addr::PreM(r, _) if matches!(r, Reg::I(6 | 7)))
}

// TRLC-LINKS: REQ-TC-503
/// The facts of `objs` (at the run's start) that hold through the run `ops`: a register the
/// run writes other than as the base of its own post-modify access is dropped.
fn stable_objects(ops: &[MI], objs: &Objs) -> Objs {
    let mut out = objs.clone();
    for mi in ops {
        for d in mi.defs_uses().0.iter().filter(|d| !post_base(mi, d)) {
            out.remove(d);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-503
/// Whether `r` is the base `mi` post-modifies in its own access.
fn post_base(mi: &MI, r: &Reg) -> bool {
    matches!(access(mi), Some(Addr::Post(b, _) | Addr::PostImm(b, _)) if b == r)
}

// TRLC-LINKS: REQ-TC-500
/// Parts of an instruction.
fn part_count(mi: &MI) -> usize {
    match mi {
        MI::Multi(p) => p.len(),
        _ => 1,
    }
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-556
/// The parts `ops` (a straight-line run in a valid order) scheduled into instructions (on the
/// dependences deps::graph keeps; the same schedule as on all of them).
pub(crate) fn bundles(cx: &Cx, ops: &[MI]) -> Vec<MI> {
    let deps = deps::graph(cx, ops).unwrap_or_else(|| fallback_deps(cx, ops));
    bundles_on(cx.mf, ops, &deps)
}

// TRLC-LINKS: REQ-TC-500
/// The parts `ops` scheduled into instructions on the dependences `deps`.
fn bundles_on(mf: &MFunc, ops: &[MI], deps: &[(usize, usize, i32)]) -> Vec<MI> {
    let g = Graph::new(ops.len(), deps);
    let mut st = State::new(&g);
    let mut out = Vec::new();
    while let Some(group) = st.next_group(mf, ops, &g) {
        out.push(emit(mf, ops, group));
    }
    out
}

// TRLC-LINKS: REQ-TC-500
/// The instruction of the parts `group` (indices into `ops`), listed in their old order (a
/// valid sequential reading).
fn emit(mf: &MFunc, ops: &[MI], mut group: Vec<usize>) -> MI {
    group.sort_unstable();
    let parts: Vec<MI> = group.iter().map(|&i| ops[i].clone()).collect();
    match parts.as_slice() {
        [one] => one.clone(),
        _ => MI::Multi(crate::bundle::realize(mf, &parts).unwrap_or(parts)),
    }
}

/// The dependences of a run as adjacency lists, with each part's latency-weighted path to
/// the end of the run (its priority).
struct Graph {
    succ: Vec<Vec<(usize, i32)>>,
    npred: Vec<usize>,
    prio: Vec<i32>,
}

impl Graph {
    // TRLC-LINKS: REQ-TC-500
    /// The graph of `n` parts and the edges (from, to, latency), from before to.
    fn new(n: usize, deps: &[(usize, usize, i32)]) -> Graph {
        let mut succ = vec![Vec::new(); n];
        let mut npred = vec![0; n];
        for &(f, t, lat) in deps {
            succ[f].push((t, lat));
            npred[t] += 1;
        }
        let mut prio = vec![1i32; n];
        for k in (0..n).rev() {
            let path = succ[k]
                .iter()
                .map(|&(t, lat): &(usize, i32)| lat.max(1) + prio[t]);
            prio[k] = path.max().unwrap_or(1);
        }
        Graph { succ, npred, prio }
    }
}

/// The scheduler's progress: unplaced predecessors per part, the cycle from which each
/// part's operands are ready, future-ready parts (`waiting`, by ready cycle) and currently
/// ready parts (`avail`, strictly by `-priority`, then program order), and the current cycle.
struct State {
    left: Vec<usize>,
    ready: Vec<i32>,
    waiting: BinaryHeap<Reverse<(i32, i32, usize)>>,
    avail: BinaryHeap<Reverse<(i32, usize)>>,
    cycle: i32,
}

impl State {
    // TRLC-LINKS: REQ-TC-500
    /// Nothing placed: the parts without predecessors are ready at cycle 0.
    fn new(g: &Graph) -> State {
        let n = g.npred.len();
        let waiting = (0..n)
            .filter(|&k| g.npred[k] == 0)
            .map(|k| Reverse((0, -g.prio[k], k)))
            .collect();
        State {
            left: g.npred.clone(),
            ready: vec![0; n],
            waiting,
            avail: BinaryHeap::new(),
            cycle: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-500
    /// Moves every part whose ready cycle has arrived into `avail`.
    fn drain(&mut self) {
        while let Some(&Reverse((r, p, k))) = self.waiting.peek() {
            if r > self.cycle {
                break;
            }
            self.waiting.pop();
            self.avail.push(Reverse((p, k)));
        }
    }

    // TRLC-LINKS: REQ-TC-500
    /// The parts of the next instruction (`None` when every part is placed): advances to the
    /// earliest ready part when none is available yet, then adds available parts strictly in
    /// critical-path priority order while the bundle stays encodable. Latency-0 successors
    /// released immediately may join the same instruction.
    fn next_group(&mut self, mf: &MFunc, ops: &[MI], g: &Graph) -> Option<Vec<usize>> {
        self.drain();
        if self.avail.is_empty() {
            let first = self.waiting.peek()?.0 .0;
            self.cycle = self.cycle.max(first);
            self.drain();
        }
        let mut group: Vec<usize> = Vec::new();
        let mut skipped = Vec::new();
        while let Some(Reverse((p, k))) = self.avail.pop() {
            if fits(mf, ops, (&group, k)) {
                group.push(k);
                self.place(g, k);
            } else {
                skipped.push(Reverse((p, k)));
            }
        }
        self.avail.extend(skipped);
        self.cycle += 1;
        Some(group)
    }

    // TRLC-LINKS: REQ-TC-500
    /// Places `k` at the current cycle and releases the successors it was the last unplaced
    /// predecessor of.
    fn place(&mut self, g: &Graph, k: usize) {
        for &(t, lat) in &g.succ[k] {
            self.ready[t] = self.ready[t].max(self.cycle + lat);
            self.left[t] -= 1;
            if self.left[t] == 0 {
                self.release(t, g.prio[t]);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-500
    /// Enqueues newly unblocked part `t` into `avail` (if ready now) or `waiting`.
    fn release(&mut self, t: usize, prio: i32) {
        if self.ready[t] <= self.cycle {
            self.avail.push(Reverse((-prio, t)));
        } else {
            self.waiting.push(Reverse((self.ready[t], -prio, t)));
        }
    }
}

// TRLC-LINKS: REQ-TC-500
/// Whether part `k` may join the instruction of the parts `group`.
fn fits(mf: &MFunc, ops: &[MI], (group, k): (&[usize], usize)) -> bool {
    if group.is_empty() {
        return true;
    }
    let mut idx: Vec<usize> = group.iter().copied().chain([k]).collect();
    idx.sort_unstable();
    let parts: Vec<MI> = idx.iter().map(|&i| ops[i].clone()).collect();
    !crate::bundle::has_dual(&parts) && crate::bundle::realize(mf, &parts).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Comp, Op2};

    // TRLC-LINKS: REQ-TC-517, REQ-TC-1630
    /// What is asked for a run holds the exclusive words of a base that the run reaches only
    /// through an index window: the scheduler looks the word up under the base's name.
    #[test]
    fn a_run_is_asked_for_with_the_words_behind_its_windows() {
        let word = |n| MI::Ld(f(n), false, Addr::Off(Reg::I(10), i32::from(n)));
        let mut mf = MFunc {
            insts: vec![MI::Mov(None, Reg::I(8), f(4)), word(1), word(2)],
            ..MFunc::default()
        };
        mf.windows.push((Reg::I(10), Reg::I(8), 2));
        mf.exclusive.push(crate::spillhome::Exclusive {
            scope: None,
            base: Reg::I(8),
            off: 3,
            loads: true,
        });
        let asked = asked(&mf, (1, 2), (&RunFacts::of(&mf), 0));
        assert_eq!(asked.excl.get(&(Reg::I(8), 3)), Some(&true));
    }

    // TRLC-LINKS: REQ-TC-500
    fn f(n: u8) -> Reg {
        Reg::R(n)
    }
    // TRLC-LINKS: REQ-TC-500
    fn fadd(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FAdd, f(d), f(a), f(b)))
    }
    // TRLC-LINKS: REQ-TC-500
    fn fmul(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FMul, f(d), f(a), f(b)))
    }
    // TRLC-LINKS: REQ-TC-500
    fn empty_cx<'a>(mf: &'a MFunc, objs: &'a Objs) -> Cx<'a> {
        Cx {
            mf,
            objs,
            private: false,
            excl: BTreeMap::new(),
            simd: false,
        }
    }

    // TRLC-LINKS: REQ-TC-500
    /// Two dependent chains interleave on SHARC+: no result is read in the next cycle.
    #[test]
    fn chains_interleave() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            let mf = MFunc::default();
            let ops = [
                fadd(8, 9, 10),
                fadd(8, 8, 11),
                fadd(12, 13, 14),
                fadd(12, 12, 15),
            ];
            let objs = Objs::new();
            let cx = empty_cx(&mf, &objs);
            let got = bundles(&cx, &ops);
            assert_eq!(
                got,
                vec![
                    ops[0].clone(),
                    ops[2].clone(),
                    ops[1].clone(),
                    ops[3].clone()
                ]
            );
            assert!(cycles(&cx, &got, 1) < cycles(&cx, &ops, 1));
        });
    }

    // TRLC-LINKS: REQ-TC-242, REQ-TC-500
    #[test]
    fn dual_sum_requires_original_inputs_and_dead_flags() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2137x, || {
            let mf = MFunc::default();
            let sub = MI::Comp(None, Comp::Op2(Op2::FSub, f(1), f(1), f(2)));
            let sum = fadd(3, 1, 2);
            let next = fadd(4, 3, 1);
            let mut ops = vec![sum.clone(), sub.clone(), next.clone()];
            pair_sums(&mf, &mut ops);
            assert_eq!(
                ops,
                vec![MI::Multi(vec![sum.clone(), sub.clone()]), next.clone()]
            );
            for mut ops in [
                vec![sum.clone(), sub.clone(), fmul(4, 3, 1)],
                vec![fadd(2, 1, 2), sub.clone(), next.clone()],
                vec![fadd(3, 2, 1), sub.clone(), next.clone()],
                vec![sum, sub],
            ] {
                let before = ops.clone();
                pair_sums(&mf, &mut ops);
                assert_eq!(ops, before);
            }
        });
    }

    // TRLC-LINKS: REQ-TC-500
    #[test]
    fn compare_moves_off_store_without_reordering_memory() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2137x, || {
            let mul = fmul(0, 3, 0);
            let store = MI::St(f(0), false, Addr::Off(Reg::I(2), 4));
            let cmp = MI::Comp(None, Comp::CompU(f(2), f(6)));
            let load = MI::Ld(f(2), false, Addr::Off(Reg::I(4), 5));
            let mut ops = [
                mul.clone(),
                MI::Multi(vec![store.clone(), cmp.clone()]),
                load.clone(),
            ];
            separate_fixed_compare(&MFunc::default(), &mut ops);
            assert_eq!(ops, [mul, store, MI::Multi(vec![cmp, load])]);
        });
    }

    // TRLC-LINKS: REQ-TC-500
    /// Critical-path priority beats an earlier-ready low-priority operation (two-heap queue).
    #[test]
    fn critical_path_beats_earlier_ready() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            let mf = MFunc::default();
            let ops = [
                // Short independent ops ready at cycle 0.
                fadd(0, 1, 2),
                fadd(3, 4, 5),
                // Long chain starting at cycle 0: op 3 becomes ready at cycle 2 with high prio.
                fadd(6, 7, 8),
                fadd(6, 6, 9),
                fadd(6, 6, 10),
                fadd(6, 6, 11),
            ];
            let objs = Objs::new();
            let cx = empty_cx(&mf, &objs);
            let got = bundles(&cx, &ops);
            // Cycle 0: op 2 (chain start); cycle 1: op 0 (filler); cycle 2: op 3 (critical!)
            // before op 1 (even though op 1 was ready since cycle 0).
            assert_eq!(got[0], ops[2]);
            assert_eq!(got[1], ops[0]);
            assert_eq!(got[2], ops[3]);
            assert_eq!(got[3], ops[1]);
        });
    }

    // TRLC-LINKS: REQ-TC-503
    /// A spill store through I6 and a load through a pointer into a global are independent;
    /// two loads/stores through unknown pointers are not.
    #[test]
    fn frame_apart_from_globals() {
        let st = MI::St(f(4), false, Addr::Off(Reg::I(6), -2));
        let ld = MI::Ld(f(5), false, Addr::Off(Reg::I(2), 3));
        let mut objs = Objs::new();
        assert!(!apart(&st, &ld, &objs));
        objs.insert(Reg::I(2), "state".into());
        assert!(apart(&st, &ld, &objs));
        let post = MI::Ld(f(6), false, Addr::PostImm(Reg::I(2), 1));
        assert!(stable_objects(&[post], &objs).contains_key(&Reg::I(2)));
        let moved = MI::Mov(None, Reg::I(2), Reg::I(3));
        assert!(!stable_objects(&[moved], &objs).contains_key(&Reg::I(2)));
    }

    // TRLC-LINKS: REQ-TC-503
    /// With a private frame, a spill store does not block a struct load through a parameter,
    /// and struct windows at distinct canonical offsets reorder freely.
    #[test]
    fn private_frame_and_windows_disambiguate() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            let mut mf = MFunc::default();
            mf.windows.push((Reg::I(10), Reg::I(8), 32));
            let objs = Objs::new();
            let cx = Cx {
                mf: &mf,
                objs: &objs,
                private: true,
                excl: BTreeMap::new(),
                simd: false,
            };
            // Store to I8+32 (via window I10+0), store to frame I6-2, then load from I8+0 feeding a chain.
            let ops = [
                MI::St(f(1), false, Addr::Off(Reg::I(10), 0)),
                MI::St(f(2), false, Addr::Off(Reg::I(6), -2)),
                MI::Ld(f(3), false, Addr::Off(Reg::I(8), 0)),
                fadd(3, 3, 4),
                fadd(3, 3, 5),
            ];
            let got = bundles(&cx, &ops);
            // Load from I8+0 starts immediately (cycle 0) ahead of both stores!
            assert_eq!(got[0], ops[2]);
            assert!(cycles(&cx, &got, 1) < cycles(&cx, &ops, 1));
        });
    }

    // TRLC-LINKS: REQ-TC-500
    /// A multiplication and an independent ALU operation whose registers fit share one
    /// instruction.
    #[test]
    fn mul_alu_pair_forms() {
        crate::target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            let mf = MFunc::default();
            let ops = [fmul(0, 1, 4), fadd(8, 9, 12)];
            let objs = Objs::new();
            let cx = empty_cx(&mf, &objs);
            let got = bundles(&cx, &ops);
            assert_eq!(got.len(), 1);
        });
    }
}
