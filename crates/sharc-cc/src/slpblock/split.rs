// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Pressure-bounded splitting of a stage into register-allocatable sub-regions:
//! on SHARC (16 data registers, no spills allowed inside a SIMD region), a stage whose
//! simultaneous live data registers (inputs plus temporaries) exceed the register budget
//! cannot allocate cleanly as one region. This module splits a stage into independent
//! components first, chunks any over-budget component in topological order at narrow cuts,
//! and groups nearby adjacent components while they stay within budget.

use super::{
    cond, deps, lane0_ops, operand_pairs, parts, transpose, used_outside, Pairing, Role, Run,
};
use crate::mir::Reg;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

/// Default simultaneous data-register cap inside a SIMD region (16 physical R regs minus
/// headroom for values live across the region and scheduling).
pub(super) const DEFAULT_CAP: usize = 14;
/// Cap of a fused run's regions: their order keeps the passes apart ([`super::press`]), so
/// the program-order peak of a fused region overstates what its allocation holds.
const FUSED_CAP: usize = 14;
/// Tighter cap used in [`super::SPLIT`] mode when the default cap still spilled.
pub(super) const SPLIT_CAP: usize = 9;
/// Maximum non-transposed entry copies before splitting an unpaid region.
pub(super) const MAX_COPIES: usize = 9;
/// Look-back window (units) when choosing a low-crossing-width cut point.
const CUT_WINDOW: usize = 12;

type ReadyHeap = BinaryHeap<Reverse<(usize, usize)>>;

struct UnitGraphCtx<'a> {
    c: &'a Pairing,
    data: &'a BTreeSet<(usize, usize)>,
    unit_of: &'a BTreeMap<usize, usize>,
}

struct SplitCtx<'a> {
    run: &'a Run<'a>,
    at: usize,
    cap: usize,
    merge_paid: bool,
    claimed: &'a BTreeSet<usize>,
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-385
/// The register cap of a region ([`DEFAULT_CAP`]); with pair spills on (crate::pairspill) a
/// region may spill, so `SHARC_CC_PAIRSPILL_CAP` may raise it (measurements).
pub(super) fn default_cap() -> usize {
    if !crate::pairspill::enabled() {
        return DEFAULT_CAP;
    }
    std::env::var("SHARC_CC_PAIRSPILL_CAP")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(DEFAULT_CAP)
}

// TRLC-LINKS: REQ-TC-356, REQ-TC-598
/// The register cap of a fused run's regions ([`FUSED_CAP`]; `SHARC_CC_FUSED_CAP` overrides).
pub(super) fn fused_cap() -> usize {
    std::env::var("SHARC_CC_FUSED_CAP")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(FUSED_CAP)
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-350, REQ-TC-598
/// Splits stage `stage` into convex sub-regions whose peak live data-register pressure stays
/// within `cap`, grouping independent components when they fit together.
pub(super) fn split_stage(
    run: &Run,
    stage: Pairing,
    (at, cap, force_split, merge_paid, claimed): (usize, usize, bool, bool, &BTreeSet<usize>),
) -> Vec<Pairing> {
    let ctx = SplitCtx {
        run,
        at,
        cap,
        merge_paid,
        claimed,
    };
    let mut pieces = Vec::new();
    for c in parts(run, &stage) {
        pieces.extend(chunk_component(&ctx, c));
    }
    if force_split {
        pieces
    } else {
        group_within_cap(&ctx, pieces)
    }
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-356, REQ-TC-598
/// Merges nearby adjacent pieces when the combined piece stays within `cap` (sharing one
/// `SimdOn`/`SimdOff` and common inputs across fused band pairs without dragging distant
/// regions together).
fn group_within_cap(ctx: &SplitCtx, pieces: Vec<Pairing>) -> Vec<Pairing> {
    let mut out: Vec<Pairing> = Vec::new();
    for piece in pieces {
        if !try_merge_last(ctx, &mut out, &piece) {
            out.push(piece);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-356, REQ-TC-598
fn try_merge_last(ctx: &SplitCtx, out: &mut [Pairing], piece: &Pairing) -> bool {
    let Some(last) = out.last_mut() else {
        return false;
    };
    if !ctx.merge_paid && super::pays(ctx.run, last, ctx.at) {
        return false;
    }
    let mut merged = last.clone();
    super::join(&mut merged, piece.clone());
    if peak_live(ctx, &merged) > ctx.cap {
        return false;
    }
    *last = merged;
    true
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-350, REQ-TC-598
/// Splits a single connected component `c` along a topological order of its atomic units
/// (single pairs, or 3-pair conditional select triples) whenever its peak live data registers
/// exceed `cap`.
fn chunk_component(ctx: &SplitCtx, c: Pairing) -> Vec<Pairing> {
    if peak_live(ctx, &c) <= ctx.cap {
        return vec![c];
    }
    let units = atomic_units(ctx.run, &c);
    let Some(order) = unit_topo(ctx.run, &c, &units) else {
        return vec![c];
    };
    let ordered: Vec<Vec<(usize, usize)>> = order.into_iter().map(|i| units[i].clone()).collect();
    chunk_ordered(ctx, (&c, &ordered, false))
}

// TRLC-LINKS: REQ-TC-631
/// Splits an already-pruned unpaid region whose entry copies exceed [`MAX_COPIES`] into
/// pressure-bounded sub-regions with at most [`MAX_COPIES`] non-transposed entry copies.
pub(super) fn split_by_copies(
    run: &Run,
    c: Pairing,
    (at, cap, claimed): (usize, usize, &BTreeSet<usize>),
) -> Vec<Pairing> {
    let ctx = SplitCtx {
        run,
        at,
        cap,
        merge_paid: false,
        claimed,
    };
    let units = atomic_units(run, &c);
    let Some(order) = unit_topo(run, &c, &units) else {
        return Vec::new();
    };
    let ordered: Vec<Vec<(usize, usize)>> = order.into_iter().map(|i| units[i].clone()).collect();
    let out = chunk_ordered(&ctx, (&c, &ordered, true));
    if out.len() <= 1 {
        Vec::new()
    } else {
        out
    }
}

// TRLC-LINKS: REQ-TC-631
/// Joins two pruned unpaid SHARC+ regions `a` and `b` for 4-way latency hiding when the
/// combined region fits within `cap` live registers.
pub(super) fn can_merge_plus(
    run: &Run,
    (a, b): (&Pairing, &Pairing),
    (at, cap, claimed): (usize, usize, &BTreeSet<usize>),
) -> Option<Pairing> {
    let ctx = SplitCtx {
        run,
        at,
        cap,
        merge_paid: false,
        claimed,
    };
    let mut merged = a.clone();
    super::join(&mut merged, b.clone());
    (peak_live(&ctx, &merged) <= cap).then_some(merged)
}

// TRLC-LINKS: REQ-TC-631
pub(super) fn non_quad_copies(run: &Run, c: &Pairing, claimed: &BTreeSet<usize>) -> usize {
    let quads = transpose::find(run, c, claimed);
    let qpairs: BTreeSet<(Reg, Reg)> = quads.iter().flat_map(|q| [q.pair0, q.pair1]).collect();
    let (bd_n, _) = super::bdcst::count_eliminated(run, c, (claimed, &qpairs));
    c.inputs
        .iter()
        .filter(|ab| !qpairs.contains(*ab))
        .count()
        .saturating_sub(bd_n)
}

// TRLC-LINKS: REQ-TC-598, REQ-TC-631
fn chunk_ordered(
    ctx: &SplitCtx,
    (c, ordered, cap_copies): (&Pairing, &[Vec<(usize, usize)>], bool),
) -> Vec<Pairing> {
    let mut out = Vec::new();
    let (mut start, mut end) = (0usize, 0usize);
    while end < ordered.len() {
        let trial = slice_pairing(ctx.run, c, &ordered[start..=end]);
        let over = peak_live(ctx, &trial) > ctx.cap
            || (cap_copies && non_quad_copies(ctx.run, &trial, ctx.claimed) > MAX_COPIES);
        if end > start && over {
            let cut = best_cut(ctx.run, (c, ordered), (start, end));
            out.push(slice_pairing(ctx.run, c, &ordered[start..cut]));
            start = cut;
            end = end.max(start);
        } else {
            end += 1;
        }
    }
    if start < ordered.len() {
        out.push(slice_pairing(ctx.run, c, &ordered[start..]));
    }
    out
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-597, REQ-TC-598
/// Groups the pairs of `c` into atomic units: a 3-pair conditional select triple stays
/// together so it is never split across sub-regions.
pub(super) fn atomic_units(run: &Run, c: &Pairing) -> Vec<Vec<(usize, usize)>> {
    let mut out = Vec::new();
    for (x, y) in lane0_ops(c) {
        if cond::is_select_prefix(&run.selects, x) {
            continue;
        }
        let unit = if run.selects.contains_key(&x) {
            vec![(x - 2, y - 2), (x - 1, y - 1), (x, y)]
        } else {
            vec![(x, y)]
        };
        out.push(unit);
    }
    out
}

// TRLC-LINKS: REQ-TC-350, REQ-TC-598
/// Chooses a cut point in `(start + 1..=end)` within [`CUT_WINDOW`] of `end` minimizing the
/// number of values produced before the cut and consumed after it.
fn best_cut(
    run: &Run,
    (c, ordered): (&Pairing, &[Vec<(usize, usize)>]),
    (start, end): (usize, usize),
) -> usize {
    let lo = (start + 1).max(end.saturating_sub(CUT_WINDOW));
    (lo..=end)
        .min_by_key(|&cut| {
            (
                crossing_values(run, (c, ordered), (start, cut)),
                Reverse(cut),
            )
        })
        .unwrap_or(end)
}

// TRLC-LINKS: REQ-TC-350, REQ-TC-598
/// Number of paired operations in `ordered[start..cut]` that feed `ordered[cut..]`.
fn crossing_values(
    run: &Run,
    (c, ordered): (&Pairing, &[Vec<(usize, usize)>]),
    (start, cut): (usize, usize),
) -> usize {
    let after: BTreeSet<usize> = ordered[cut..]
        .iter()
        .flatten()
        .flat_map(|&(x, y)| [x, y])
        .collect();
    ordered[start..cut]
        .iter()
        .flatten()
        .filter(|&&(x, y)| {
            c.role.contains_key(&x)
                && run.succ[x]
                    .iter()
                    .chain(&run.succ[y])
                    .any(|s| after.contains(s))
        })
        .count()
}

// TRLC-LINKS: REQ-TC-350, REQ-TC-598
/// Builds a convex sub-pairing from a topological slice of atomic units of `parent`.
fn slice_pairing(run: &Run, parent: &Pairing, units: &[Vec<(usize, usize)>]) -> Pairing {
    let mut sub = Pairing::default();
    for &(x, y) in units.iter().flatten() {
        sub.role.insert(x, Role::Lane0(y));
        sub.role.insert(y, Role::Lane1(x));
        sub.swapped.extend(parent.swapped.get(&x));
    }
    add_slice_inputs(run, parent, &mut sub);
    sub
}

// TRLC-LINKS: REQ-TC-598
fn add_slice_inputs(run: &Run, parent: &Pairing, sub: &mut Pairing) {
    let elsewhere = |r: &Reg| run.def.get(r).is_some_and(|d| !sub.role.contains_key(d));
    let pairs: Vec<(usize, usize)> = lane0_ops(sub).collect();
    for xy in pairs {
        let ins = operand_pairs(run, sub, xy)
            .into_iter()
            .filter(|(a, b)| parent.inputs.contains(&(*a, *b)) || elsewhere(a) || elsewhere(b));
        sub.inputs.extend(ins);
    }
}

// TRLC-LINKS: REQ-TC-350, REQ-TC-597, REQ-TC-598
/// Topological order of `units` under `run`'s data/memory dependences and same-lane flag
/// dependences (ignoring only cross-lane SISD flag edges because PEx and PEy have
/// independent `ASTATx`/`ASTATy` flags), breaking ties by earliest lane-0 op.
fn unit_topo(run: &Run, c: &Pairing, units: &[Vec<(usize, usize)>]) -> Option<Vec<usize>> {
    let (succ, mut indeg) = unit_graph(run, c, units);
    let mut ready: BinaryHeap<Reverse<(usize, usize)>> = (0..units.len())
        .filter(|&i| indeg[i] == 0)
        .map(|i| Reverse((units[i][0].0, i)))
        .collect();
    let mut out = Vec::with_capacity(units.len());
    while let Some(Reverse((_, i))) = ready.pop() {
        out.push(i);
        release_succ(&succ[i], units, (&mut indeg, &mut ready));
    }
    (out.len() == units.len()).then_some(out)
}

// TRLC-LINKS: REQ-TC-597, REQ-TC-598
fn unit_graph(
    run: &Run,
    c: &Pairing,
    units: &[Vec<(usize, usize)>],
) -> (Vec<BTreeSet<usize>>, Vec<usize>) {
    let unit_of = map_unit_ops(units);
    let data: BTreeSet<(usize, usize)> = deps::data_deps(run.ops, &run.spans, &run.span)
        .into_iter()
        .collect();
    let gctx = UnitGraphCtx {
        c,
        data: &data,
        unit_of: &unit_of,
    };
    let mut succ = vec![BTreeSet::new(); units.len()];
    let mut indeg = vec![0usize; units.len()];
    for (&u, &pu) in &unit_of {
        add_unit_edges(run, (&gctx, u, pu), (&mut succ, &mut indeg));
    }
    (succ, indeg)
}

// TRLC-LINKS: REQ-TC-598
fn map_unit_ops(units: &[Vec<(usize, usize)>]) -> BTreeMap<usize, usize> {
    let mut out = BTreeMap::new();
    for (i, u) in units.iter().enumerate() {
        u.iter().flat_map(|&(x, y)| [x, y]).for_each(|k| {
            out.insert(k, i);
        });
    }
    out
}

// TRLC-LINKS: REQ-TC-597, REQ-TC-598
fn add_unit_edges(
    run: &Run,
    (gctx, u, pu): (&UnitGraphCtx, usize, usize),
    (succ, indeg): (&mut [BTreeSet<usize>], &mut [usize]),
) {
    for &v in &run.succ[u] {
        let keep = gctx.data.contains(&(u, v)) || same_lane(gctx.c, u, v);
        let Some(&pv) = gctx.unit_of.get(&v).filter(|&&pv| pv != pu && keep) else {
            continue;
        };
        if succ[pu].insert(pv) {
            indeg[pv] += 1;
        }
    }
}

// TRLC-LINKS: REQ-TC-597
fn same_lane(c: &Pairing, u: usize, v: usize) -> bool {
    matches!(
        (c.role.get(&u), c.role.get(&v)),
        (Some(Role::Lane0(_)), Some(Role::Lane0(_))) | (Some(Role::Lane1(_)), Some(Role::Lane1(_)))
    )
}

// TRLC-LINKS: REQ-TC-598
fn release_succ(
    targets: &BTreeSet<usize>,
    units: &[Vec<(usize, usize)>],
    (indeg, ready): (&mut [usize], &mut ReadyHeap),
) {
    for &j in targets {
        indeg[j] -= 1;
        if indeg[j] == 0 {
            ready.push(Reverse((units[j][0].0, j)));
        }
    }
}

struct LiveMap {
    ids: BTreeMap<(Reg, Reg), usize>,
    def_id: BTreeMap<Reg, usize>,
    entry_live: BTreeSet<usize>,
    count: usize,
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-598, REQ-TC-631
/// Peak simultaneous live data registers inside region `c` (with 2x2 load transposes and
/// in-SIMD broadcasts emitted right before their first consumer).
fn peak_live(ctx: &SplitCtx, c: &Pairing) -> usize {
    let quads = transpose::find(ctx.run, c, ctx.claimed);
    let qpairs: BTreeSet<(Reg, Reg)> = quads.iter().flat_map(|q| [q.pair0, q.pair1]).collect();
    let bd = super::bdcst::find(ctx.run, c, (ctx.claimed, &qpairs));
    let mut deferred = qpairs;
    deferred.extend(bd.pairs());
    let ops = super::order::region_ops(ctx.run, c);
    let lmap = assign_live_ids(ctx.run, c, (&deferred, &ops));
    let last_use = compute_last_uses(ctx, (c, &lmap), &ops);
    let by_step = deferred_activations((ctx.run, c), (&quads, &bd), (&lmap, &ops));
    simulate_peak(ctx.run, (&lmap, &last_use), (&by_step, &ops))
}

// TRLC-LINKS: REQ-TC-598, REQ-TC-631
fn deferred_activations(
    (run, c): (&Run, &Pairing),
    (quads, bd): (&[transpose::Quad], &super::bdcst::Plan),
    (lmap, ops): (&LiveMap, &[(usize, usize)]),
) -> Vec<Vec<usize>> {
    let n = ops.len();
    let qsteps = transpose::emit_steps((run, c), (quads, ops));
    let (imm_steps, ld_steps) = super::bdcst::emit_steps((run, c), (bd, ops));
    let mut by_step: Vec<Vec<usize>> = vec![Vec::new(); n + 1];
    for (q, &qs) in quads.iter().zip(&qsteps) {
        let pairs = [q.pair0, q.pair1];
        by_step[qs.min(n)].extend(
            pairs
                .into_iter()
                .filter_map(|ab| lmap.ids.get(&ab).copied()),
        );
    }
    record_bdcst_steps(
        (lmap, n),
        (bd.imms.iter().map(|b| b.reg), &imm_steps),
        &mut by_step,
    );
    record_bdcst_steps(
        (lmap, n),
        (bd.loads.iter().map(|b| b.reg), &ld_steps),
        &mut by_step,
    );
    by_step
}

// TRLC-LINKS: REQ-TC-598, REQ-TC-631
fn record_bdcst_steps(
    (lmap, n): (&LiveMap, usize),
    (regs, steps): (impl Iterator<Item = Reg>, &[usize]),
    by_step: &mut [Vec<usize>],
) {
    for (r, &st) in regs.zip(steps) {
        if let Some(&id) = lmap.ids.get(&(r, r)) {
            by_step[st.min(n)].push(id);
        }
    }
}

/// Set of deferred `(lane0, lane1)` input pairs (quad transposes and in-SIMD broadcasts).
type DeferredPairs = BTreeSet<(Reg, Reg)>;

// TRLC-LINKS: REQ-TC-598
fn assign_live_ids(
    run: &Run,
    c: &Pairing,
    (deferred, ops): (&DeferredPairs, &[(usize, usize)]),
) -> LiveMap {
    let mut ids = BTreeMap::new();
    let mut entry_live = BTreeSet::new();
    let mut next_id = 0usize;
    for &ab in &c.inputs {
        ids.insert(ab, next_id);
        if !deferred.contains(&ab) {
            entry_live.insert(next_id);
        }
        next_id += 1;
    }
    let mut def_id = BTreeMap::new();
    for d in ops
        .iter()
        .filter_map(|&(x, _)| super::first_def(&run.ops[x]))
        .filter(|r| super::is_rv(run.mf, *r))
    {
        def_id.entry(d).or_insert_with(|| {
            let id = next_id;
            next_id += 1;
            id
        });
    }
    LiveMap {
        ids,
        def_id,
        entry_live,
        count: next_id,
    }
}

// TRLC-LINKS: REQ-TC-598, REQ-TC-631
fn compute_last_uses(
    ctx: &SplitCtx,
    (c, lmap): (&Pairing, &LiveMap),
    ops: &[(usize, usize)],
) -> Vec<usize> {
    let mut last_use = vec![0usize; lmap.count];
    for (step, &xy) in ops.iter().enumerate() {
        record_op_uses(ctx.run, (c, lmap, step + 1, xy), &mut last_use);
    }
    mark_live_out(ctx, (c, lmap, ops.len() + 1, ops), &mut last_use);
    last_use
}

// TRLC-LINKS: REQ-TC-598
fn record_op_uses(
    run: &Run,
    (c, lmap, s, xy): (&Pairing, &LiveMap, usize, (usize, usize)),
    last_use: &mut [usize],
) {
    for (a, b) in operand_pairs(run, c, xy) {
        if let Some(&id) = lmap.ids.get(&(a, b)).or_else(|| lmap.def_id.get(&a)) {
            last_use[id] = last_use[id].max(s);
        }
    }
}

// TRLC-LINKS: REQ-TC-598
fn mark_live_out(
    ctx: &SplitCtx,
    (c, lmap, exit_step, ops): (&Pairing, &LiveMap, usize, &[(usize, usize)]),
    last_use: &mut [usize],
) {
    let live_out = used_outside(ctx.run, c, ctx.at);
    for &(x, y) in ops {
        let d0 = super::first_def(&ctx.run.ops[x]);
        let stays = d0.is_some_and(|r| live_out.contains(&r))
            || super::first_def(&ctx.run.ops[y]).is_some_and(|r| live_out.contains(&r));
        if let Some(id) = stays
            .then(|| d0.and_then(|r| lmap.def_id.get(&r).copied()))
            .flatten()
        {
            last_use[id] = exit_step;
        }
    }
}

// TRLC-LINKS: REQ-TC-598, REQ-TC-631
fn simulate_peak(
    run: &Run,
    (lmap, last_use): (&LiveMap, &[usize]),
    (by_step, ops): (&[Vec<usize>], &[(usize, usize)]),
) -> usize {
    let mut active = lmap.entry_live.clone();
    let mut peak = active.len();
    for (step, &(x, _)) in ops.iter().enumerate() {
        active.extend(by_step[step].iter().copied());
        peak = peak.max(active.len());
        active.extend(super::first_def(&run.ops[x]).and_then(|r| lmap.def_id.get(&r).copied()));
        peak = peak.max(active.len());
        active.retain(|&id| last_use[id] > step + 1);
    }
    peak
}
