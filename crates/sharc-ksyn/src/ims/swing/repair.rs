// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Local register-pressure repair on scheduled times for `KSYN_SWING` (REQ-TC-913):
//! iteratively relieves over-capacity register-file and MF role-group rows via atomic
//! multi-reader group unpacking, MF partner swaps, single-op local row moves, and
//! producer-consumer pair shifts, re-running balanced MF orientation and exact evaluation.

use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};

use super::color_fix;
use super::eval::{self, EvalReport, EvalScore, UnitInfo};
use super::{orient, pack_repair, wave};
use crate::ims::Ims;
use crate::ir::Unit;
use crate::prep::Ctx;
use crate::rows::{At, Claim, Params, Rows};

/// Maximum repair passes over one candidate schedule.
const REPAIR_PASSES: usize = 32;
/// Deterministic cap on exact evaluations spent repairing one candidate.
const MAX_EVALS: usize = 1800;
/// Cap on evaluations once zero overflow is reached while polishing `16/16 -> 15/16` headroom.
const HEADROOM_EVALS: usize = 600;
/// Cap on exact evaluations when `pack_repair` already left large overflow (> 40 reg-cycles).
const FAR_OVER_EVALS: usize = 160;
/// Maximum candidate destination rows checked per op move.
const ROW_TRY_CAP: usize = 20;
/// Maximum hot units inspected per pass.
const UNIT_TRY_CAP: usize = 16;
/// Maximum solo swap partners checked per packed op.
const SWAP_TRY_CAP: usize = 24;

/// Saved `(node, time, claims)` entry for lossless rollback.
pub(super) type Snap = (usize, i32, Vec<(i32, Claim)>);
/// Candidate shifted op pair `(op_a, op_b, prefer_later)`.
pub(super) type PairMove = (usize, usize, bool);
/// Deduplicating pair accumulator `(seen, out)`.
pub(super) type PairAcc<'a> = (&'a mut BTreeSet<PairMove>, &'a mut Vec<PairMove>);

/// Mutable best-state tracker across local repair moves.
struct RepairState {
    report: EvalReport,
    hints: Vec<Option<bool>>,
    evals: usize,
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-918
/// Locally repair register-file and MF role-group pressure on placed schedule `s`, returning
/// the final exact [`EvalScore`]. Clears hard `optMF` first so globally consistent partner
/// swaps are unrestricted while `pair_ok_dynamic` still guarantees exact MF legality.
pub(crate) fn repair(s: &mut Ims) -> EvalScore {
    s.rows.set_opt_pref(Vec::new());
    orient::refresh_hints(s);
    let mut st = RepairState {
        report: eval::evaluate(s),
        hints: s.rows.orient_hints(),
        evals: 0,
    };
    run_packed_prefix(s, &mut st);
    run_local_passes(s, &mut st);
    let needs_polish =
        !eval::fits_color_bounds(st.report.score) || !color_fix::greedy_colorable(&st.report);
    if needs_polish && st.report.file_excess <= 24 {
        pack_repair::repair_near_cap(s, (&mut st.report, &mut st.hints), true);
    }
    finish_repair(s, &mut st);
    st.report.score
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-972
/// Run zero-empty-row compaction and stage shifting before local repair passes when
/// register-file pressure exceeds capacity (skipping file-only compaction on pure group excess).
fn run_packed_prefix(s: &mut Ims, st: &mut RepairState) {
    if st.report.file_excess > 0 && pack_repair::compact(s) {
        super::stage::shift(s);
        orient::refresh_hints(s);
        st.report = eval::evaluate(s);
        st.hints = s.rows.orient_hints();
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-918
/// Run bounded local repair passes until colour bounds fit greedily or budget expires.
fn run_local_passes(s: &mut Ims, st: &mut RepairState) {
    for _ in 0..REPAIR_PASSES {
        let ready =
            eval::fits_color_bounds(st.report.score) && color_fix::greedy_colorable(&st.report);
        if ready || done_repairing(st) || !run_pass(s, st) {
            break;
        }
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-918
/// Clean shared table rows (when chains are off), run a single bounded UNSAT-core check if
/// bounds fit, and restore the final orientation hints.
fn finish_repair(s: &mut Ims, st: &mut RepairState) {
    if !s.rows.p.chains {
        keep_clean_tabs(s, st);
    }
    if eval::fits_color_bounds(st.report.score) {
        color_fix::resolve(s, &mut st.report, &mut st.hints);
    }
    s.rows.set_orient_hints(st.hints.clone());
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1012
/// Patch a carried schedule `prev` for updated settings `p` (e.g. newly added `Params::apart`
/// values or new reloads/spills) without discarding the working placement: tries both keeping
/// apart-readers in place and displacing them across 0–2 neighbor-unplace hops; if prior
/// `addr-fix` `Access::Near`/`Bare` locks block placement, retries with default access forms so
/// `addr_fix::ensure` can re-unshare after patching instead of discarding a near-zero schedule.
pub(super) fn patch_carry<'c, 'a>(
    cx: &'c Ctx<'a>,
    (ii, p): (i32, &'c Params),
    prev: &[Option<At>],
) -> Option<(Ims<'c, 'a>, EvalScore)> {
    [true, false]
        .into_iter()
        .flat_map(|keep_forms| (0..=2usize).map(move |hops| (hops, keep_forms)))
        .find_map(|settings| patch_at_hops((cx, ii, p), prev, settings))
}

/// Maximum distance from a new load's/store's tightest edge to prefer a clean bus slot.
const NEW_MEM_CLEAN_RADIUS: i32 = 16;
/// Maximum distance from ideal row before trying an augmenting same-bus shift for a new mem op.
const NEW_MEM_TIGHT_DIST: i32 = 6;
/// Maximum augmenting hops when shifting same-bus memory ops to open a tight slot.
const MAX_AUG_HOPS: usize = 6;
/// Maximum per-hop cycle displacement during augmenting same-bus memory shifts.
const MAX_AUG_SHIFT: i32 = 16;

// TRLC-LINKS: REQ-TC-913, REQ-TC-918, REQ-TC-1012
/// Try both `keep_apart` polarities at one `(hops, keep_forms)` setting (skipping the identical
/// second polarity when `Params::apart` is empty).
fn patch_at_hops<'c, 'a>(
    tgt: (&'c Ctx<'a>, i32, &'c Params),
    prev: &[Option<At>],
    (hops, keep_forms): (usize, bool),
) -> Option<(Ims<'c, 'a>, EvalScore)> {
    let modes: &[bool] = if tgt.2.apart.is_empty() {
        &[true]
    } else {
        &[true, false]
    };
    let mut best: Option<(Ims<'c, 'a>, EvalScore, bool)> = None;
    for &keep_apart in modes {
        let Some((s, sc)) = try_patch_mode(tgt, prev, (keep_apart, hops, keep_forms)) else {
            continue;
        };
        let ok = eval::fits_color_bounds(sc) && color_fix::is_colorable(&s);
        if best.as_ref().is_none_or(|b| (!ok, sc) < (!b.2, b.1)) {
            best = Some((s, sc, ok));
        }
        if ok {
            return best.map(|(s, sc, _)| (s, sc));
        }
    }
    best.map(|(s, sc, _)| (s, sc))
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-917, REQ-TC-1011, REQ-TC-1012
/// One carry-patch attempt (`keep_apart = true` places apart-readers first so their partners
/// are displaced; `hops` unplaces 1–2 hops of movable neighbors around displaced ops to open
/// tight windows; `keep_forms` preserves prior `Access::Near`/`Bare` locks when `true`).
fn try_patch_mode<'c, 'a>(
    (cx, ii, p): (&'c Ctx<'a>, i32, &'c Params),
    prev: &[Option<At>],
    (keep_apart, hops, keep_forms): (bool, usize, bool),
) -> Option<(Ims<'c, 'a>, EvalScore)> {
    let mut s = Ims::new(Rows::new(cx, p, ii), None)?;
    seed_from_prev(&mut s, prev, (keep_apart, keep_forms));
    let displaced = unplaced_carried_compute(&s.rows, prev);
    unplace_neighbor_hops(&mut s, hops);
    place_displaced_ops(&mut s, prev, &displaced);
    swap_unplaced_with_solo(&mut s, prev);
    place_carried_near_prev(&mut s, prev);
    place_new_mem_ops(&mut s, prev);
    if !wave::evict_remaining(&mut s, None) || !s.edges_hold() {
        return None;
    }
    sink_new_loads(&mut s, prev);
    super::stage::shift(&mut s);
    let sc = repair(&mut s);
    Some((s, sc))
}

// TRLC-LINKS: REQ-TC-1011
/// Carried compute ops that failed `seed_from_prev` (e.g. displaced by newly added `Params::apart`).
fn unplaced_carried_compute(r: &Rows, prev: &[Option<At>]) -> Vec<usize> {
    let n = r.cx.g.ops.len();
    (0..n)
        .filter(|&o| r.is_node(o) && r.t[o].is_none())
        .filter(|&o| prev[o].is_some() && matches!(r.cx.unit(o), Unit::Mul | Unit::Alu))
        .collect()
}

// TRLC-LINKS: REQ-TC-1011
/// Place originally-displaced compute ops first (while `hops`-unplaced neighbors keep their
/// windows open) via direct row placement, solo swap, or 2-step packed-partner displacement.
fn place_displaced_ops(s: &mut Ims, prev: &[Option<At>], displaced: &[usize]) {
    for &o in displaced {
        if s.rows.t[o].is_some() {
            continue;
        }
        let Some((t1, _, _)) = prev[o] else {
            continue;
        };
        if place_displaced_direct(s, o, t1) {
            continue;
        }
        try_solo_swap_unplaced(s, o, t1);
        if s.rows.t[o].is_none() {
            try_packed_swap_unplaced(s, o, t1);
        }
    }
}

// TRLC-LINKS: REQ-TC-1012
/// Whether op `o` is any memory load (including `via = true` broadcast loads on `Unit::Move`).
fn is_any_load(r: &Rows, o: usize) -> bool {
    matches!(r.cx.g.ops[o].kind, crate::ir::Kind::Load { .. })
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-917, REQ-TC-1012
/// Whether `o` is a newly inserted unplaced memory op or `via` broadcast load (`prev[o].is_none()`).
fn is_unplaced_new_mem(r: &Rows, o: usize, at: Option<At>) -> bool {
    if at.is_some() || !r.is_node(o) {
        return false;
    }
    r.t[o].is_none() && (r.cx.unit(o) == Unit::Mem || is_any_load(r, o))
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-917, REQ-TC-1012
/// Place newly inserted memory ops (`prev[o].is_none()`, e.g. second loads, `via` broadcast
/// reloads, or scratch spill stores/reloads) directly at their register-minimal ends — stores
/// earliest-first after their producers, then loads latest-first before their readers.
fn place_new_mem_ops(s: &mut Ims, prev: &[Option<At>]) {
    let n = s.rows.cx.g.ops.len();
    let (loads, stores): (Vec<usize>, Vec<usize>) = prev
        .iter()
        .enumerate()
        .take(n)
        .filter(|&(o, at)| is_unplaced_new_mem(&s.rows, o, *at))
        .map(|(o, _)| o)
        .partition(|&o| is_any_load(&s.rows, o));
    for o in stores {
        place_new_mem_one(s, o, false);
    }
    for o in loads {
        place_new_mem_one(s, o, true);
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-917, REQ-TC-977, REQ-TC-1011, REQ-TC-1012
/// Place one newly inserted memory op `o` (`latest = true` for loads, `false` for stores) in
/// its current legal window: uses a nearby free row within [`NEW_MEM_TIGHT_DIST`], else tries
/// a minimum-lifetime augmenting same-bus shift chain, or (when blocked or forced far from
/// `anchor` by a full PM/DM bus) shifts one flexible `bus=any` op onto the opposite bus to open
/// a strictly closer slot cleanly.
fn place_new_mem_one(s: &mut Ims, o: usize, latest: bool) {
    let (lo, hi) = s.window(o);
    if lo > hi {
        return;
    }
    let rows: Vec<i32> = if latest {
        (lo..=hi).rev().collect()
    } else {
        (lo..=hi).collect()
    };
    let mut free = pick_new_mem_row(&s.rows, o, &rows);
    if s.rows.cx.unit(o) == Unit::Mem {
        let Some(after) = settle_plain_new_mem(s, (o, &rows, free), (lo, hi)) else {
            return;
        };
        free = after;
    }
    if let Some(t) = free {
        let _ = s.rows.put(o, t);
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-917, REQ-TC-977, REQ-TC-1011, REQ-TC-1012
/// For a plain memory op `o` whose nearest free row is `free` (`rows[0]` is the anchor): try an
/// augmenting shift, else move a flexible op to the opposite bus and retry; `None` when `o` was
/// placed by an augmenting shift, else the row to place it at.
fn settle_plain_new_mem(
    s: &mut Ims,
    (o, rows, free): (usize, &[i32], Option<i32>),
    (lo, hi): (i32, i32),
) -> Option<Option<i32>> {
    let anchor = rows[0];
    let free_dist = new_mem_dist(free, anchor);
    if augment_if_far(s, (o, anchor), (rows, free_dist)) {
        return None;
    }
    if free_dist <= NEW_MEM_CLEAN_RADIUS
        || !free_bus_by_moving_flex(s, (o, rows), (lo, hi, anchor, free_dist))
    {
        return Some(free);
    }
    let free = pick_new_mem_row(&s.rows, o, rows);
    if augment_if_far(s, (o, anchor), (rows, new_mem_dist(free, anchor))) {
        return None;
    }
    Some(free)
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-917, REQ-TC-977, REQ-TC-1011, REQ-TC-1012
/// Distance of row `free` from `anchor` (`i32::MAX` when there is none).
fn new_mem_dist(free: Option<i32>, anchor: i32) -> i32 {
    free.map_or(i32::MAX, |t| (t - anchor).abs())
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-917, REQ-TC-977, REQ-TC-1011, REQ-TC-1012
/// Try an augmenting same-bus shift for `o` only when its free row is farther than
/// [`NEW_MEM_TIGHT_DIST`] from `anchor`.
fn augment_if_far(s: &mut Ims, (o, anchor): (usize, i32), (rows, dist): (&[i32], i32)) -> bool {
    dist > NEW_MEM_TIGHT_DIST && try_augment_new_mem(s, (o, anchor), (rows, dist))
}

// TRLC-LINKS: REQ-TC-1011, REQ-TC-1012
/// When memory op `o` cannot fit cleanly near `anchor` (`dist >= max_dist`), shift one movable
/// `bus=any` op off a candidate bus of `o` onto the opposite bus and keep the shift only if it
/// opens a strictly closer legal row in `rows`.
fn free_bus_by_moving_flex(
    s: &mut Ims,
    (o, rows): (usize, &[i32]),
    (lo, hi, anchor, max_dist): (i32, i32, i32, i32),
) -> bool {
    for need_bus in s.rows.buses(o) {
        let alt_bus = match need_bus {
            crate::mrt::Bus::Pm => crate::mrt::Bus::Dm,
            crate::mrt::Bus::Dm => crate::mrt::Bus::Pm,
        };
        let flex = flex_ops_on_bus(s, need_bus, (lo, hi, anchor));
        if flex
            .into_iter()
            .any(|q| try_move_flex_for(s, (o, rows, anchor, max_dist), (q, alt_bus)))
        {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-1012
/// Move `q` onto `alt_bus` and verify `o` now has a legal row closer than `max_dist`, rolling back.
fn try_move_flex_for(
    s: &mut Ims,
    (o, rows, anchor, max_dist): (usize, &[i32], i32, i32),
    (q, alt_bus): (usize, crate::mrt::Bus),
) -> bool {
    let Some((old, claims)) = s.rows.snapshot(q) else {
        return false;
    };
    if !move_flex_op_to_bus(s, q, alt_bus) {
        return false;
    }
    if pick_new_mem_row(&s.rows, o, rows).is_some_and(|t| (t - anchor).abs() < max_dist) {
        return true;
    }
    s.rows.take(q);
    s.rows.restore(q, old, claims);
    false
}

// TRLC-LINKS: REQ-TC-1011
/// Movable flexible (`bus=any`) memory ops currently on `bus`, preferring ones inside `lo..=hi`
/// closest to `anchor` so moving them directly opens a nearby row.
fn flex_ops_on_bus(s: &Ims, bus: crate::mrt::Bus, (lo, hi, anchor): (i32, i32, i32)) -> Vec<usize> {
    let r = &s.rows;
    let mut out: Vec<(bool, i32, usize)> = (0..r.cx.g.ops.len())
        .filter_map(|q| {
            if !movable_node(r, q) || r.cx.unit(q) != Unit::Mem || r.buses(q).len() < 2 {
                return None;
            }
            let tq = r.t[q]?;
            if r.bus_at(q, tq) != Some(bus) {
                return None;
            }
            let in_win = tq >= lo && tq <= hi;
            Some((!in_win, (tq - anchor).abs(), q))
        })
        .collect();
    out.sort_unstable();
    out.into_iter().map(|(_, _, q)| q).collect()
}

// TRLC-LINKS: REQ-TC-1011, REQ-TC-1012
/// Relocate flexible memory op `q` onto `alt_bus` within its legal window, keeping live-range
/// stretch small (`<= 6` cycles) before chasing `mem_free()` rows so shifting a `TAB` load never
/// stretches its lifetime across peak register rows, rolling back on failure.
fn move_flex_op_to_bus(s: &mut Ims, q: usize, alt_bus: crate::mrt::Bus) -> bool {
    let Some((old, claims)) = s.rows.snapshot(q) else {
        return false;
    };
    let (lo, hi) = s.window(q);
    let is_load = s.rows.is_load(q);
    s.rows.take(q);
    let mut rows: Vec<i32> = (lo..=hi).collect();
    rows.sort_by_key(|&t| {
        let stretch = if is_load {
            (old - t).max(0)
        } else {
            (t - old).max(0)
        };
        (
            stretch > 6,
            stretch / 4,
            t == old,
            !s.rows.mrt.at(t).mem_free(),
            wave::shares_rec_tab(&s.rows, q, t),
            (t - old).abs(),
            t,
        )
    });
    for t in rows {
        if s.rows.put_on(q, t, alt_bus) && s.edges_hold() {
            return true;
        }
        s.rows.take(q);
    }
    s.rows.restore(q, old, claims);
    false
}

/// One step `(op, target_cycle)` in an augmenting same-bus memory relocation chain.
type AugChain = Vec<(usize, i32)>;

// TRLC-LINKS: REQ-TC-977
/// Try opening a near slot for unplaced memory op `o` via a minimum-lifetime augmenting chain
/// of same-bus memory shifts whose total added lifetime is strictly less than `max_cost`.
fn try_augment_new_mem(
    s: &mut Ims,
    (o, anchor): (usize, i32),
    (rows, max_cost): (&[i32], i32),
) -> bool {
    for bus in s.rows.buses(o) {
        let committed = find_mem_augment(s, (o, anchor, bus), (rows, max_cost))
            .is_some_and(|chain| commit_mem_augment(s, bus, &chain));
        if committed {
            return true;
        }
    }
    false
}

/// Parent link in Dijkstra augmenting-path search: `(prev_op_or_none, placed_cycle_for_node)`.
type AugParent = (Option<usize>, i32);

// TRLC-LINKS: REQ-TC-977
/// Dijkstra over movable same-bus memory ops (up to [`MAX_AUG_HOPS`] hops) finding a chain
/// moving `o` onto a near row in `rows` and shifting occupants into a free bus row.
fn find_mem_augment(
    s: &Ims,
    (o, anchor, bus): (usize, i32, crate::mrt::Bus),
    (rows, max_cost): (&[i32], i32),
) -> Option<AugChain> {
    let n = s.rows.cx.g.ops.len();
    let mut dist = vec![i32::MAX; n];
    let mut parent: Vec<Option<AugParent>> = vec![None; n];
    let mut heap: BinaryHeap<(Reverse<i32>, usize, usize)> = BinaryHeap::new();
    seed_augment_roots(
        s,
        ((o, anchor, bus, max_cost), rows),
        (&mut dist, &mut parent, &mut heap),
    );
    let mut best: Option<(i32, usize, i32)> = None;
    while let Some((Reverse(cost), hop, q)) = heap.pop() {
        if cost > dist[q] || cost >= best.map_or(max_cost, |b| b.0) {
            continue;
        }
        let limit = best.map_or(max_cost, |b| b.0);
        if let Some((fc, ft)) = best_free_step(s, (q, bus, cost, limit)) {
            best = Some((fc, q, ft));
            continue;
        }
        if hop + 1 < MAX_AUG_HOPS {
            relax_augment_neighbors(
                s,
                (q, bus, cost, hop + 1, limit),
                (&mut dist, &mut parent, &mut heap),
            );
        }
    }
    let (_, last, t_free) = best?;
    Some(reconstruct_augment(o, (last, t_free), &parent))
}

/// Mutable Dijkstra tables `(dist, parent, heap)`.
type AugState<'a> = (
    &'a mut [i32],
    &'a mut [Option<AugParent>],
    &'a mut BinaryHeap<(Reverse<i32>, usize, usize)>,
);

// TRLC-LINKS: REQ-TC-977
/// Seed Dijkstra with movable same-bus occupants on the top candidate rows of `o`.
fn seed_augment_roots(
    s: &Ims,
    ((o, anchor, bus, max_cost), rows): ((usize, i32, crate::mrt::Bus, i32), &[i32]),
    (dist, parent, heap): AugState<'_>,
) {
    for &t in rows.iter().take(10) {
        let c = (t - anchor).abs();
        if c >= max_cost {
            continue;
        }
        let Some(q) = same_bus_occupant(s, (o, bus, t)) else {
            continue;
        };
        if c < dist[q] {
            dist[q] = c;
            parent[q] = Some((None, t));
            heap.push((Reverse(c), 1, q));
        }
    }
}

// TRLC-LINKS: REQ-TC-977
/// Movable `Unit::Mem` occupant on `bus` at modulo row `t`, independent of `src`.
fn same_bus_occupant(s: &Ims, (src, bus, t): (usize, crate::mrt::Bus, i32)) -> Option<usize> {
    let sl = s.rows.mrt.at(t);
    let q = match bus {
        crate::mrt::Bus::Dm => sl.dm?,
        crate::mrt::Bus::Pm => sl.pm?,
    };
    if q == src || !movable_node(&s.rows, q) || s.rows.cx.unit(q) != Unit::Mem {
        return None;
    }
    let ok = s.rows.t[q].is_some_and(|tq| s.rows.bus_at(q, tq) == Some(bus))
        && !direct_edge_between(s, src, q);
    ok.then_some(q)
}

// TRLC-LINKS: REQ-TC-977
/// Whether any scheduling graph edge connects `a` and `b` directly.
fn direct_edge_between(s: &Ims, a: usize, b: usize) -> bool {
    s.outs[a].iter().any(|&e| s.edges[e].to == b) || s.ins[a].iter().any(|&e| s.edges[e].from == b)
}

// TRLC-LINKS: REQ-TC-977
/// Non-negative lifetime penalty of shifting memory op `q` from `tq` to `tc`.
fn mem_shift_cost(r: &Rows, (q, tq, tc): (usize, i32, i32)) -> i32 {
    if r.is_load(q) {
        (tq - tc).max(0)
    } else {
        (tc - tq).max(0)
    }
}

// TRLC-LINKS: REQ-TC-977
/// Whether `q` at `tq` currently sits on a clean unshared bus row under `Params::chains`.
fn mem_was_clean(r: &Rows, q: usize, tq: i32) -> bool {
    if !r.p.chains {
        return false;
    }
    let sl = r.mrt.at(tq);
    (sl.dm.is_none() || sl.pm.is_none()) && !wave::shares_rec_tab(r, q, tq)
}

// TRLC-LINKS: REQ-TC-977
/// Best legal shift of `q` onto a currently free `bus` row within [`MAX_AUG_SHIFT`] and `limit`.
fn best_free_step(
    s: &Ims,
    (q, bus, base_cost, limit): (usize, crate::mrt::Bus, i32, i32),
) -> Option<(i32, i32)> {
    let tq = s.rows.t[q]?;
    let (lo, hi) = s.window(q);
    let clean = mem_was_clean(&s.rows, q, tq);
    let mut best: Option<(i32, i32)> = None;
    for tc in lo.max(tq - MAX_AUG_SHIFT)..=hi.min(tq + MAX_AUG_SHIFT) {
        let cap = best.map_or(limit, |b| b.0);
        if let Some(nc) = free_step_cost(s, (q, tq, bus, clean), (tc, base_cost, cap)) {
            best = Some((nc, tc));
        }
    }
    best
}

// TRLC-LINKS: REQ-TC-977
/// Total shift cost if `q` can legally move from `tq` to free `bus` row `tc` strictly below `cap`.
fn free_step_cost(
    s: &Ims,
    (q, tq, bus, clean): (usize, i32, crate::mrt::Bus, bool),
    (tc, base_cost, cap): (i32, i32, i32),
) -> Option<i32> {
    if tc == tq || !s.rows.mrt.bus_free(tc, bus) {
        return None;
    }
    if clean && wave::shares_rec_tab(&s.rows, q, tc) {
        return None;
    }
    let nc = base_cost + mem_shift_cost(&s.rows, (q, tq, tc));
    (nc < cap && s.rows.plan_on(q, tc, bus).is_some()).then_some(nc)
}

// TRLC-LINKS: REQ-TC-977
/// Relax Dijkstra neighbors of `q`: movable same-bus memory ops sitting within `window(q)`.
fn relax_augment_neighbors(
    s: &Ims,
    (q, bus, base_cost, next_hop, limit): (usize, crate::mrt::Bus, i32, usize, i32),
    (dist, parent, heap): AugState<'_>,
) {
    let Some(tq) = s.rows.t[q] else {
        return;
    };
    let (lo, hi) = s.window(q);
    let clean = mem_was_clean(&s.rows, q, tq);
    for tc in lo.max(tq - MAX_AUG_SHIFT)..=hi.min(tq + MAX_AUG_SHIFT) {
        if tc == tq || (clean && wave::shares_rec_tab(&s.rows, q, tc)) {
            continue;
        }
        let nc = base_cost + mem_shift_cost(&s.rows, (q, tq, tc));
        if nc >= limit {
            continue;
        }
        let Some(q2) = same_bus_occupant(s, (q, bus, tc)) else {
            continue;
        };
        if nc < dist[q2] {
            dist[q2] = nc;
            parent[q2] = Some((Some(q), tc));
            heap.push((Reverse(nc), next_hop, q2));
        }
    }
}

// TRLC-LINKS: REQ-TC-977
/// Reconstruct `(op, new_cycle)` list from `o` through the augmenting chain to `t_free`.
fn reconstruct_augment(
    o: usize,
    (last, t_free): (usize, i32),
    parent: &[Option<AugParent>],
) -> AugChain {
    let mut rev: AugChain = vec![(last, t_free)];
    let mut cur = last;
    while let Some((prev, tc)) = parent[cur] {
        match prev {
            Some(p) => {
                rev.push((p, tc));
                cur = p;
            }
            None => {
                rev.push((o, tc));
                break;
            }
        }
    }
    rev.reverse();
    rev
}

// TRLC-LINKS: REQ-TC-977
/// Atomically commit augmenting chain `chain` on `bus`, rolling back cleanly if any placement
/// or edge constraint fails.
fn commit_mem_augment(s: &mut Ims, bus: crate::mrt::Bus, chain: &[(usize, i32)]) -> bool {
    let Some(&(o, _)) = chain.first() else {
        return false;
    };
    let mut snaps: Vec<Snap> = Vec::with_capacity(chain.len().saturating_sub(1));
    for &(q, _) in &chain[1..] {
        let Some(snap) = s.rows.snapshot(q) else {
            return false;
        };
        snaps.push((q, snap.0, snap.1));
    }
    for &(q, _, _) in &snaps {
        s.rows.take(q);
    }
    let ok = chain.iter().all(|&(op, t)| s.rows.put_on(op, t, bus)) && s.edges_hold();
    if ok {
        return true;
    }
    s.rows.take(o);
    rollback_snaps(s, snaps);
    false
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-917
/// Select the best fitting row from ordered candidates `rows` for newly inserted memory op `o`.
fn pick_new_mem_row(r: &Rows, o: usize, rows: &[i32]) -> Option<i32> {
    let anchor = rows[0];
    let near = |t: i32| (t - anchor).abs() <= NEW_MEM_CLEAN_RADIUS;
    let clean = rows
        .iter()
        .copied()
        .find(|&t| near(t) && r.mrt.at(t).mem_free() && r.fits(o, t));
    let safe = clean.or_else(|| {
        rows.iter()
            .copied()
            .find(|&t| near(t) && !wave::shares_rec_tab(r, o, t) && r.fits(o, t))
    });
    safe.or_else(|| rows.iter().copied().find(|&t| r.fits(o, t)))
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-917, REQ-TC-977
/// Sink any newly inserted load (and sibling loads of the same object whose earlier uses moved
/// away) as close as possible to its earliest reader so its live range stays minimal.
fn sink_new_loads(s: &mut Ims, prev: &[Option<At>]) {
    let new_objs = newly_loaded_objs(s, prev);
    for (o, at) in prev.iter().enumerate().take(s.rows.cx.g.ops.len()) {
        if should_sink_load(s, (o, at), &new_objs) {
            sink_one_load(s, o);
        }
    }
}

// TRLC-LINKS: REQ-TC-977, REQ-TC-1012
/// Objects whose loads are newly inserted (unplaced in `prev`).
fn newly_loaded_objs(s: &Ims, prev: &[Option<At>]) -> BTreeSet<usize> {
    prev.iter()
        .enumerate()
        .take(s.rows.cx.g.ops.len())
        .filter(|&(o, at)| at.is_none() && s.rows.is_node(o) && is_any_load(&s.rows, o))
        .filter_map(|(o, _)| crate::laid::obj_of(s.rows.cx, o))
        .collect()
}

// TRLC-LINKS: REQ-TC-977, REQ-TC-1012
/// Whether load node `o` is either newly inserted or a sibling load of an object in `new_objs`.
fn should_sink_load(s: &Ims, (o, at): (usize, &Option<At>), new_objs: &BTreeSet<usize>) -> bool {
    if !s.rows.is_node(o) || !is_any_load(&s.rows, o) {
        return false;
    }
    at.is_none() || crate::laid::obj_of(s.rows.cx, o).is_some_and(|ob| new_objs.contains(&ob))
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-917, REQ-TC-977
/// Move load `o` as late as possible toward its earliest reader, preferring unshared bus rows.
fn sink_one_load(s: &mut Ims, o: usize) {
    let Some(old) = s.rows.t[o] else {
        return;
    };
    let hi = s.window(o).1;
    if old >= hi {
        return;
    }
    let safe: Vec<i32> = (old + 1..=hi)
        .rev()
        .filter(|&t| !wave::shares_rec_tab(&s.rows, o, t))
        .collect();
    s.rows.move_first(o, safe);
    if s.rows.t[o] == Some(old) {
        s.rows.move_first(o, (old + 1..=hi).rev());
    }
}

// TRLC-LINKS: REQ-TC-913
/// Unplace `hops` layers of movable graph neighbors around currently unplaced nodes so
/// load-sunk or critical-path neighbors open slack for relocating displaced ops.
fn unplace_neighbor_hops(s: &mut Ims, hops: usize) {
    let n = s.rows.cx.g.ops.len();
    let mut frontier: Vec<usize> = (0..n)
        .filter(|&o| s.rows.is_node(o) && s.rows.t[o].is_none())
        .collect();
    for _ in 0..hops {
        let next = movable_neighbors(s, &frontier);
        for &o in &next {
            s.rows.take(o);
        }
        frontier = next;
    }
}

// TRLC-LINKS: REQ-TC-913
/// Distinct placed movable predecessor/successor nodes adjacent to `frontier`.
fn movable_neighbors(s: &Ims, frontier: &[usize]) -> Vec<usize> {
    let mut out = BTreeSet::new();
    for &o in frontier {
        collect_movable_adj(s, o, &mut out);
    }
    out.into_iter().collect()
}

// TRLC-LINKS: REQ-TC-913
/// Insert placed movable predecessors and successors of `o` into `out`.
fn collect_movable_adj(s: &Ims, o: usize, out: &mut BTreeSet<usize>) {
    let preds = s.ins[o].iter().map(|&e| s.edges[e].from);
    let succs = s.outs[o].iter().map(|&e| s.edges[e].to);
    for nb in preds.chain(succs) {
        if movable_node(&s.rows, nb) {
            out.insert(nb);
        }
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1012
/// Place nodes from `prev` into `s` in two passes so the chosen side wins contested rows.
fn seed_from_prev(s: &mut Ims, prev: &[Option<At>], (keep_apart, keep_forms): (bool, bool)) {
    seed_pass(s, prev, (keep_apart, keep_forms));
    seed_pass(s, prev, (!keep_apart, keep_forms));
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1012
/// Place all carried nodes whose `reads_apart_unit` equals `want_apart` when still legal.
fn seed_pass(s: &mut Ims, prev: &[Option<At>], (want_apart, keep_forms): (bool, bool)) {
    let n = s.rows.cx.g.ops.len();
    for (o, at) in prev.iter().enumerate().take(n) {
        let Some(a) = *at else {
            continue;
        };
        if s.rows.is_node(o) && reads_apart_unit(&s.rows, o) == want_apart {
            put_carried_op(s, (o, keep_forms), a);
        }
    }
}

// TRLC-LINKS: REQ-TC-913
/// Whether op `o` reads any value whose coalesced register unit is in `Params::apart`.
fn reads_apart_unit(r: &Rows, o: usize) -> bool {
    r.cx.g.ops[o]
        .srcs
        .iter()
        .any(|&v| r.apart_unit.get(r.val_units[v]).copied().unwrap_or(false))
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914, REQ-TC-1012
/// Place one carried node `o` at its previous `(t, bus, form)` if still legal under `s.rows`,
/// preserving stronger carried access forms when `keep_forms` is set.
fn put_carried_op(s: &mut Ims, (o, keep_forms): (usize, bool), (t, bus, form): At) {
    if let Some(f) = form.filter(|&f| keep_forms && f > s.rows.form_of(o)) {
        s.rows.set_form(o, f);
    }
    let ok = if s.rows.cx.unit(o) == Unit::Mem {
        s.rows.put_on(o, t, bus)
    } else {
        s.rows.put(o, t)
    };
    if !ok {
        s.rows.put(o, t);
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1011
/// For each unplaced compute node displaced by `p.apart`, first try placing it directly near its
/// carried time `prev[o]` onto a compatible solo opposite-unit row (for non-apart partners, 0
/// extra rows) or a compute-free row, else swap it with a solo same-unit op across modulo cycles.
fn swap_unplaced_with_solo(s: &mut Ims, prev: &[Option<At>]) {
    let n = s.rows.cx.g.ops.len();
    let missing: Vec<usize> = (0..n)
        .filter(|&o| s.rows.is_node(o) && s.rows.t[o].is_none())
        .collect();
    for o in missing {
        if !matches!(s.rows.cx.unit(o), Unit::Mul | Unit::Alu) {
            continue;
        }
        let Some((t1, _, _)) = prev[o] else {
            continue;
        };
        if place_displaced_direct(s, o, t1) {
            continue;
        }
        try_solo_swap_unplaced(s, o, t1);
    }
}

// TRLC-LINKS: REQ-TC-1011
/// Try placing displaced compute node `o` near its carried time `t1` onto a solo opposite-unit
/// row (when `o` is not `apart`-blocked) or a compute-free row inside `s.window(o)`.
fn place_displaced_direct(s: &mut Ims, o: usize, t1: i32) -> bool {
    let (lo, hi) = s.window(o);
    if lo > hi {
        return false;
    }
    let anchor = t1.clamp(lo, hi);
    if !reads_apart_unit(&s.rows, o) {
        let rows = repair_partner_rows(&s.rows, (o, anchor), (lo, hi));
        if put_first_holding(s, o, rows) {
            return true;
        }
    }
    let rows = solo_compute_rows(&s.rows, anchor, (lo, hi));
    put_first_holding(s, o, rows)
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1011
/// Put unplaced `o` at the first of `rows` where the edges hold (`false`, unplaced, if none).
fn put_first_holding(s: &mut Ims, o: usize, rows: Vec<i32>) -> bool {
    for t in rows {
        if s.rows.put(o, t) && s.edges_hold() {
            return true;
        }
        s.rows.take(o);
    }
    false
}

// TRLC-LINKS: REQ-TC-1011
/// Re-place any carried ops unplaced by `unplace_neighbor_hops` closest to their previous cycles
/// before `evict_remaining` runs so `Ims::iterate` does not scatter them to `lo = 0`.
fn place_carried_near_prev(s: &mut Ims, prev: &[Option<At>]) {
    let n = s.rows.cx.g.ops.len();
    let mut todo: Vec<(bool, usize, i32, crate::mrt::Bus)> = prev
        .iter()
        .enumerate()
        .take(n)
        .filter_map(|(o, at)| {
            let (t1, bus, _) = (*at)?;
            (s.rows.is_node(o) && s.rows.t[o].is_none()).then_some((
                s.rows.cx.unit(o) == Unit::Mem,
                o,
                t1,
                bus,
            ))
        })
        .collect();
    todo.sort_unstable();
    for (_, o, t1, bus) in todo {
        place_one_near_prev(s, o, (t1, bus));
    }
}

// TRLC-LINKS: REQ-TC-1011
/// Place unplaced carried node `o` at the legal row in `s.window(o)` closest to `t1` (preserving
/// its carried bus first for memory ops).
fn place_one_near_prev(s: &mut Ims, o: usize, (t1, bus): (i32, crate::mrt::Bus)) {
    let (lo, hi) = s.window(o);
    if lo > hi {
        return;
    }
    let mut rows: Vec<i32> = (lo.max(t1 - 24)..=hi.min(t1 + 24)).collect();
    rows.sort_by_key(|&t| ((t - t1).abs(), t));
    let is_mem = s.rows.cx.unit(o) == Unit::Mem;
    for t in rows {
        let placed = (is_mem && s.rows.put_on(o, t, bus)) || s.rows.put(o, t);
        if placed && s.edges_hold() {
            return;
        }
        s.rows.take(o);
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1011
/// Try placing unplaced compute node `o` onto a solo same-unit op `o2`'s modulo row while moving
/// `o2` to a modulo-equivalent cycle of `t1` (skipped when row `t1` holds an `apart` occupant).
fn try_solo_swap_unplaced(s: &mut Ims, o: usize, t1: i32) {
    if row_has_apart_compute(&s.rows, t1) {
        return;
    }
    let (lo1, hi1) = s.window(o);
    let unit = s.rows.cx.unit(o);
    let cands: Vec<usize> = (0..s.rows.cx.g.ops.len())
        .filter(|&k| is_solo_mod_cand(&s.rows, (o, unit, k), (lo1, hi1)))
        .take(SWAP_TRY_CAP)
        .collect();
    for o2 in cands {
        if swap_unplaced_with_op(s, (o, t1), o2) {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-1011
/// Whether modulo row `t` currently holds any compute op reading an `apart` value.
fn row_has_apart_compute(r: &Rows, t: i32) -> bool {
    let sl = r.mrt.at(t);
    [sl.mul, sl.alu]
        .into_iter()
        .flatten()
        .any(|x| reads_apart_unit(r, x))
}

// TRLC-LINKS: REQ-TC-1011
/// Whether solo packable same-unit op `k` has some modulo-equivalent cycle inside `lo..=hi`.
fn is_solo_mod_cand(r: &Rows, (o, unit, k): (usize, Unit, usize), (lo, hi): (i32, i32)) -> bool {
    if k == o || !movable_node(r, k) || r.cx.unit(k) != unit {
        return false;
    }
    let solo = r.cx.roles[k].is_some() && partner_of(r, k).is_none();
    solo && r.t[k].is_some_and(|t2| nearest_mod_in(t2, r.ii, (lo, hi)).is_some())
}

// TRLC-LINKS: REQ-TC-1011
/// Cycle congruent to `target` modulo `ii` inside `lo..=hi` closest to `target` (`None` if none).
pub(super) fn nearest_mod_in(target: i32, ii: i32, (lo, hi): (i32, i32)) -> Option<i32> {
    if lo > hi || ii <= 0 {
        return None;
    }
    let q = target.rem_euclid(ii);
    let first = lo + (q - lo.rem_euclid(ii)).rem_euclid(ii);
    if first > hi {
        return None;
    }
    let k_best = ((target - first) as f64 / ii as f64).round() as i32;
    let max_k = (hi - first) / ii;
    let k = k_best.clamp(0, max_k);
    Some(first + k * ii)
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1011
/// Execute one tentative swap between unplaced compute node `o` (from `t1`) and placed solo `o2`
/// across modulo-equivalent cycles of `t1` and `t2`.
fn swap_unplaced_with_op(s: &mut Ims, (o, t1): (usize, i32), o2: usize) -> bool {
    let ii = s.rows.ii;
    let Some(t1_for_o2) = nearest_mod_in(t1, ii, s.window(o2)) else {
        return false;
    };
    let Some((t2, c2)) = s.rows.snapshot(o2) else {
        return false;
    };
    let Some(t2_for_o) = nearest_mod_in(t2, ii, s.window(o)) else {
        return false;
    };
    s.rows.take(o2);
    if s.rows.put(o, t2_for_o) && s.rows.put(o2, t1_for_o2) && s.edges_hold() {
        return true;
    }
    s.rows.take(o);
    s.rows.restore(o2, t2, c2);
    false
}

// TRLC-LINKS: REQ-TC-1011
/// 2-step packed-partner displacement for unplaced compute op `o` (from `t1`) whose narrow
/// window contains only packed pairs: swaps `o` into a packed same-unit op `o2`'s slot and
/// relocates `o2` (for non-apart `o`) or `o2`'s partner `p2` (for `apart` `o`) into its wider
/// window.
fn try_packed_swap_unplaced(s: &mut Ims, o: usize, t1: i32) {
    let (lo, hi) = s.window(o);
    if lo > hi {
        return;
    }
    let unit = s.rows.cx.unit(o);
    let is_apart = reads_apart_unit(&s.rows, o);
    if is_apart && row_has_apart_compute(&s.rows, t1) {
        return;
    }
    let cands = packed_mod_cands(&s.rows, (o, unit), (lo, hi));
    for o2 in cands {
        let ok = if is_apart {
            packed_swap_apart_one(s, (o, t1), o2)
        } else {
            packed_swap_non_apart_one(s, o, o2)
        };
        if ok {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-1011
/// Placed packed same-unit ops `k` with a modulo-equivalent cycle inside `lo..=hi`, capped at
/// [`SWAP_TRY_CAP`].
fn packed_mod_cands(r: &Rows, (o, unit): (usize, Unit), (lo, hi): (i32, i32)) -> Vec<usize> {
    (0..r.cx.g.ops.len())
        .filter(|&k| k != o && movable_node(r, k) && r.cx.unit(k) == unit)
        .filter(|&k| {
            partner_of(r, k).is_some()
                && r.t[k].is_some_and(|t2| nearest_mod_in(t2, r.ii, (lo, hi)).is_some())
        })
        .take(SWAP_TRY_CAP)
        .collect()
}

// TRLC-LINKS: REQ-TC-1011
/// Move non-apart `o` into packed same-unit op `o2`'s slot and relocate `o2` into a solo/empty
/// row in `o2`'s own window, rolling back cleanly on failure.
fn packed_swap_non_apart_one(s: &mut Ims, o: usize, o2: usize) -> bool {
    let Some((t2, c2)) = s.rows.snapshot(o2) else {
        return false;
    };
    let Some(t2_for_o) = nearest_mod_in(t2, s.rows.ii, s.window(o)) else {
        return false;
    };
    s.rows.take(o2);
    if s.rows.put(o, t2_for_o) && s.edges_hold() && place_displaced_direct(s, o2, t2) {
        return true;
    }
    s.rows.take(o);
    s.rows.take(o2);
    s.rows.restore(o2, t2, c2);
    false
}

// TRLC-LINKS: REQ-TC-1011
/// Put `apart` op `o` solo at packed same-unit op `o2`'s row, move `o2` to `t1` (packing with
/// `o`'s former partner), and relocate `o2`'s former partner `p2` into a solo/empty row.
fn packed_swap_apart_one(s: &mut Ims, (o, t1): (usize, i32), o2: usize) -> bool {
    let Some(p2) = partner_of(&s.rows, o2) else {
        return false;
    };
    if !movable_node(&s.rows, p2) {
        return false;
    }
    let (Some((t2, c2)), Some((tp, cp))) = (s.rows.snapshot(o2), s.rows.snapshot(p2)) else {
        return false;
    };
    let ii = s.rows.ii;
    let (Some(t2_o), Some(t1_o2)) = (
        nearest_mod_in(t2, ii, s.window(o)),
        nearest_mod_in(t1, ii, s.window(o2)),
    ) else {
        return false;
    };
    s.rows.take(o2);
    s.rows.take(p2);
    let ok = s.rows.put(o, t2_o) && s.rows.put(o2, t1_o2) && settle_displaced(s, (p2, tp));
    if ok {
        return true;
    }
    s.rows.take(o);
    s.rows.take(o2);
    s.rows.take(p2);
    s.rows.restore(o2, t2, c2);
    s.rows.restore(p2, tp, cp);
    false
}

// TRLC-LINKS: REQ-TC-1011
/// Whether the edges hold and displaced `p` then finds a solo/empty row near `t`.
fn settle_displaced(s: &mut Ims, (p, t): (usize, i32)) -> bool {
    s.edges_hold() && place_displaced_direct(s, p, t)
}

// TRLC-LINKS: REQ-TC-913
/// Whether repair reached 1-register headroom or hit its deterministic evaluation budget.
fn done_repairing(st: &RepairState) -> bool {
    if eval::has_headroom(st.report.score) || st.evals >= MAX_EVALS {
        return true;
    }
    if st.report.file_excess > 40 && st.evals >= FAR_OVER_EVALS {
        return true;
    }
    eval::fits_color_bounds(st.report.score) && st.evals >= HEADROOM_EVALS
}

// TRLC-LINKS: REQ-TC-913
/// Execute one pass of targeted group unpacking/swaps, single-op row moves, and pair moves;
/// returns `true` if any move strictly improved `st.report.score`.
fn run_pass(s: &mut Ims, st: &mut RepairState) -> bool {
    let before = st.report.score;
    if st.report.grp_excess > 0 {
        try_group_repairs(s, st);
    }
    if !done_repairing(st) {
        try_single_moves(s, st);
    }
    if !done_repairing(st) {
        try_pair_moves(s, st);
    }
    st.report.score < before
}

// TRLC-LINKS: REQ-TC-913
/// Re-evaluate `s` after a tentative move: accepts and updates `st` on strict improvement,
/// else restores `st.hints` and returns `false`.
fn accept_if_better(s: &mut Ims, st: &mut RepairState) -> bool {
    st.evals += 1;
    orient::refresh_hints(s);
    let rep = eval::evaluate(s);
    if rep.score < st.report.score {
        st.report = rep;
        st.hints = s.rows.orient_hints();
        return true;
    }
    s.rows.set_orient_hints(st.hints.clone());
    false
}

// TRLC-LINKS: REQ-TC-913
/// Restore every snapshotted node in two phases (take all, then restore all) so swaps cannot collide.
pub(super) fn rollback_snaps(s: &mut Ims, snaps: Vec<Snap>) {
    for &(o, _, _) in &snaps {
        s.rows.take(o);
    }
    for (o, old, claims) in snaps {
        s.rows.restore(o, old, claims);
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Unshare dual-bus `DM`+`PM` rows one op at a time after repair, keeping every move that
/// does not worsen `(conflicts, file_excess + grp_excess)` so `REC`/`SCRATCH`/`TAB-DM` keep
/// `Reach::Imm6` without ever increasing register overflow.
fn keep_clean_tabs(s: &mut Ims, st: &mut RepairState) {
    let n = s.rows.cx.g.ops.len();
    let shared: Vec<usize> = (0..n)
        .filter(|&o| s.rows.is_node(o) && is_shared_mem(&s.rows, o))
        .collect();
    for o in shared {
        unshare_one_mem(s, o, st);
    }
}

// TRLC-LINKS: REQ-TC-914
/// Whether memory op `o` shares a modulo row with an access on the other bus (or is a DM `TAB`).
fn is_shared_mem(r: &Rows, o: usize) -> bool {
    if r.cx.unit(o) != Unit::Mem {
        return false;
    }
    let Some(t) = r.t[o] else {
        return false;
    };
    let sl = r.mrt.at(t);
    if sl.dm.is_some() && sl.pm.is_some() {
        return true;
    }
    wave::is_flex_table(r, o) && r.bus_at(o, t) != Some(crate::mrt::Bus::Pm)
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Try moving one shared memory op `o` to the nearest memory-free row in its `[lo, hi]` window
/// (taking `o` before querying `plan_on` so full PM cache sets see `o`'s freed slot), keeping
/// the move if `(conflicts, excess)` does not worsen.
fn unshare_one_mem(s: &mut Ims, o: usize, st: &mut RepairState) {
    let Some((old, claims)) = s.rows.snapshot(o) else {
        return;
    };
    let (lo, hi) = s.window(o);
    let bus = if wave::is_flex_table(&s.rows, o) && wave::pm_has_room(&s.rows) {
        crate::mrt::Bus::Pm
    } else {
        s.rows.bus_at(o, old).unwrap_or(crate::mrt::Bus::Dm)
    };
    s.rows.take(o);
    let cand: Vec<i32> = wave::nearest_rows(old, lo, hi)
        .into_iter()
        .filter(|&t| s.rows.mrt.at(t).mem_free() && s.rows.plan_on(o, t, bus).is_some())
        .take(6)
        .collect();
    for t in cand {
        if try_clean_taken_move(s, o, ((t, bus), st)) {
            return;
        }
    }
    s.rows.restore(o, old, claims);
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Whether `new` score is acceptable for a non-worsening unshare move from `cur`.
fn clean_score_ok(new: EvalScore, cur: EvalScore) -> bool {
    if new.0 > cur.0 || new.1 > cur.1 {
        return false;
    }
    !eval::fits_color_bounds(cur) || new.3 <= cur.3
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Place already-taken `o` at `(t, bus)` and accept if edges hold and pressure does not worsen.
fn try_clean_taken_move(
    s: &mut Ims,
    o: usize,
    ((t, bus), st): ((i32, crate::mrt::Bus), &mut RepairState),
) -> bool {
    if s.rows.put_on(o, t, bus) && s.edges_hold() {
        orient::refresh_hints(s);
        let rep = eval::evaluate(s);
        if clean_score_ok(rep.score, st.report.score) {
            st.report = rep;
            st.hints = s.rows.orient_hints();
            return true;
        }
        s.rows.set_orient_hints(st.hints.clone());
    }
    s.rows.take(o);
    false
}

// TRLC-LINKS: REQ-TC-913
/// Relieve MF role-group overflows by atomically unpacking all packed readers of a hot
/// group-bound value, or individually unpacking/swapping packed readers with solo ops.
fn try_group_repairs(s: &mut Ims, st: &mut RepairState) {
    let vals = hot_group_vals(&st.report);
    for val in vals {
        if st.report.grp_excess == 0 || done_repairing(st) {
            break;
        }
        let ops = packed_readers(s, val);
        if ops.len() > 1 && try_unpack_all_readers(s, &ops, st) {
            continue;
        }
        try_unpack_or_swap_ops(s, &ops, st);
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1011
/// Try unpacking or solo-swapping individual packed readers of one hot value.
fn try_unpack_or_swap_ops(s: &mut Ims, ops: &[usize], st: &mut RepairState) {
    for &o in ops {
        if st.report.grp_excess == 0 || done_repairing(st) {
            break;
        }
        if try_unpack_op(s, o, st) || try_swap_with_solo(s, o, st) {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-913
/// Atomically unpack ALL packed readers of a multi-reader value (moving each reader or its
/// partner to a compute-free row or swapping with a solo op) before evaluating once.
fn try_unpack_all_readers(s: &mut Ims, ops: &[usize], st: &mut RepairState) -> bool {
    let mut snaps: Vec<Snap> = Vec::new();
    let mut touched = BTreeSet::new();
    let all_ok = ops
        .iter()
        .all(|&o| unpack_one_recorded(s, o, (&mut snaps, &mut touched)));
    if all_ok && s.edges_hold() && accept_if_better(s, st) {
        return true;
    }
    rollback_snaps(s, snaps);
    false
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1011
/// Move `o`'s partner onto a compute-free or solo opposite-unit row, or `o` onto a compute-free
/// row (recording snapshots for atomic rollback).
fn unpack_one_recorded(
    s: &mut Ims,
    o: usize,
    (snaps, touched): (&mut Vec<Snap>, &mut BTreeSet<usize>),
) -> bool {
    let Some(partner) = partner_of(&s.rows, o) else {
        return true;
    };
    move_unpack_recorded(s, (partner, true), (snaps, touched))
        || move_unpack_recorded(s, (o, false), (snaps, touched))
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1011
/// Relocate movable node `o` to a compute-free row (or solo opposite-unit row when `allow_repair`)
/// in `[lo, hi]`, recording its snapshot for rollback.
fn move_unpack_recorded(
    s: &mut Ims,
    (o, allow_repair): (usize, bool),
    (snaps, touched): (&mut Vec<Snap>, &mut BTreeSet<usize>),
) -> bool {
    if !movable_node(&s.rows, o) {
        return false;
    }
    let Some((old, claims)) = s.rows.snapshot(o) else {
        return false;
    };
    let win = s.window(o);
    let mut rows = solo_compute_rows(&s.rows, old, win);
    if allow_repair {
        rows.extend(repair_partner_rows(&s.rows, (o, old), win));
    }
    s.rows.take(o);
    if !put_first_holding(s, o, rows) {
        s.rows.restore(o, old, claims);
        return false;
    }
    if touched.insert(o) {
        snaps.push((o, old, claims));
    }
    true
}

// TRLC-LINKS: REQ-TC-913
/// Longest-lived values bound to overloaded MF groups across the hottest group rows.
fn hot_group_vals(rep: &EvalReport) -> Vec<usize> {
    let mut picks: Vec<(u32, usize)> = Vec::new();
    let mut seen = BTreeSet::new();
    for &(g, q) in rep.hot_grp_rows.iter().take(4) {
        collect_group_row_vals(rep, (g, q), (&mut seen, &mut picks));
    }
    picks.sort_by_key(|&(life, val)| (Reverse(life), val));
    picks
        .into_iter()
        .take(UNIT_TRY_CAP)
        .map(|(_, v)| v)
        .collect()
}

// TRLC-LINKS: REQ-TC-913
/// Append unseen units bound to group `g` live on row `q` into `picks`.
fn collect_group_row_vals(
    rep: &EvalReport,
    (g, q): (usize, usize),
    (seen, picks): (&mut BTreeSet<usize>, &mut Vec<(u32, usize)>),
) {
    for u in rep.units.iter().filter(|u| u.bound_group == Some(g)) {
        if eval::has_row(&u.cells, q) && seen.insert(u.val) {
            picks.push((u.life, u.val));
        }
    }
}

// TRLC-LINKS: REQ-TC-913
/// Placed compute ops currently in a packed `(Mul, Alu)` pair reading `val`'s register unit.
pub(super) fn packed_readers(s: &Ims, val: usize) -> Vec<usize> {
    let r = &s.rows;
    let target = r.val_units[val];
    let mut ops: Vec<usize> = (0..r.cx.g.ops.len())
        .filter(|&o| r.cx.g.ops[o].srcs.iter().any(|&v| r.val_units[v] == target))
        .map(|o| r.node_of(o).0)
        .filter(|&o| partner_of(r, o).is_some())
        .collect();
    ops.sort_unstable();
    ops.dedup();
    ops
}

// TRLC-LINKS: REQ-TC-913
/// Opposite MF compute op sharing `o`'s modulo row, if `o` is currently packed.
pub(super) fn partner_of(r: &Rows, o: usize) -> Option<usize> {
    let t = r.t[o]?;
    let sl = r.mrt.at(t);
    match r.cx.unit(o) {
        Unit::Mul if sl.mul == Some(o) => sl.alu,
        Unit::Alu if sl.alu == Some(o) => sl.mul,
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1011
/// Try unpacking packed op `o` by moving its partner to a compute-free row, re-pairing its
/// partner onto a solo opposite-unit row (when near register capacity, `file_excess <= 24`), or
/// moving `o` itself to a compute-free row.
fn try_unpack_op(s: &mut Ims, o: usize, st: &mut RepairState) -> bool {
    let Some(partner) = partner_of(&s.rows, o) else {
        return false;
    };
    move_to_solo_row(s, partner, st)
        || repair_row_near_cap(s, partner, st)
        || move_to_solo_row(s, o, st)
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1011
/// Re-pair `partner` onto a solo opposite-unit row only when near register capacity
/// (`file_excess <= 24`).
fn repair_row_near_cap(s: &mut Ims, partner: usize, st: &mut RepairState) -> bool {
    st.report.file_excess <= 24 && move_to_repair_row(s, partner, st)
}

// TRLC-LINKS: REQ-TC-1011
/// Try re-pairing movable node `o` onto a row holding a solo opposite-unit op (unpacking `o`'s
/// former partner in a single 1-op move at zero extra compute rows).
fn move_to_repair_row(s: &mut Ims, o: usize, st: &mut RepairState) -> bool {
    if !movable_node(&s.rows, o) {
        return false;
    }
    let Some((old, claims)) = s.rows.snapshot(o) else {
        return false;
    };
    let cand = repair_partner_rows(&s.rows, (o, old), s.window(o));
    try_move_rows(s, (o, old, claims), (&cand, st))
}

// TRLC-LINKS: REQ-TC-1011
/// Nearest rows in `lo..=hi` (within `±24` of `old`) holding a solo opposite-unit op that `o`
/// can pair with, ordered closest to `old` (checking `fits` only on top candidates).
pub(super) fn repair_partner_rows(
    r: &Rows,
    (o, old): (usize, i32),
    (lo, hi): (i32, i32),
) -> Vec<i32> {
    let unit = r.cx.unit(o);
    let rlo = lo.max(old - 24);
    let rhi = hi.min(old + 24);
    let mut cands: Vec<i32> = (rlo..=rhi)
        .filter(|&t| {
            if t == old {
                return false;
            }
            let sl = r.mrt.at(t);
            match unit {
                Unit::Mul => sl.mul.is_none() && sl.alu.is_some(),
                Unit::Alu => sl.alu.is_none() && sl.mul.is_some(),
                _ => false,
            }
        })
        .collect();
    cands.sort_by_key(|&t| ((t - old).abs(), t));
    cands
        .into_iter()
        .filter(|&t| r.fits(o, t))
        .take(8)
        .collect()
}

// TRLC-LINKS: REQ-TC-913
/// Try moving placed node `o` to a compute-free row in its `[lo, hi]` window (nearest first).
fn move_to_solo_row(s: &mut Ims, o: usize, st: &mut RepairState) -> bool {
    if !movable_node(&s.rows, o) {
        return false;
    }
    let Some((old, claims)) = s.rows.snapshot(o) else {
        return false;
    };
    let cand = solo_compute_rows(&s.rows, old, s.window(o));
    try_move_rows(s, (o, old, claims), (&cand, st))
}

// TRLC-LINKS: REQ-TC-913
/// Compute-free rows in `lo..=hi` (excluding `old`), ordered closest to `old`.
pub(super) fn solo_compute_rows(r: &Rows, old: i32, (lo, hi): (i32, i32)) -> Vec<i32> {
    let mut rows: Vec<i32> = (lo..=hi)
        .filter(|&t| t != old && r.mrt.at(t).mul.is_none() && r.mrt.at(t).alu.is_none())
        .collect();
    rows.sort_by_key(|&t| ((t - old).abs(), t));
    rows.truncate(ROW_TRY_CAP);
    rows
}

// TRLC-LINKS: REQ-TC-913
/// Try swapping packed op `o` (or its partner) with a solo same-unit op, unbinding `o` at 0 rows.
fn try_swap_with_solo(s: &mut Ims, o: usize, st: &mut RepairState) -> bool {
    if swap_one_with_solo(s, o, st) {
        return true;
    }
    partner_of(&s.rows, o).is_some_and(|p| swap_one_with_solo(s, p, st))
}

// TRLC-LINKS: REQ-TC-913
/// Try swapping packed compute node `o` with a solo same-unit op inside `o`'s window.
fn swap_one_with_solo(s: &mut Ims, o: usize, st: &mut RepairState) -> bool {
    if !movable_node(&s.rows, o) {
        return false;
    }
    let Some(t1) = s.rows.t[o] else {
        return false;
    };
    let candidates = solo_same_unit(&s.rows, o, s.window(o));
    for o2 in candidates {
        if st.evals >= MAX_EVALS {
            break;
        }
        if try_swap_pair(s, (o, t1, o2), st) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-913
/// Solo placed compute ops of the same unit as `o` whose current row lies in `lo..=hi`.
pub(super) fn solo_same_unit(r: &Rows, o: usize, (lo, hi): (i32, i32)) -> Vec<usize> {
    let unit = r.cx.unit(o);
    let mut out: Vec<usize> = (0..r.cx.g.ops.len())
        .filter(|&k| is_solo_swap_cand(r, (o, unit, k), (lo, hi)))
        .collect();
    out.truncate(SWAP_TRY_CAP);
    out
}

// TRLC-LINKS: REQ-TC-913
/// Whether op `k` is a solo packable compute op of `unit` (other than `o`) inside `lo..=hi`.
fn is_solo_swap_cand(r: &Rows, (o, unit, k): (usize, Unit, usize), (lo, hi): (i32, i32)) -> bool {
    if k == o || !movable_node(r, k) || r.cx.unit(k) != unit {
        return false;
    }
    let solo = r.cx.roles[k].is_some() && partner_of(r, k).is_none();
    solo && r.t[k].is_some_and(|t| t >= lo && t <= hi)
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-1011
/// Attempt swapping `o` (at `t1`) and `o2` (at `t2`) across modulo-equivalent cycles, keeping on gain.
fn try_swap_pair(s: &mut Ims, (o, t1, o2): (usize, i32, usize), st: &mut RepairState) -> bool {
    let Some(t1_for_o2) = nearest_mod_in(t1, s.rows.ii, s.window(o2)) else {
        return false;
    };
    let (Some((_, c1)), Some((t2, c2))) = (s.rows.snapshot(o), s.rows.snapshot(o2)) else {
        return false;
    };
    s.rows.take(o);
    s.rows.take(o2);
    let placed = s.rows.put(o, t2) && s.rows.put(o2, t1_for_o2) && s.edges_hold();
    if placed && accept_if_better(s, st) {
        return true;
    }
    rollback_snaps(s, vec![(o, t1, c1), (o2, t2, c2)]);
    false
}

// TRLC-LINKS: REQ-TC-913
/// Shorten hot lifetimes on over-capacity file or group rows via single-op local row moves.
fn try_single_moves(s: &mut Ims, st: &mut RepairState) {
    let targets = hot_unit_targets(&st.report);
    for (prod_op, last_reader) in targets {
        if done_repairing(st) {
            break;
        }
        try_single_unit(s, (prod_op, last_reader), st);
    }
}

// TRLC-LINKS: REQ-TC-913
/// Try pushing `prod_op` later and pulling `last_reader` earlier for one hot unit.
fn try_single_unit(
    s: &mut Ims,
    (prod_op, last_reader): (Option<usize>, Option<usize>),
    st: &mut RepairState,
) {
    if let Some(p) = prod_op {
        try_shift_single(s, (p, true), st);
    }
    if !done_repairing(st) {
        if let Some(r) = last_reader {
            try_shift_single(s, (r, false), st);
        }
    }
}

// TRLC-LINKS: REQ-TC-913
/// `(prod_op, last_reader)` pairs of the longest-lived units crossing the hottest rows.
fn hot_unit_targets(rep: &EvalReport) -> Vec<(Option<usize>, Option<usize>)> {
    let hot_rows = pick_hot_rows(rep);
    let mut picks: Vec<(u32, usize)> = Vec::new();
    let mut seen = BTreeSet::new();
    for q in hot_rows {
        collect_row_units(rep, q, (&mut seen, &mut picks));
    }
    picks.sort_by_key(|&(life, i)| (Reverse(life), i));
    picks
        .into_iter()
        .take(UNIT_TRY_CAP)
        .map(|(_, i)| (rep.units[i].prod_op, rep.units[i].last_reader))
        .collect()
}

// TRLC-LINKS: REQ-TC-913
/// Append unseen units live on row `q` into `picks`.
fn collect_row_units(
    rep: &EvalReport,
    q: usize,
    (seen, picks): (&mut BTreeSet<usize>, &mut Vec<(u32, usize)>),
) {
    for (i, u) in rep.units.iter().enumerate() {
        if eval::has_row(&u.cells, q) && seen.insert(i) {
            picks.push((u.life, i));
        }
    }
}

// TRLC-LINKS: REQ-TC-913
/// Top 4 over-capacity modulo rows (file overflow, else group overflow, else exact-cap file rows).
fn pick_hot_rows(rep: &EvalReport) -> Vec<usize> {
    let mut rows: Vec<usize> = if rep.file_excess > 0 {
        rep.hot_file_rows.iter().take(4).copied().collect()
    } else if rep.grp_excess > 0 {
        rep.hot_grp_rows.iter().take(4).map(|&(_, q)| q).collect()
    } else {
        rep.tight_file_rows.iter().take(4).copied().collect()
    };
    rows.sort_unstable();
    rows.dedup();
    rows
}

// TRLC-LINKS: REQ-TC-913
/// Try moving single node `o` later (`later = true`) or earlier (`later = false`) in `[lo, hi]`.
fn try_shift_single(s: &mut Ims, (o, later): (usize, bool), st: &mut RepairState) -> bool {
    let node = s.rows.node_of(o).0;
    if !movable_node(&s.rows, node) {
        return false;
    }
    let Some((old, claims)) = s.rows.snapshot(node) else {
        return false;
    };
    let (lo, hi) = s.window(node);
    let cand = directional_rows(&s.rows, (node, old, later), (lo, hi));
    try_move_rows(s, (node, old, claims), (&cand, st))
}

// TRLC-LINKS: REQ-TC-913
/// Candidate rows in `[lo, hi]` strictly after (`later = true`, furthest first) or strictly
/// before (`later = false`, earliest first) `old`, preferring `REC`/`TAB`-clean rows first.
pub(super) fn directional_rows(
    r: &Rows,
    (o, old, later): (usize, i32, bool),
    (lo, hi): (i32, i32),
) -> Vec<i32> {
    let mut rows: Vec<i32> = if later {
        (old + 1..=hi).rev().collect()
    } else {
        (lo..old).collect()
    };
    rows.sort_by_key(|&t| wave::shares_rec_tab(r, o, t));
    rows.truncate(ROW_TRY_CAP);
    rows
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Preserved bus of memory op `o` at `t` when `chains` is active (preventing post-addressing
/// register repair from flipping a hot `TAB_pm` back onto DM or undoing a `TAB_pm -> TAB_dm`).
fn mem_bus(r: &Rows, o: usize, t: i32) -> Option<crate::mrt::Bus> {
    (r.p.chains && r.cx.unit(o) == Unit::Mem)
        .then(|| r.bus_at(o, t))
        .flatten()
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Place `o` at `t`, preserving `bus` when set.
fn put_with_bus(s: &mut Ims, (o, t, bus): ShiftTarget) -> bool {
    match bus {
        Some(b) => s.rows.put_on(o, t, b),
        None => s.rows.put(o, t),
    }
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Try moving `o` to each row in `cand`; keeps the first strictly improving move, else restores.
fn try_move_rows(
    s: &mut Ims,
    (o, old, claims): Snap,
    (cand, st): (&[i32], &mut RepairState),
) -> bool {
    if cand.is_empty() {
        return false;
    }
    let bus = mem_bus(&s.rows, o, old);
    s.rows.take(o);
    for &t in cand {
        if st.evals >= MAX_EVALS {
            break;
        }
        if !put_with_bus(s, (o, t, bus)) {
            continue;
        }
        if s.edges_hold() && accept_if_better(s, st) {
            return true;
        }
        s.rows.take(o);
    }
    s.rows.restore(o, old, claims);
    false
}

// TRLC-LINKS: REQ-TC-913
/// Shift tightly coupled `(producer, consumer)` pairs together across hot rows when single-op
/// moves are blocked by tight 1-cycle latency edges or short chains sitting over a bottleneck.
fn try_pair_moves(s: &mut Ims, st: &mut RepairState) {
    let pairs = hot_pair_targets(s, &st.report);
    for (a, b, later) in pairs {
        if done_repairing(st) {
            break;
        }
        try_shift_pair(s, (a, b, later), st);
    }
}

// TRLC-LINKS: REQ-TC-913
/// Build `(op_a, op_b, prefer_later)` pairs from units crossing hot rows.
fn hot_pair_targets(s: &Ims, rep: &EvalReport) -> Vec<(usize, usize, bool)> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for q in pick_hot_rows(rep).into_iter().take(3) {
        for u in rep.units.iter().filter(|u| eval::has_row(&u.cells, q)) {
            collect_unit_pairs(s, u, (&mut seen, &mut out));
        }
    }
    out.truncate(UNIT_TRY_CAP);
    out
}

// TRLC-LINKS: REQ-TC-913
/// Extract candidate movable op pairs for one hot unit `u`.
pub(super) fn collect_unit_pairs(s: &Ims, u: &UnitInfo, (seen, out): PairAcc<'_>) {
    collect_short_span_pair(s, u, (seen, out));
    let succ_pair = u
        .prod_op
        .map(|p| s.rows.node_of(p).0)
        .and_then(|p| Some((p, tight_succ(s, p)?)));
    if let Some((p, succ)) = succ_pair {
        push_pair(seen, out, (p, succ, true));
    }
    let pred_pair = u
        .last_reader
        .map(|r| s.rows.node_of(r).0)
        .and_then(|r| Some((tight_pred(s, r)?, r)));
    if let Some((pred, r)) = pred_pair {
        push_pair(seen, out, (pred, r, false));
    }
}

// TRLC-LINKS: REQ-TC-913
/// Add both slide directions for a short-lived `(prod, reader)` pair crossing a hot row.
fn collect_short_span_pair(s: &Ims, u: &UnitInfo, (seen, out): PairAcc<'_>) {
    let (Some(p), Some(r)) = (u.prod_op, u.last_reader) else {
        return;
    };
    let (pn, rn) = (s.rows.node_of(p).0, s.rows.node_of(r).0);
    if pn != rn && u.e - u.w <= 8 {
        push_pair(seen, out, (pn, rn, false));
        push_pair(seen, out, (pn, rn, true));
    }
}

// TRLC-LINKS: REQ-TC-913
/// Deduplicate and push `(a, b, later)` into `out`.
fn push_pair(
    seen: &mut BTreeSet<(usize, usize, bool)>,
    out: &mut Vec<(usize, usize, bool)>,
    item: (usize, usize, bool),
) {
    if seen.insert(item) {
        out.push(item);
    }
}

// TRLC-LINKS: REQ-TC-913
/// First successor node blocking `o` at its upper window bound `hi`.
fn tight_succ(s: &Ims, o: usize) -> Option<usize> {
    let hi = s.window(o).1;
    let ii = s.rows.ii;
    s.outs[o].iter().map(|&e| s.edges[e]).find_map(|e| {
        let to = s.rows.t[e.to]?;
        let lim = to + e.dist as i32 * ii - e.lat;
        (lim == hi && e.to != o && movable_node(&s.rows, e.to)).then_some(e.to)
    })
}

// TRLC-LINKS: REQ-TC-913
/// First predecessor node blocking `o` at its lower window bound `lo`.
fn tight_pred(s: &Ims, o: usize) -> Option<usize> {
    let lo = s.window(o).0;
    let ii = s.rows.ii;
    s.ins[o].iter().map(|&e| s.edges[e]).find_map(|e| {
        let from = s.rows.t[e.from]?;
        let lim = from + e.lat - e.dist as i32 * ii;
        (lim == lo && e.from != o && movable_node(&s.rows, e.from)).then_some(e.from)
    })
}

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Jointly shift `(a, b)` by small offsets in the chosen direction, keeping the first improvement.
fn try_shift_pair(s: &mut Ims, (a, b, later): (usize, usize, bool), st: &mut RepairState) -> bool {
    if !both_movable(&s.rows, a, b) {
        return false;
    }
    let (Some((ta, ca)), Some((tb, cb))) = (s.rows.snapshot(a), s.rows.snapshot(b)) else {
        return false;
    };
    let (ba, bb) = (mem_bus(&s.rows, a, ta), mem_bus(&s.rows, b, tb));
    let deltas: [i32; 4] = if later {
        [1, 2, 3, 4]
    } else {
        [-1, -2, -3, -4]
    };
    s.rows.take(a);
    s.rows.take(b);
    for d in deltas {
        if st.evals >= MAX_EVALS {
            break;
        }
        if try_place_shifted_pair(s, ((a, ta + d, ba), (b, tb + d, bb)), st) {
            return true;
        }
    }
    rollback_snaps(s, vec![(a, ta, ca), (b, tb, cb)]);
    false
}

// TRLC-LINKS: REQ-TC-913
/// Whether `a` and `b` are distinct movable nodes.
pub(super) fn both_movable(r: &Rows, a: usize, b: usize) -> bool {
    a != b && movable_node(r, a) && movable_node(r, b)
}

/// Shifted node target `(node, new_row, preserved_bus)`.
type ShiftTarget = (usize, i32, Option<crate::mrt::Bus>);

// TRLC-LINKS: REQ-TC-913, REQ-TC-914
/// Attempt placing taken nodes `a` at `na` and `b` at `nb`, evaluating and reverting on reject.
fn try_place_shifted_pair(
    s: &mut Ims,
    ((a, na, ba), (b, nb, bb)): (ShiftTarget, ShiftTarget),
    st: &mut RepairState,
) -> bool {
    let in_win = in_static_window(s, a, na) && in_static_window(s, b, nb);
    let ok = in_win && put_with_bus(s, (a, na, ba)) && put_with_bus(s, (b, nb, bb));
    if ok && s.edges_hold() && accept_if_better(s, st) {
        return true;
    }
    s.rows.take(a);
    s.rows.take(b);
    false
}

// TRLC-LINKS: REQ-TC-913
/// Whether time `t` lies inside node `o`'s static `[est, lst]` bounds.
pub(super) fn in_static_window(s: &Ims, o: usize, t: i32) -> bool {
    t >= s.est[o] && t <= s.lst[o]
}

// TRLC-LINKS: REQ-TC-913
/// Whether node `o` may be relocated by local register repair (placed, not guard/call).
pub(super) fn movable_node(r: &Rows, o: usize) -> bool {
    r.is_node(o) && r.t[o].is_some() && r.cx.unit(o) != Unit::Call
}
