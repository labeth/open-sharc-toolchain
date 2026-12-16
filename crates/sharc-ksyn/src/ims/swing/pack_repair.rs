// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Zero-empty-row register-pressure compaction on packed schedules under `KSYN_SWING`
//! (REQ-TC-971): accelerates cyclic live-register tracking across coalesced register units
//! and reduces MaxLive and excess lifetimes at zero empty compute rows via load/store
//! tightening, same-unit compute swaps, whole-pair row swaps, same-bus memory swaps, and
//! atomic short-chain pull/push swaps.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::eval::{self, EvalReport};
use super::repair::{both_movable, movable_node, partner_of, rollback_snaps, Snap};
use super::{orient, wave};
use crate::ims::{early, Ims};
use crate::ir::{Kind, Unit};
use crate::mrt::Bus;
use crate::rows::Rows;

/// Maximum compaction rounds over one packed schedule.
const MAX_COMPACT_ROUNDS: usize = 12;
/// Maximum hot excess-lifetime units examined per chain-pull/push pass.
const CHAIN_UNIT_CAP: usize = 24;
/// Maximum nodes in one atomic pull/push chain move.
const MAX_CHAIN_LEN: usize = 10;
/// Maximum cycle spread from chain root to include tightly coupled chain members.
const CHAIN_SPAN_LIMIT: i32 = 32;
/// Maximum improving swap partners tried per op (in case top partner hits MF conflict).
const PARTNER_TRY_CAP: usize = 8;
/// Maximum distance from ideal row to prefer an unshared DM/PM bus slot (`REQ-TC-914`).
const CLEAN_BUS_SLACK: i32 = 4;
/// Wider clean-bus search radius under `Params::chains` to protect `Reach::Imm6` rows.
const CHAIN_CLEAN_BUS_SLACK: i32 = 10;
/// Maximum target rows tried per chain root.
const CHAIN_TARGETS: usize = 4;
/// Maximum exact-eval packed swaps attempted in the near-cap polishing pass.
const NEAR_CAP_EVAL_CAP: usize = 260;

/// Monotonic cyclic register-file pressure score minimized by [`FastLive`]:
/// `(over_cap_excess, at_cap_rows, max_live, sum_live)`.
type LiveScore = (u32, u32, u16, i64);

/// Static unit-to-op adjacency for coalesced non-pinned register units.
struct UnitGraph {
    prods: Vec<Vec<usize>>,
    uses: Vec<Vec<(usize, i32)>>,
    min_lat: Vec<i32>,
    op_units: Vec<Vec<usize>>,
}

/// Incremental cyclic register-file live tracker matching `crate::color` (`REQ-TC-971`).
pub(super) struct FastLive {
    ii: i32,
    cap: u16,
    graph: UnitGraph,
    live: Vec<u16>,
    spans: Vec<Option<(i32, i32)>>,
    score: LiveScore,
}

/// Planned atomic relocation of one node `(op, new_time, optional_bus)`.
type MoveOp = (usize, i32, Option<Bus>);
/// Placed `(mul, alu)` pair with its cycle and `[lo, hi]` swap window.
type PairWin = (usize, usize, i32, (i32, i32));
/// Placed `(mul, alu)` pair with its cycle and expanded `(lo, hi)` bounds.
type ExactPair = (usize, usize, i32, i32, i32);
/// Placed `(mul, alu)` pair with its common cycle.
type PlacedPair = (usize, usize, i32);
/// Placed memory op with its cycle and optional bus.
type PlacedMem = (usize, i32, Option<Bus>);

// TRLC-LINKS: REQ-TC-971
/// Compact register lifetimes on a feasible packed schedule `s` without requiring empty
/// compute rows; returns `true` if any placement improved cyclic file pressure.
pub(crate) fn compact(s: &mut Ims) -> bool {
    let mut fl = FastLive::new(s);
    let initial = fl.score;
    for _ in 0..MAX_COMPACT_ROUNDS {
        if !run_compact_round(s, &mut fl) {
            break;
        }
    }
    fl.score < initial
}

// TRLC-LINKS: REQ-TC-971
/// Compute-only zero-empty-row compaction after `addr_fix`: relocates only compute ops
/// (`Mul`, `Alu`, `Sel`) without moving any memory op, preserving exact DM/PM addressing
/// while recovering register pressure added by addressing moves.
pub(crate) fn compact_compute_only(s: &mut Ims) -> bool {
    let mut fl = FastLive::new(s);
    let initial = fl.score;
    if fl.score.0 > 0 {
        run_compute_only_rounds(s, &mut fl);
    }
    let improved = fl.score < initial;
    polish_after_compute_only(s) || improved
}

// TRLC-LINKS: REQ-TC-971
/// Run up to 8 zero-memory-move compaction rounds while `fl.score` strictly improves.
fn run_compute_only_rounds(s: &mut Ims, fl: &mut FastLive) {
    for _ in 0..8 {
        if !run_compute_only_round(s, fl) {
            break;
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Single compute-only compaction pass (zero memory moves); returns `true` on strict gain.
fn run_compute_only_round(s: &mut Ims, fl: &mut FastLive) -> bool {
    let before = fl.score;
    slide_compute_free_only(s, fl);
    swap_compute_only(s, fl);
    swap_whole_pairs_only(s, fl);
    fl.score < before
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-918
/// Refresh hints and run compute-only near-cap + SAT orientation polish (zero memory moves).
fn polish_after_compute_only(s: &mut Ims) -> bool {
    orient::refresh_hints(s);
    let mut rep = eval::evaluate(s);
    let start = rep.score;
    let mut hints = s.rows.orient_hints();
    if !near_cap_done(&rep) && rep.file_excess <= 24 {
        repair_near_cap(s, (&mut rep, &mut hints), false);
    }
    s.rows.set_orient_hints(hints);
    if eval::fits_color_bounds(rep.score) {
        orient::refine_hints_sat(s);
    }
    rep.score < start
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-918
/// Whether `rep` already fits bounds and passes fast greedy circular-arc colouring.
fn near_cap_done(rep: &EvalReport) -> bool {
    eval::fits_color_bounds(rep.score) && super::color_fix::greedy_colorable(rep)
}

// TRLC-LINKS: REQ-TC-971
/// Slide compute ops onto free compute rows within exact `s.window` (no memory moves).
fn slide_compute_free_only(s: &mut Ims, fl: &mut FastLive) {
    for o in 0..s.rows.cx.g.ops.len() {
        if !movable_node(&s.rows, o)
            || !matches!(s.rows.cx.unit(o), Unit::Mul | Unit::Alu | Unit::Sel)
        {
            continue;
        }
        let Some(old) = s.rows.t[o] else { continue };
        let (lo, hi) = s.window(o);
        let best = (lo..=hi)
            .filter(|&t| t != old && s.rows.fits(o, t))
            .map(|t| (fl.eval_moves(s, &[(o, t)]), t))
            .filter(|&(sc, _)| sc < fl.score)
            .min();
        if let Some((_, t)) = best {
            let _ = try_commit_moves(s, &[(o, t, None)], fl);
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Same-unit compute swaps within exact `s.window` (zero memory moves, addressing invariant).
fn swap_compute_only(s: &mut Ims, fl: &mut FastLive) {
    for unit in [Unit::Mul, Unit::Alu, Unit::Sel] {
        let mut ops = movable_of_unit(&s.rows, unit);
        sort_ops_by_hotness(&mut ops, fl);
        for &o1 in ops.iter().take(40) {
            try_swap_compute_only_op(s, (o1, &ops), fl);
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Try swapping compute op `o1` with its best strictly improving same-unit partner in `ops`.
fn try_swap_compute_only_op(s: &mut Ims, (o1, ops): (usize, &[usize]), fl: &mut FastLive) {
    let Some(t1) = s.rows.t[o1] else {
        return;
    };
    let win1 = s.window(o1);
    let mut cands: Vec<(LiveScore, usize)> = ops
        .iter()
        .copied()
        .filter_map(|o2| compute_only_swap_cand(s, (o1, t1, win1), (o2, fl)))
        .collect();
    cands.sort_unstable();
    for (_, o2) in cands.into_iter().take(PARTNER_TRY_CAP) {
        let moved = s.rows.t[o2]
            .is_some_and(|t2| try_commit_moves(s, &[(o1, t2, None), (o2, t1, None)], fl));
        if moved {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Score a compute-only swap between `o1` and `o2` if legal and strictly improving `fl`.
fn compute_only_swap_cand(
    s: &Ims,
    (o1, t1, (lo1, hi1)): (usize, i32, (i32, i32)),
    (o2, fl): (usize, &FastLive),
) -> Option<(LiveScore, usize)> {
    if o2 == o1 || has_direct_edge(s, o1, o2) {
        return None;
    }
    let t2 = s.rows.t[o2]?;
    let (lo2, hi2) = s.window(o2);
    if !in_range(t2, (lo1, hi1)) || !in_range(t1, (lo2, hi2)) {
        return None;
    }
    let sc = fl.eval_moves(s, &[(o1, t2), (o2, t1)]);
    (sc < fl.score).then_some((sc, o2))
}

// TRLC-LINKS: REQ-TC-971
/// Whether cycle `t` falls inside inclusive interval `(lo, hi)`.
fn in_range(t: i32, (lo, hi): (i32, i32)) -> bool {
    t >= lo && t <= hi
}

// TRLC-LINKS: REQ-TC-971
/// Whole-pair row swaps within exact `s.window` (zero memory moves, addressing invariant).
fn swap_whole_pairs_only(s: &mut Ims, fl: &mut FastLive) {
    let pairs = collect_packed_rows(&s.rows);
    for &(m1, a1) in &pairs {
        try_swap_whole_pair_only(s, (m1, a1), (&pairs, fl));
    }
}

// TRLC-LINKS: REQ-TC-971
/// Try swapping packed pair `(m1, a1)` with another pair in `pairs` using exact `s.window`.
fn try_swap_whole_pair_only(
    s: &mut Ims,
    (m1, a1): (usize, usize),
    (pairs, fl): (&[(usize, usize)], &mut FastLive),
) {
    let Some(t1) = same_cycle_of(&s.rows, (m1, a1)) else {
        return;
    };
    let win1 = exact_pair_window(s, (m1, a1), false);
    for &(m2, a2) in pairs {
        if try_commit_pair_only(s, ((m1, a1, t1, win1), (m2, a2)), fl) {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Common cycle of `(m, a)` if both are placed on the exact same cycle.
fn same_cycle_of(r: &Rows, (m, a): (usize, usize)) -> Option<i32> {
    r.t[m].filter(|&t| r.t[a] == Some(t))
}

// TRLC-LINKS: REQ-TC-971
/// Execute a compute-only whole-pair swap between `(m1, a1)` and `(m2, a2)` if improving.
fn try_commit_pair_only(
    s: &mut Ims,
    ((m1, a1, t1, win1), (m2, a2)): (PairWin, (usize, usize)),
    fl: &mut FastLive,
) -> bool {
    if m2 == m1 || a2 == a1 {
        return false;
    }
    let Some(t2) = same_cycle_of(&s.rows, (m2, a2)) else {
        return false;
    };
    let win2 = exact_pair_window(s, (m2, a2), false);
    if !in_range(t2, win1) || !in_range(t1, win2) {
        return false;
    }
    let hyp = [(m1, t2), (a1, t2), (m2, t1), (a2, t1)];
    let moves = [
        (m1, t2, None),
        (a1, t2, None),
        (m2, t1, None),
        (a2, t1, None),
    ];
    fl.improves(s, &hyp) && try_commit_moves(s, &moves, fl)
}

// TRLC-LINKS: REQ-TC-971
/// Execute one full zero-empty-row compaction pass (memory tightening, free compute slides,
/// same-unit swaps, whole-pair swaps, same-bus memory swaps, and atomic chain pull/push).
fn run_compact_round(s: &mut Ims, fl: &mut FastLive) -> bool {
    let before = fl.score;
    tighten_mem_rows(s, fl);
    slide_compute_free(s, fl);
    swap_same_unit_compute(s, fl);
    swap_whole_pairs(s, fl);
    swap_same_bus_mem(s, fl);
    pull_late_chains(s, fl);
    push_early_chains(s, fl);
    if fl.score < before {
        tighten_mem_rows(s, fl);
    }
    fl.score < before
}

// TRLC-LINKS: REQ-TC-971
/// Exact-evaluation packed same-unit swap pass targeting residual file (`<= 24`) and MF
/// role-group overflows when zero empty compute rows prevent solo unpacking. When
/// `allow_mem` is true, coupled loads/stores co-move with swapped compute ops.
pub(super) fn repair_near_cap(
    s: &mut Ims,
    (rep, hints): (&mut EvalReport, &mut Vec<Option<bool>>),
    allow_mem: bool,
) -> bool {
    let mut improved = false;
    let mut budget = NEAR_CAP_EVAL_CAP;
    for _ in 0..4 {
        if near_cap_done(rep) || budget == 0 {
            break;
        }
        let moved = run_near_cap_pass(s, (rep, hints), (&mut budget, allow_mem));
        improved |= moved;
        if !moved {
            break;
        }
    }
    improved
}

// TRLC-LINKS: REQ-TC-971
/// One pass of exact-evaluated atomic group-reader unpacking, coupled compute slides,
/// same-unit swaps, whole-pair swaps, and same-bus memory swaps near capacity.
fn run_near_cap_pass(
    s: &mut Ims,
    (rep, hints): (&mut EvalReport, &mut Vec<Option<bool>>),
    (budget, allow_mem): (&mut usize, bool),
) -> bool {
    let mut moved = false;
    if rep.grp_excess > 0 && *budget > 0 {
        moved |= run_near_cap_unpack(s, (rep, hints), (budget, allow_mem));
    }
    if near_cap_done(rep) || *budget == 0 {
        return moved;
    }
    moved |= run_near_cap_comp(s, (rep, hints), (budget, allow_mem));
    if allow_mem && !near_cap_done(rep) {
        moved |= run_near_cap_mem(s, (rep, hints), budget);
    }
    moved
}

// TRLC-LINKS: REQ-TC-971
/// Atomically unpack all packed readers of each overloaded MF role-group value using
/// compute-free rows or solo same-unit swaps (co-moving coupled loads/stores when allowed).
fn run_near_cap_unpack(
    s: &mut Ims,
    (rep, hints): (&mut EvalReport, &mut Vec<Option<bool>>),
    (budget, allow_mem): (&mut usize, bool),
) -> bool {
    let vals = hot_grp_vals(rep);
    let mut moved = false;
    for val in vals {
        if rep.grp_excess == 0 || *budget == 0 {
            break;
        }
        if try_exact_unpack_val(s, (val, allow_mem), (rep, hints, budget)) {
            moved = true;
        }
    }
    moved
}

// TRLC-LINKS: REQ-TC-971
/// Longest-lived values bound to overloaded MF groups across the hottest group rows.
fn hot_grp_vals(rep: &EvalReport) -> Vec<usize> {
    let mut seen = BTreeSet::new();
    let mut picks: Vec<(u32, usize)> = Vec::new();
    for &(g, q) in rep.hot_grp_rows.iter().take(4) {
        collect_grp_vals(rep, (g, q), (&mut seen, &mut picks));
    }
    picks.sort_by_key(|&(life, v)| (std::cmp::Reverse(life), v));
    picks.into_iter().take(12).map(|(_, v)| v).collect()
}

// TRLC-LINKS: REQ-TC-971
/// Append unseen units bound to group `g` live on modulo row `q`.
fn collect_grp_vals(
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

// TRLC-LINKS: REQ-TC-971
/// Atomically unpack all packed readers of `val` and commit on strict `EvalScore` gain.
fn try_exact_unpack_val(
    s: &mut Ims,
    (val, allow_mem): (usize, bool),
    (rep, hints, budget): (&mut EvalReport, &mut Vec<Option<bool>>, &mut usize),
) -> bool {
    let readers = super::repair::packed_readers(s, val);
    if readers.is_empty() {
        return false;
    }
    let Some(moves) = plan_unpack_moves(s, &readers, allow_mem) else {
        return false;
    };
    commit_exact_moves(s, (&moves, allow_mem), (rep, hints, budget))
}

// TRLC-LINKS: REQ-TC-971
/// Plan an atomic non-colliding set of compute moves unpacking every packed op in `readers`.
fn plan_unpack_moves(s: &Ims, readers: &[usize], allow_mem: bool) -> Option<Vec<MoveOp>> {
    let mut claimed = BTreeSet::new();
    let mut used = BTreeSet::new();
    let mut moves = Vec::new();
    for &rd in readers {
        let added = pick_reader_unpack(s, (rd, allow_mem), (&mut claimed, &mut used))?;
        moves.extend(added);
    }
    Some(moves)
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-1011
/// Plan unpacking one packed reader `rd` by moving its partner onto a compute-free or solo
/// opposite-unit row, moving `rd` onto a compute-free row, or swapping with a solo same-unit op.
fn pick_reader_unpack(
    s: &Ims,
    (rd, allow_mem): (usize, bool),
    (claimed, used): (&mut BTreeSet<i32>, &mut BTreeSet<usize>),
) -> Option<Vec<MoveOp>> {
    let partner = partner_of(&s.rows, rd);
    let cands: Vec<(usize, bool)> = partner
        .into_iter()
        .map(|p| (p, true))
        .chain(std::iter::once((rd, false)))
        .filter(|&(o, _)| movable_node(&s.rows, o) && !used.contains(&o))
        .collect();
    for (o, allow_repair) in cands {
        if let Some(mvs) = unpack_op_move(s, (o, allow_mem, allow_repair), (claimed, used)) {
            return Some(mvs);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-1011
/// Find a compute-free move, solo opposite-unit re-pair (for partners), or solo same-unit swap.
fn unpack_op_move(
    s: &Ims,
    (o, allow_mem, allow_repair): (usize, bool, bool),
    (claimed, used): (&mut BTreeSet<i32>, &mut BTreeSet<usize>),
) -> Option<Vec<MoveOp>> {
    let old = s.rows.t[o]?;
    let win = exact_op_window(s, o, allow_mem);
    if let Some(t) = nearest_free_comp_row(s, (o, old, win), claimed) {
        claimed.insert(t.rem_euclid(s.rows.ii));
        used.insert(o);
        return Some(vec![(o, t, None)]);
    }
    if allow_repair {
        if let Some(t) = nearest_repair_comp_row(s, (o, old, win), claimed) {
            claimed.insert(t.rem_euclid(s.rows.ii));
            used.insert(o);
            return Some(vec![(o, t, None)]);
        }
    }
    find_solo_unpack_swap(s, (o, old, win, allow_mem), used)
}

// TRLC-LINKS: REQ-TC-1011
/// Nearest unclaimed row in `win` holding a solo opposite-unit op that partner `o` can pair with.
fn nearest_repair_comp_row(
    s: &Ims,
    (o, old, win): (usize, i32, (i32, i32)),
    claimed: &BTreeSet<i32>,
) -> Option<i32> {
    let ii = s.rows.ii;
    super::repair::repair_partner_rows(&s.rows, (o, old), win)
        .into_iter()
        .find(|&t| !claimed.contains(&t.rem_euclid(ii)))
}

// TRLC-LINKS: REQ-TC-971
/// Nearest unclaimed compute-free row in `win` where `o` fits.
fn nearest_free_comp_row(
    s: &Ims,
    (o, old, (lo, hi)): (usize, i32, (i32, i32)),
    claimed: &BTreeSet<i32>,
) -> Option<i32> {
    let ii = s.rows.ii;
    (lo..=hi)
        .filter(|&t| {
            let sl = s.rows.mrt.at(t);
            let free = sl.mul.is_none() && sl.alu.is_none();
            free && !claimed.contains(&t.rem_euclid(ii)) && s.rows.fits(o, t)
        })
        .min_by_key(|&t| ((t - old).abs(), t))
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-1011
/// Find an unused solo same-unit op inside `win` that can legally swap with `o` across
/// modulo-equivalent cycles of `old`.
fn find_solo_unpack_swap(
    s: &Ims,
    (o, old, (lo, hi), allow_mem): (usize, i32, (i32, i32), bool),
    used: &mut BTreeSet<usize>,
) -> Option<Vec<MoveOp>> {
    let ii = s.rows.ii;
    let solo = super::repair::solo_same_unit(&s.rows, o, (lo, hi));
    for o2 in solo {
        if used.contains(&o2) || has_direct_edge(s, o, o2) {
            continue;
        }
        let Some(t2) = s.rows.t[o2] else { continue };
        let Some(old_for_o2) =
            super::repair::nearest_mod_in(old, ii, exact_op_window(s, o2, allow_mem))
        else {
            continue;
        };
        used.insert(o);
        used.insert(o2);
        return Some(vec![(o, t2, None), (o2, old_for_o2, None)]);
    }
    None
}

// TRLC-LINKS: REQ-TC-971
/// Exact-evaluated slides, same-unit swaps, and whole-pair swaps for hot compute endpoints.
fn run_near_cap_comp(
    s: &mut Ims,
    (rep, hints): (&mut EvalReport, &mut Vec<Option<bool>>),
    (budget, allow_mem): (&mut usize, bool),
) -> bool {
    let ops = hot_near_cap_ops(s, rep);
    let mut moved = false;
    for o in ops {
        if near_cap_done(rep) || *budget == 0 {
            break;
        }
        let step = try_exact_slide(s, (o, allow_mem), (rep, hints, budget))
            || try_near_cap_swap_op(s, (o, allow_mem), (rep, hints, budget))
            || try_exact_pair_swap(s, (o, allow_mem), (rep, hints, budget));
        moved |= step;
    }
    moved
}

// TRLC-LINKS: REQ-TC-971
/// Try sliding hot compute node `o` to a fitting row in its (relaxed) window under exact
/// `EvalScore`, prioritizing compute-free rows first so packed group-bound ops can unpack.
fn try_exact_slide(
    s: &mut Ims,
    (o, allow_mem): (usize, bool),
    (rep, hints, budget): (&mut EvalReport, &mut Vec<Option<bool>>, &mut usize),
) -> bool {
    let Some(old) = s.rows.t[o] else {
        return false;
    };
    let (lo, hi) = exact_op_window(s, o, allow_mem);
    let mut rows: Vec<i32> = (lo..=hi)
        .filter(|&t| t != old && s.rows.fits(o, t))
        .collect();
    rows.sort_by_key(|&t| {
        let sl = s.rows.mrt.at(t);
        let solo = sl.mul.is_none() && sl.alu.is_none();
        (!solo, (t - old).abs(), t)
    });
    for t in rows.into_iter().take(10) {
        if *budget == 0 {
            break;
        }
        if commit_exact_moves(s, (&[(o, t, None)], allow_mem), (rep, hints, budget)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-971
/// Try swapping the packed `(Mul, Alu)` pair containing `o` with another packed pair under `EvalScore`.
fn try_exact_pair_swap(
    s: &mut Ims,
    (o, allow_mem): (usize, bool),
    (rep, hints, budget): (&mut EvalReport, &mut Vec<Option<bool>>, &mut usize),
) -> bool {
    let Some((m1, a1, t1)) = packed_pair_at(&s.rows, o) else {
        return false;
    };
    let (lo1, hi1) = exact_pair_window(s, (m1, a1), allow_mem);
    let pairs = collect_packed_rows(&s.rows);
    for (m2, a2) in pairs.into_iter().take(20) {
        if *budget == 0 {
            break;
        }
        if try_one_exact_pair(
            s,
            ((m1, a1, t1, lo1, hi1), (m2, a2), allow_mem),
            (rep, hints, budget),
        ) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-971
/// Return canonical `(mul, alu, t)` if movable node `o` is currently packed on the same cycle.
fn packed_pair_at(r: &Rows, o: usize) -> Option<(usize, usize, i32)> {
    let p = partner_of(r, o)?;
    let t = r.t[o]?;
    if !movable_node(r, p) || r.t[p] != Some(t) {
        return None;
    }
    let pair = if r.cx.unit(o) == Unit::Mul {
        (o, p)
    } else {
        (p, o)
    };
    Some((pair.0, pair.1, t))
}

// TRLC-LINKS: REQ-TC-971
/// Window of `(m, a)` using `relaxed_window` when `allow_mem` is true, else exact `s.window`.
fn exact_pair_window(s: &Ims, (m, a): (usize, usize), allow_mem: bool) -> (i32, i32) {
    let (lm, hm) = exact_op_window(s, m, allow_mem);
    let (la, ha) = exact_op_window(s, a, allow_mem);
    (lm.max(la), hm.min(ha))
}

// TRLC-LINKS: REQ-TC-971
/// Single-op window using `relaxed_window` when `allow_mem` is true, else exact `s.window`.
fn exact_op_window(s: &Ims, o: usize, allow_mem: bool) -> (i32, i32) {
    if allow_mem {
        relaxed_window(s, o)
    } else {
        s.window(o)
    }
}

// TRLC-LINKS: REQ-TC-971
/// Try swapping packed pair `(m1, a1)` at `t1` with `(m2, a2)` under exact `EvalScore`.
fn try_one_exact_pair(
    s: &mut Ims,
    (p1, (m2, a2), allow_mem): (ExactPair, (usize, usize), bool),
    (rep, hints, budget): (&mut EvalReport, &mut Vec<Option<bool>>, &mut usize),
) -> bool {
    let (m1, a1, t1, lo1, hi1) = p1;
    if m2 == m1 || a2 == a1 {
        return false;
    }
    let Some(t2) = same_cycle_of(&s.rows, (m2, a2)) else {
        return false;
    };
    let win2 = exact_pair_window(s, (m2, a2), allow_mem);
    if !in_range(t2, (lo1, hi1)) || !in_range(t1, win2) {
        return false;
    }
    let moves = [
        (m1, t2, None),
        (a1, t2, None),
        (m2, t1, None),
        (a2, t1, None),
    ];
    commit_exact_moves(s, (&moves, allow_mem), (rep, hints, budget))
}

// TRLC-LINKS: REQ-TC-971
/// Exact-evaluated same-bus memory swaps for loads/stores crossing hot file or group rows.
fn run_near_cap_mem(
    s: &mut Ims,
    (rep, hints): (&mut EvalReport, &mut Vec<Option<bool>>),
    budget: &mut usize,
) -> bool {
    let mems = hot_near_cap_mems(s, rep);
    let all_mems = movable_of_unit(&s.rows, Unit::Mem);
    let mut moved = false;
    for m1 in mems {
        if near_cap_done(rep) || *budget == 0 {
            break;
        }
        if try_exact_mem_swap(s, (m1, &all_mems), (rep, hints, budget)) {
            moved = true;
        }
    }
    moved
}

// TRLC-LINKS: REQ-TC-971
/// Active critical file rows: over-capacity rows when present, else exact-capacity rows.
fn target_file_rows(rep: &EvalReport) -> &[usize] {
    if rep.hot_file_rows.is_empty() {
        &rep.tight_file_rows
    } else {
        &rep.hot_file_rows
    }
}

// TRLC-LINKS: REQ-TC-971
/// Movable memory endpoints (`Load`/`Store`) of units crossing critical file rows.
fn hot_near_cap_mems(s: &Ims, rep: &EvalReport) -> Vec<usize> {
    let mut seen = BTreeSet::new();
    let mut picks: Vec<(u32, usize)> = Vec::new();
    for &q in target_file_rows(rep).iter().take(4) {
        collect_row_mem_endpoints(s, (rep, q), (&mut seen, &mut picks));
    }
    picks.sort_by_key(|&(life, o)| (std::cmp::Reverse(life), o));
    picks.into_iter().take(16).map(|(_, o)| o).collect()
}

// TRLC-LINKS: REQ-TC-971
/// Append movable memory endpoints of units live on modulo row `q`.
fn collect_row_mem_endpoints(
    s: &Ims,
    (rep, q): (&EvalReport, usize),
    acc: (&mut BTreeSet<usize>, &mut Vec<(u32, usize)>),
) {
    for u in rep.units.iter().filter(|u| eval::has_row(&u.cells, q)) {
        push_mem_endpoints(&s.rows, (u.life, u.prod_op, u.last_reader), (acc.0, acc.1));
    }
}

// TRLC-LINKS: REQ-TC-971
/// Push movable `Unit::Mem` endpoints of one hot unit into deduplicated `picks`.
fn push_mem_endpoints(
    r: &Rows,
    (life, prod, reader): (u32, Option<usize>, Option<usize>),
    (seen, picks): (&mut BTreeSet<usize>, &mut Vec<(u32, usize)>),
) {
    for o in prod.into_iter().chain(reader) {
        let nd = r.node_of(o).0;
        if r.cx.unit(nd) == Unit::Mem && movable_node(r, nd) && seen.insert(nd) {
            picks.push((life, nd));
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Try swapping hot memory op `m1` with a compatible same-bus peer under exact `EvalScore`.
fn try_exact_mem_swap(
    s: &mut Ims,
    (m1, all): (usize, &[usize]),
    (rep, hints, budget): (&mut EvalReport, &mut Vec<Option<bool>>, &mut usize),
) -> bool {
    let Some(t1) = s.rows.t[m1] else {
        return false;
    };
    let b1 = s.rows.bus_at(m1, t1);
    let (lo1, hi1) = s.window(m1);
    let mut cands: Vec<usize> = all
        .iter()
        .copied()
        .filter(|&m2| mem_swap_legal(s, (m1, t1, b1, lo1, hi1), m2))
        .collect();
    cands.sort_by_key(|&m2| ((s.rows.t[m2].unwrap_or(t1) - t1).abs(), m2));
    for m2 in cands.into_iter().take(12) {
        if *budget == 0 {
            break;
        }
        let Some(t2) = s.rows.t[m2] else {
            continue;
        };
        let b2 = s.rows.bus_at(m2, t2);
        let moves = [(m1, t2, b1), (m2, t1, b2)];
        if commit_exact_moves(s, (&moves, false), (rep, hints, budget)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-914
/// Whether memory swap `(m1, m2)` (same bus, or cross-bus between two solo memory rows)
/// respects windows, precedence, and chain cleanliness.
fn mem_swap_legal(
    s: &Ims,
    (m1, t1, b1, lo1, hi1): (usize, i32, Option<Bus>, i32, i32),
    m2: usize,
) -> bool {
    if m2 == m1 || has_direct_edge(s, m1, m2) {
        return false;
    }
    let Some(t2) = s.rows.t[m2] else {
        return false;
    };
    if !in_range(t2, (lo1, hi1)) || !in_range(t1, s.window(m2)) {
        return false;
    }
    mem_swap_buses_ok(&s.rows, (m1, t1, b1), (m2, t2))
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-914
/// Check bus/cleanliness legality for memory swap `(m1, t1)` <-> `(m2, t2)`.
fn mem_swap_buses_ok(r: &Rows, (m1, t1, b1): PlacedMem, (m2, t2): (usize, i32)) -> bool {
    if r.bus_at(m2, t2) == b1 {
        return mem_swap_clean(r, (m1, t1), (m2, t2));
    }
    cross_bus_solo_ok(r, (m1, t1), (m2, t2))
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-914
/// Allow cross-bus memory swap only between distinct solo memory rows when at least one op is `Near`.
fn cross_bus_solo_ok(r: &Rows, (m1, t1): (usize, i32), (m2, t2): (usize, i32)) -> bool {
    if t1.rem_euclid(r.ii) == t2.rem_euclid(r.ii) {
        return false;
    }
    let near = crate::rows::Access::Near;
    if r.form_of(m1) < near && r.form_of(m2) < near {
        return false;
    }
    row_has_single_mem(r, t1) && row_has_single_mem(r, t2)
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-914
/// Whether modulo row `t` currently holds exactly one memory op (safe for solo cross-bus swap).
fn row_has_single_mem(r: &Rows, t: i32) -> bool {
    let sl = r.mrt.at(t);
    sl.dm.is_some() ^ sl.pm.is_some()
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-914
/// Under `Params::chains`, forbid swapping a clean `REC`/`TAB` op onto a shared `REC`/`TAB` row.
fn mem_swap_clean(r: &Rows, (m1, t1): (usize, i32), (m2, t2): (usize, i32)) -> bool {
    if !r.p.chains {
        return true;
    }
    let ok1 = !is_clean_at(r, m1, t1) || !wave::shares_rec_tab(r, m1, t2);
    let ok2 = !is_clean_at(r, m2, t2) || !wave::shares_rec_tab(r, m2, t1);
    ok1 && ok2
}

// TRLC-LINKS: REQ-TC-971
/// Atomically execute `moves` (with coupled loads/stores when `allow_mem` is true) and keep
/// strictly better exact `EvalScore`.
fn commit_exact_moves(
    s: &mut Ims,
    (moves, allow_mem): (&[MoveOp], bool),
    (rep, hints, budget): (&mut EvalReport, &mut Vec<Option<bool>>, &mut usize),
) -> bool {
    let (mut all_ops, loads, stores) = exact_swap_scope(s, moves, allow_mem);
    let Some(mut snaps) = snapshot_list(&s.rows, &all_ops) else {
        return false;
    };
    let placed = if allow_mem && (!loads.is_empty() || !stores.is_empty()) {
        apply_coupled_body(s, (moves, &loads, &stores), (&mut all_ops, &mut snaps))
    } else {
        apply_raw_moves(s, moves)
    };
    if !placed {
        rollback_snaps(s, snaps);
        return false;
    }
    accept_exact_swap(s, snaps, (rep, hints, budget))
}

// TRLC-LINKS: REQ-TC-971
/// Distinct movable compute endpoints of units crossing critical file rows or hot MF group rows.
fn hot_near_cap_ops(s: &Ims, rep: &EvalReport) -> Vec<usize> {
    let mut seen = BTreeSet::new();
    let mut picks: Vec<(u32, usize)> = Vec::new();
    for &q in target_file_rows(rep).iter().take(4) {
        collect_file_row_endpoints(s, (rep, q), (&mut seen, &mut picks));
    }
    for &(g, q) in rep.hot_grp_rows.iter().take(4) {
        collect_grp_row_endpoints(s, (rep, g, q), (&mut seen, &mut picks));
    }
    picks.sort_by_key(|&(life, o)| (std::cmp::Reverse(life), o));
    picks.into_iter().take(28).map(|(_, o)| o).collect()
}

// TRLC-LINKS: REQ-TC-971
/// Append movable compute endpoints of units live on hot file row `q`.
fn collect_file_row_endpoints(
    s: &Ims,
    (rep, q): (&EvalReport, usize),
    acc: (&mut BTreeSet<usize>, &mut Vec<(u32, usize)>),
) {
    for u in &rep.units {
        if eval::has_row(&u.cells, q) {
            push_unit_endpoints(&s.rows, (u.life, u.prod_op, u.last_reader), (acc.0, acc.1));
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Append movable compute endpoints, packed readers, and packed partners of units bound to
/// group `g` and live on row `q`.
fn collect_grp_row_endpoints(
    s: &Ims,
    (rep, g, q): (&EvalReport, usize, usize),
    acc: (&mut BTreeSet<usize>, &mut Vec<(u32, usize)>),
) {
    for u in rep.units.iter().filter(|u| u.bound_group == Some(g)) {
        if eval::has_row(&u.cells, q) {
            push_unit_endpoints(&s.rows, (u.life, u.prod_op, u.last_reader), (acc.0, acc.1));
            push_packed_reader_ops(s, (u.life, u.val), (acc.0, acc.1));
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Push packed readers of `val` and their packed partners into `picks` so near-cap slides
/// and swaps can unpack group-bound values even when single-use loads pin `s.window`.
fn push_packed_reader_ops(
    s: &Ims,
    (life, val): (u32, usize),
    (seen, picks): (&mut BTreeSet<usize>, &mut Vec<(u32, usize)>),
) {
    for rd in super::repair::packed_readers(s, val) {
        let p = partner_of(&s.rows, rd);
        push_unit_endpoints(&s.rows, (life + 100, p, Some(rd)), (seen, picks));
    }
}

// TRLC-LINKS: REQ-TC-971
/// Push movable compute `(prod_op, last_reader)` endpoints into deduplicated `picks`.
fn push_unit_endpoints(
    r: &Rows,
    (life, prod, reader): (u32, Option<usize>, Option<usize>),
    (seen, picks): (&mut BTreeSet<usize>, &mut Vec<(u32, usize)>),
) {
    for o in prod.into_iter().chain(reader) {
        let nd = r.node_of(o).0;
        let is_comp = matches!(r.cx.unit(nd), Unit::Mul | Unit::Alu);
        if is_comp && movable_node(r, nd) && seen.insert(nd) {
            picks.push((life, nd));
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Try swapping compute node `o` with compatible same-unit ops under exact `EvalScore`.
fn try_near_cap_swap_op(
    s: &mut Ims,
    (o, allow_mem): (usize, bool),
    (rep, hints, budget): (&mut EvalReport, &mut Vec<Option<bool>>, &mut usize),
) -> bool {
    let Some(t1) = s.rows.t[o] else {
        return false;
    };
    let (lo1, hi1) = if allow_mem {
        relaxed_window(s, o)
    } else {
        s.window(o)
    };
    let unit = s.rows.cx.unit(o);
    let mut cands = same_unit_cands(&s.rows, (o, unit, lo1, hi1));
    cands.sort_by_key(|&o2| ((s.rows.t[o2].unwrap_or(t1) - t1).abs(), o2));
    for o2 in cands.into_iter().take(16) {
        if *budget == 0 {
            break;
        }
        if try_exact_swap(s, (o, o2, allow_mem), (rep, hints, budget)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-971
/// Movable ops of `unit` (other than `o`) whose current row lies inside `lo..=hi`.
fn same_unit_cands(r: &Rows, (o, unit, lo, hi): (usize, Unit, i32, i32)) -> Vec<usize> {
    (0..r.cx.g.ops.len())
        .filter(|&k| is_same_unit_cand(r, (o, k, unit), (lo, hi)))
        .collect()
}

// TRLC-LINKS: REQ-TC-971
/// Whether node `k` is a movable op of `unit` (other than `o`) sitting in `lo..=hi`.
fn is_same_unit_cand(r: &Rows, (o, k, unit): (usize, usize, Unit), (lo, hi): (i32, i32)) -> bool {
    let ok = k != o && movable_node(r, k) && r.cx.unit(k) == unit;
    ok && r.t[k].is_some_and(|t| t >= lo && t <= hi)
}

// TRLC-LINKS: REQ-TC-971
/// Execute one exact-evaluated swap between `o1` and `o2` (co-moving coupled loads/stores
/// when `allow_mem` is true), keeping strictly better `EvalScore`.
fn try_exact_swap(
    s: &mut Ims,
    (o1, o2, allow_mem): (usize, usize, bool),
    (rep, hints, budget): (&mut EvalReport, &mut Vec<Option<bool>>, &mut usize),
) -> bool {
    let (Some(t1), Some(t2)) = (s.rows.t[o1], s.rows.t[o2]) else {
        return false;
    };
    let (lo2, hi2) = if allow_mem {
        relaxed_window(s, o2)
    } else {
        s.window(o2)
    };
    if t1 < lo2 || t1 > hi2 || has_direct_edge(s, o1, o2) {
        return false;
    }
    commit_exact_moves(
        s,
        (&[(o1, t2, None), (o2, t1, None)], allow_mem),
        (rep, hints, budget),
    )
}

// TRLC-LINKS: REQ-TC-971
/// Gather `(all_ops, loads, stores)` touched by an exact swap under `allow_mem`.
fn exact_swap_scope(
    s: &Ims,
    moves: &[MoveOp],
    allow_mem: bool,
) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
    let mut all_ops: Vec<usize> = moves.iter().map(|&(o, _, _)| o).collect();
    if !allow_mem {
        return (all_ops, Vec::new(), Vec::new());
    }
    let (loads, stores) = coupled_mem_ops(s, moves);
    all_ops.extend_from_slice(&loads);
    all_ops.extend_from_slice(&stores);
    (all_ops, loads, stores)
}

// TRLC-LINKS: REQ-TC-971
/// Re-evaluate `s` after a placed swap; commit on strictly lower `EvalScore` or roll back.
fn accept_exact_swap(
    s: &mut Ims,
    snaps: Vec<Snap>,
    (rep, hints, budget): (&mut EvalReport, &mut Vec<Option<bool>>, &mut usize),
) -> bool {
    *budget -= 1;
    orient::refresh_hints(s);
    let cand = eval::evaluate(s);
    if cand.score < rep.score {
        *rep = cand;
        *hints = s.rows.orient_hints();
        return true;
    }
    rollback_snaps(s, snaps);
    s.rows.set_orient_hints(hints.clone());
    false
}

impl FastLive {
    // TRLC-LINKS: REQ-TC-971
    /// Build incremental cyclic live tracker over all coalesced non-pinned units of `s`.
    fn new(s: &Ims) -> Self {
        let ii = s.rows.ii;
        let cap = (16 - s.rows.cx.pinned.count_ones()) as u16;
        let graph = build_unit_graph(&s.rows);
        let nu = graph.prods.len();
        let mut fl = Self {
            ii,
            cap,
            graph,
            live: vec![0; ii as usize],
            spans: vec![None; nu],
            score: (0, 0, 0, 0),
        };
        fl.rebuild(s);
        fl
    }

    // TRLC-LINKS: REQ-TC-971
    /// Recompute exact cyclic live counts and cached `score` from scratch.
    fn rebuild(&mut self, s: &Ims) {
        self.live.fill(0);
        for u in 0..self.spans.len() {
            let sp = self.unit_span(s, u, &[]);
            self.spans[u] = sp;
            if let Some(iv) = sp {
                add_cyclic_span(&mut self.live, (self.ii, iv, 1));
            }
        }
        self.recompute_score();
    }

    // TRLC-LINKS: REQ-TC-971
    /// Recompute cached `(over_cap, at_cap, max_live, sum_live)` from `self.live`.
    fn recompute_score(&mut self) {
        let (mut over, mut at, mut max_l, mut sum) = (0u32, 0u32, 0u16, 0i64);
        for &c in &self.live {
            over += u32::from(c.saturating_sub(self.cap));
            at += u32::from(c == self.cap);
            max_l = max_l.max(c);
            sum += i64::from(c);
        }
        self.score = (over, at, max_l, sum);
    }

    // TRLC-LINKS: REQ-TC-971
    /// Incrementally sync live counts and score after committing `ops`.
    fn sync_ops(&mut self, s: &Ims, ops: &[usize]) {
        for u in self.affected_units(ops) {
            let next = self.unit_span(s, u, &[]);
            if next == self.spans[u] {
                continue;
            }
            if let Some(old) = self.spans[u] {
                add_cyclic_span(&mut self.live, (self.ii, old, -1));
            }
            if let Some(iv) = next {
                add_cyclic_span(&mut self.live, (self.ii, iv, 1));
            }
            self.spans[u] = next;
        }
        self.recompute_score();
    }

    // TRLC-LINKS: REQ-TC-971
    /// Exact hypothetical [`LiveScore`] if nodes in `moves` move to their new cycles,
    /// computed incrementally in O(|deltas|) without scanning all `ii` rows.
    fn eval_moves(&self, s: &Ims, moves: &[(usize, i32)]) -> LiveScore {
        let ops: Vec<usize> = moves.iter().map(|&(o, _)| o).collect();
        let mut deltas: Vec<(usize, i16)> = Vec::new();
        for u in self.affected_units(&ops) {
            let old = self.spans[u];
            let next = self.unit_span(s, u, moves);
            if old != next {
                push_span_deltas((self.ii, old, -1), &mut deltas);
                push_span_deltas((self.ii, next, 1), &mut deltas);
            }
        }
        score_with_deltas((&self.live, self.cap), self.score, &mut deltas)
    }

    // TRLC-LINKS: REQ-TC-971
    /// Whether applying `moves` strictly improves `(over_cap, at_cap, max_live, sum_live)`.
    fn improves(&self, s: &Ims, moves: &[(usize, i32)]) -> bool {
        self.eval_moves(s, moves) < self.score
    }

    // TRLC-LINKS: REQ-TC-971
    /// Deduplicated non-pinned register units touched by any node in `ops`.
    fn affected_units(&self, ops: &[usize]) -> Vec<usize> {
        let mut out = Vec::with_capacity(ops.len() * 4);
        for &o in ops {
            out.extend_from_slice(&self.graph.op_units[o]);
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    // TRLC-LINKS: REQ-TC-971
    /// Inclusive live cycle interval `(w + 1, e)` of unit `u` given hypothetical `moves`.
    fn unit_span(&self, s: &Ims, u: usize, moves: &[(usize, i32)]) -> Option<(i32, i32)> {
        let w = self.graph.prods[u]
            .iter()
            .filter_map(|&p| eff_time(&s.rows, p, moves))
            .min()?;
        let e_raw = self.graph.uses[u]
            .iter()
            .filter_map(|&(r, e_off)| eff_time(&s.rows, r, moves).map(|t| t - e_off))
            .max()?;
        let e = e_raw.min(w + self.ii);
        (e > w).then_some((w + 1, e))
    }

    // TRLC-LINKS: REQ-TC-971
    /// Top `CHAIN_UNIT_CAP` non-pinned units sorted by descending excess lifetime (`life - lb`).
    fn hot_excess_units(&self) -> Vec<usize> {
        let mut items: Vec<(i32, usize)> = self
            .spans
            .iter()
            .enumerate()
            .filter_map(|(u, sp)| {
                let (a, b) = (*sp)?;
                let ex = (b - a + 1) - self.graph.min_lat[u];
                (ex >= 4).then_some((ex, u))
            })
            .collect();
        items.sort_by_key(|&(ex, u)| (std::cmp::Reverse(ex), u));
        items
            .into_iter()
            .take(CHAIN_UNIT_CAP)
            .map(|(_, u)| u)
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-971
/// Build compact unit adjacency tables over all coalesced non-pinned units of `r`.
fn build_unit_graph(r: &Rows) -> UnitGraph {
    let (remap, nu) = build_nonpinned_remap(r);
    let mut g = UnitGraph {
        prods: vec![Vec::new(); nu],
        uses: vec![Vec::new(); nu],
        min_lat: vec![1; nu],
        op_units: vec![Vec::new(); r.cx.g.ops.len()],
    };
    populate_unit_graph(r, &remap, &mut g);
    g
}

// TRLC-LINKS: REQ-TC-971
/// Remap non-pinned coalesced unit IDs onto dense `0..nu`.
fn build_nonpinned_remap(r: &Rows) -> (Vec<Option<usize>>, usize) {
    let max_u = r.val_units.iter().copied().max().map_or(0, |m| m + 1);
    let pinned = pinned_unit_flags(r, max_u);
    let mut nu = 0usize;
    let remap = pinned
        .into_iter()
        .map(|is_pin| {
            (!is_pin).then(|| {
                let id = nu;
                nu += 1;
                id
            })
        })
        .collect();
    (remap, nu)
}

// TRLC-LINKS: REQ-TC-971
/// Mark coalesced unit IDs that contain any pinned value (`prod[v].is_none()`).
fn pinned_unit_flags(r: &Rows, max_u: usize) -> Vec<bool> {
    let mut pinned = vec![false; max_u];
    for (v, prod) in r.cx.g.prod.iter().enumerate() {
        if prod.is_none() {
            pinned[r.val_units[v]] = true;
        }
    }
    pinned
}

// TRLC-LINKS: REQ-TC-971
/// Populate `prods`, `uses`, `min_lat`, and `op_units` for each remapped non-pinned unit.
fn populate_unit_graph(r: &Rows, remap: &[Option<usize>], g: &mut UnitGraph) {
    for v in 0..r.cx.g.prod.len() {
        if let Some(uid) = remap[r.val_units[v]] {
            add_val_to_unit_graph(r, (v, uid), g);
        }
    }
    dedup_unit_lists(&mut g.prods);
    dedup_unit_lists(&mut g.op_units);
}

// TRLC-LINKS: REQ-TC-971
/// Record producer and readers of value `v` on remapped unit `uid`.
fn add_val_to_unit_graph(r: &Rows, (v, uid): (usize, usize), g: &mut UnitGraph) {
    let cx = r.cx;
    if let Some(p) = cx.g.prod[v] {
        g.prods[uid].push(p);
        g.op_units[r.node_of(p).0].push(uid);
        let lat = if r.is_load(p) {
            cx.m.load_lat()
        } else {
            cx.m.result_lat()
        };
        g.min_lat[uid] = g.min_lat[uid].max(lat);
    }
    for &(u, pos) in &cx.g.uses[v] {
        g.uses[uid].push((u, early(r, u, pos)));
        g.op_units[r.node_of(u).0].push(uid);
    }
}

// TRLC-LINKS: REQ-TC-971
/// Sort and deduplicate each adjacency list in `lists`.
fn dedup_unit_lists(lists: &mut [Vec<usize>]) {
    for list in lists {
        list.sort_unstable();
        list.dedup();
    }
}

// TRLC-LINKS: REQ-TC-971
/// Effective cycle of op `o` under current `r.t` with hypothetical node overrides `moves`.
fn eff_time(r: &Rows, o: usize, moves: &[(usize, i32)]) -> Option<i32> {
    let (nd, off) = r.node_of(o);
    for &(mo, mt) in moves {
        if mo == nd {
            return Some(mt + off);
        }
    }
    r.t[nd].map(|t| t + off)
}

// TRLC-LINKS: REQ-TC-971
/// Add `delta` (`+1` or `-1`) to cyclic row counts across inclusive interval `(a, b)`.
fn add_cyclic_span(live: &mut [u16], (ii, (a, b), delta): (i32, (i32, i32), i16)) {
    for tau in a..=b {
        let q = tau.rem_euclid(ii) as usize;
        live[q] = (i32::from(live[q]) + i32::from(delta)).max(0) as u16;
    }
}

// TRLC-LINKS: REQ-TC-971
/// Append `(q, delta)` entries for every cyclic row in optional inclusive span `sp`.
fn push_span_deltas((ii, sp, delta): (i32, Option<(i32, i32)>, i16), out: &mut Vec<(usize, i16)>) {
    let Some((a, b)) = sp else {
        return;
    };
    for tau in a..=b {
        out.push((tau.rem_euclid(ii) as usize, delta));
    }
}

// TRLC-LINKS: REQ-TC-971
/// Compute resulting [`LiveScore`] incrementally in O(|deltas|) from `base_score` and `live`.
fn score_with_deltas(
    (live, cap): (&[u16], u16),
    base: LiveScore,
    deltas: &mut [(usize, i16)],
) -> LiveScore {
    if deltas.is_empty() {
        return base;
    }
    deltas.sort_unstable_by_key(|x| x.0);
    let mut st = (base.0, base.1, base.2, base.3, false);
    let mut di = 0usize;
    while di < deltas.len() {
        let (q, d) = next_row_delta(deltas, &mut di);
        if d != 0 {
            apply_row_delta((live[q], cap, base.2), d, &mut st);
        }
    }
    let final_max = if st.4 && st.2 == base.2 {
        base.2.saturating_sub(1)
    } else {
        st.2
    };
    (st.0, st.1, final_max, st.3)
}

// TRLC-LINKS: REQ-TC-971
/// Sum consecutive entries for the same cyclic row `q` starting at `*di`.
fn next_row_delta(deltas: &[(usize, i16)], di: &mut usize) -> (usize, i32) {
    let q = deltas[*di].0;
    let mut d = 0i32;
    while *di < deltas.len() && deltas[*di].0 == q {
        d += i32::from(deltas[*di].1);
        *di += 1;
    }
    (q, d)
}

// TRLC-LINKS: REQ-TC-971
/// Update running `(over, at, new_max, sum, max_dropped)` for one row change `b -> b + d`.
fn apply_row_delta(
    (b, cap, old_max): (u16, u16, u16),
    d: i32,
    st: &mut (u32, u32, u16, i64, bool),
) {
    let c = (i32::from(b) + d).max(0) as u16;
    st.0 = st.0 + u32::from(c.saturating_sub(cap)) - u32::from(b.saturating_sub(cap));
    st.1 = st.1 + u32::from(c == cap) - u32::from(b == cap);
    st.3 += i64::from(c) - i64::from(b);
    if c > st.2 {
        st.2 = c;
    } else if b == old_max && c < b {
        st.4 = true;
    }
}

// TRLC-LINKS: REQ-TC-971
/// Sink plain and `via` loads toward their readers and hoist stores toward producers on free rows.
fn tighten_mem_rows(s: &mut Ims, fl: &mut FastLive) {
    let n = s.rows.cx.g.ops.len();
    for o in 0..n {
        if !movable_node(&s.rows, o) {
            continue;
        }
        let u = s.rows.cx.unit(o);
        if s.rows.is_load(o) || u == Unit::Via {
            tighten_one_mem(s, (o, true), fl);
        } else if u == Unit::Mem && matches!(s.rows.cx.g.ops[o].kind, Kind::Store { .. }) {
            tighten_one_mem(s, (o, false), fl);
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Clean-bus search radius for memory op tightening (wider under `Params::chains`).
fn clean_bus_slack(r: &Rows) -> i32 {
    if r.p.chains {
        CHAIN_CLEAN_BUS_SLACK
    } else {
        CLEAN_BUS_SLACK
    }
}

// TRLC-LINKS: REQ-TC-971
/// Whether placed memory op `o` at `old` currently avoids sharing a `REC`/`TAB` modulo row.
fn is_clean_at(r: &Rows, o: usize, old: i32) -> bool {
    let sl = r.mrt.at(old);
    let both = sl.dm.is_some() && sl.pm.is_some();
    !both && !wave::shares_rec_tab(r, o, old)
}

// TRLC-LINKS: REQ-TC-971
/// Slide one load (`late = true`) or store (`late = false`) to the best improving free row,
/// preserving clean `REC`/`TAB` rows under `Params::chains` unless over-cap strictly drops.
fn tighten_one_mem(s: &mut Ims, (o, late): (usize, bool), fl: &mut FastLive) {
    let Some(old) = s.rows.t[o] else {
        return;
    };
    let (lo, hi) = s.window(o);
    let rows: Vec<i32> = if late {
        (old + 1..=hi).rev().collect()
    } else {
        (lo..old).collect()
    };
    if rows.is_empty() {
        return;
    }
    let bus = s.rows.bus_at(o, old);
    let was_clean = s.rows.p.chains && is_clean_at(&s.rows, o, old);
    if try_tighten_clean(s, (o, bus, &rows), fl) {
        return;
    }
    try_tighten_any(s, (o, bus, was_clean, &rows), fl);
}

// TRLC-LINKS: REQ-TC-971
/// First pass of `tighten_one_mem`: pick the first clean improving row within clean-bus slack.
fn try_tighten_clean(
    s: &mut Ims,
    (o, bus, rows): (usize, Option<Bus>, &[i32]),
    fl: &mut FastLive,
) -> bool {
    let slack = clean_bus_slack(&s.rows);
    let anchor = rows[0];
    for &t in rows.iter().filter(|&&t| (t - anchor).abs() <= slack) {
        if !wave::shares_rec_tab(&s.rows, o, t)
            && fl.improves(s, &[(o, t)])
            && try_commit_moves(s, &[(o, t, bus)], fl)
        {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-971
/// Fallback pass of `tighten_one_mem`: never breaks a clean `REC`/`TAB` chain row.
fn try_tighten_any(
    s: &mut Ims,
    (o, bus, was_clean, rows): (usize, Option<Bus>, bool, &[i32]),
    fl: &mut FastLive,
) {
    for &t in rows {
        if was_clean && wave::shares_rec_tab(&s.rows, o, t) {
            continue;
        }
        if fl.improves(s, &[(o, t)]) && try_commit_moves(s, &[(o, t, bus)], fl) {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Move any compute op onto a compute-free row inside its window if it strictly lowers `fl`.
fn slide_compute_free(s: &mut Ims, fl: &mut FastLive) {
    let n = s.rows.cx.g.ops.len();
    for o in 0..n {
        if !movable_node(&s.rows, o)
            || !matches!(s.rows.cx.unit(o), Unit::Mul | Unit::Alu | Unit::Sel)
        {
            continue;
        }
        slide_one_compute(s, o, fl);
    }
}

// TRLC-LINKS: REQ-TC-971
/// Relaxed `[lo, hi]` window for compute node `o`, allowing movable `Load` predecessors to
/// hoist to their own `lo` and movable `Store` successors to sink to their own `hi`.
fn relaxed_window(s: &Ims, o: usize) -> (i32, i32) {
    (relaxed_lo(s, o), relaxed_hi(s, o))
}

// TRLC-LINKS: REQ-TC-971
/// Lower bound of `relaxed_window(s, o)` relaxing movable intra-iteration `Load` predecessors.
fn relaxed_lo(s: &Ims, o: usize) -> i32 {
    let mut lo = s.est[o];
    for &ei in &s.ins[o] {
        let e = s.edges[ei];
        let p = s.rows.node_of(e.from).0;
        if let Some(t) = pred_relaxed_time(s, (e.dist, p)) {
            lo = lo.max(t + e.lat - e.dist as i32 * s.rows.ii);
        }
    }
    lo
}

// TRLC-LINKS: REQ-TC-971
/// Effective predecessor time (`window(p).0` for movable intra-iteration loads, else `t[p]`).
fn pred_relaxed_time(s: &Ims, (dist, p): (u32, usize)) -> Option<i32> {
    if dist == 0 && movable_node(&s.rows, p) && s.rows.is_load(p) {
        Some(s.window(p).0)
    } else {
        s.rows.t[p]
    }
}

// TRLC-LINKS: REQ-TC-971
/// Upper bound of `relaxed_window(s, o)` relaxing movable intra-iteration `Store` successors.
fn relaxed_hi(s: &Ims, o: usize) -> i32 {
    let mut hi = s.lst[o];
    for &ei in &s.outs[o] {
        let e = s.edges[ei];
        let w = s.rows.node_of(e.to).0;
        if let Some(t) = succ_relaxed_time(s, (e.dist, w)) {
            hi = hi.min(t - e.lat + e.dist as i32 * s.rows.ii);
        }
    }
    hi
}

// TRLC-LINKS: REQ-TC-971
/// Effective successor time (`window(w).1` for movable intra-iteration stores, else `t[w]`).
fn succ_relaxed_time(s: &Ims, (dist, w): (u32, usize)) -> Option<i32> {
    let is_st = matches!(s.rows.cx.g.ops[w].kind, Kind::Store { .. });
    if dist == 0 && movable_node(&s.rows, w) && is_st {
        Some(s.window(w).1)
    } else {
        s.rows.t[w]
    }
}

// TRLC-LINKS: REQ-TC-971
/// Predict coupled load/store relocations induced by compute `moves` for fast pre-filtering.
fn eval_with_coupled(s: &Ims, fl: &FastLive, base: &[(usize, i32)]) -> LiveScore {
    let mut hyp: Vec<(usize, i32)> = base.to_vec();
    let mut seen: BTreeSet<usize> = base.iter().map(|&(o, _)| o).collect();
    for &(o, nt) in base {
        append_coupled_loads(s, (o, nt), (&mut seen, &mut hyp));
        append_coupled_stores(s, (o, nt), (&mut seen, &mut hyp));
    }
    fl.eval_moves(s, &hyp)
}

// TRLC-LINKS: REQ-TC-971
/// Append predicted late rows for movable loads directly feeding `o` when `o` moves to `nt`.
fn append_coupled_loads(
    s: &Ims,
    (o, nt): (usize, i32),
    (seen, hyp): (&mut BTreeSet<usize>, &mut Vec<(usize, i32)>),
) {
    let lat = s.rows.cx.m.load_lat();
    for &ei in &s.ins[o] {
        let l = s.rows.node_of(s.edges[ei].from).0;
        if !is_coupled_load(&s.rows, s.edges[ei].dist, l) || !seen.insert(l) {
            continue;
        }
        let (lo, hi) = load_hyp_window(s, l, (o, nt, lat));
        if lo <= hi {
            hyp.push((l, hi));
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Append predicted early rows for movable stores directly consuming `o` when `o` moves to `nt`.
fn append_coupled_stores(
    s: &Ims,
    (o, nt): (usize, i32),
    (seen, hyp): (&mut BTreeSet<usize>, &mut Vec<(usize, i32)>),
) {
    for &ei in &s.outs[o] {
        let e = s.edges[ei];
        let st = s.rows.node_of(e.to).0;
        if !is_coupled_store(&s.rows, e.dist, st) || !seen.insert(st) {
            continue;
        }
        let (lo, hi) = store_hyp_window(s, st, (o, nt, e.lat));
        if lo <= hi {
            hyp.push((st, lo));
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Whether `l` is a movable intra-iteration plain load.
fn is_coupled_load(r: &Rows, dist: u32, l: usize) -> bool {
    dist == 0 && movable_node(r, l) && r.is_load(l)
}

// TRLC-LINKS: REQ-TC-971
/// Whether `st` is a movable intra-iteration store.
fn is_coupled_store(r: &Rows, dist: u32, st: usize) -> bool {
    dist == 0 && movable_node(r, st) && matches!(r.cx.g.ops[st].kind, Kind::Store { .. })
}

// TRLC-LINKS: REQ-TC-971
/// Hypothetical `[lo, hi]` for load `l` when reader `o` moves to `nt`.
fn load_hyp_window(s: &Ims, l: usize, (o, nt, load_lat): (usize, i32, i32)) -> (i32, i32) {
    let (lo, mut hi) = (s.window(l).0, s.lst[l]);
    for &ei in &s.outs[l] {
        let e = s.edges[ei];
        let w = s.rows.node_of(e.to).0;
        let tw = if w == o && e.dist == 0 {
            Some(nt)
        } else {
            s.rows.t[w]
        };
        let lat = if e.data { load_lat } else { e.lat };
        if let Some(t) = tw {
            hi = hi.min(t - lat + e.dist as i32 * s.rows.ii);
        }
    }
    (lo, hi)
}

// TRLC-LINKS: REQ-TC-971
/// Hypothetical `[lo, hi]` for store `st` when producer `o` moves to `nt`.
fn store_hyp_window(s: &Ims, st: usize, (o, nt, _lat): (usize, i32, i32)) -> (i32, i32) {
    let (mut lo, hi) = (s.est[st], s.window(st).1);
    for &ei in &s.ins[st] {
        let e = s.edges[ei];
        let p = s.rows.node_of(e.from).0;
        let tp = if p == o && e.dist == 0 {
            Some(nt)
        } else {
            s.rows.t[p]
        };
        if let Some(t) = tp {
            lo = lo.max(t + e.lat - e.dist as i32 * s.rows.ii);
        }
    }
    (lo, hi)
}

// TRLC-LINKS: REQ-TC-971
/// Collect distinct movable load predecessors and store successors of ops in `base`.
fn coupled_mem_ops(s: &Ims, base: &[MoveOp]) -> (Vec<usize>, Vec<usize>) {
    let base_set: BTreeSet<usize> = base.iter().map(|&(o, _, _)| o).collect();
    let (mut loads, mut stores) = (BTreeSet::new(), BTreeSet::new());
    for &(o, _, _) in base {
        collect_coupled_for_op(s, (o, &base_set), (&mut loads, &mut stores));
    }
    (loads.into_iter().collect(), stores.into_iter().collect())
}

// TRLC-LINKS: REQ-TC-971
/// Append movable load predecessors and store successors of `o` outside `base_set`.
fn collect_coupled_for_op(
    s: &Ims,
    (o, base_set): (usize, &BTreeSet<usize>),
    (loads, stores): (&mut BTreeSet<usize>, &mut BTreeSet<usize>),
) {
    collect_coupled_loads_of(s, (o, base_set), loads);
    collect_coupled_stores_of(s, (o, base_set), stores);
}

// TRLC-LINKS: REQ-TC-971
/// Append movable load predecessors of `o` outside `base_set` into `loads`.
fn collect_coupled_loads_of(
    s: &Ims,
    (o, base_set): (usize, &BTreeSet<usize>),
    loads: &mut BTreeSet<usize>,
) {
    for &ei in &s.ins[o] {
        let l = s.rows.node_of(s.edges[ei].from).0;
        if !base_set.contains(&l) && is_coupled_load(&s.rows, s.edges[ei].dist, l) {
            loads.insert(l);
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Append movable store successors of `o` outside `base_set` into `stores`.
fn collect_coupled_stores_of(
    s: &Ims,
    (o, base_set): (usize, &BTreeSet<usize>),
    stores: &mut BTreeSet<usize>,
) {
    for &ei in &s.outs[o] {
        let st = s.rows.node_of(s.edges[ei].to).0;
        if !base_set.contains(&st) && is_coupled_store(&s.rows, s.edges[ei].dist, st) {
            stores.insert(st);
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Atomically commit compute `moves` while co-moving coupled loads/stores (hoisting/sinking
/// them to legal fitting bus rows, or 1-hop swapping on a saturated bus); keeps the
/// transaction only if exact `FastLive` improves.
fn try_commit_coupled(s: &mut Ims, moves: &[MoveOp], fl: &mut FastLive) -> bool {
    let base_ops: Vec<usize> = moves.iter().map(|&(o, _, _)| o).collect();
    if !all_distinct_movable(&s.rows, &base_ops) {
        return false;
    }
    let (loads, stores) = coupled_mem_ops(s, moves);
    let mut all_ops = base_ops;
    all_ops.extend_from_slice(&loads);
    all_ops.extend_from_slice(&stores);
    let Some(mut snaps) = snapshot_list(&s.rows, &all_ops) else {
        return false;
    };
    let before = fl.score;
    if !apply_coupled_body(s, (moves, &loads, &stores), (&mut all_ops, &mut snaps)) {
        rollback_snaps(s, snaps);
        return false;
    }
    fl.sync_ops(s, &all_ops);
    if fl.score < before {
        return true;
    }
    rollback_snaps(s, snaps);
    fl.sync_ops(s, &all_ops);
    false
}

/// Coupled memory op `(op, old_cycle, old_bus)`.
type CoupledMem = (usize, Option<i32>, Option<Bus>);
/// Mutable transaction log `(touched_ops, rollback_snaps)`.
type CoupledLog<'a> = (&'a mut Vec<usize>, &'a mut Vec<Snap>);

// TRLC-LINKS: REQ-TC-971, REQ-TC-977
/// Execute `moves` together with re-placing coupled loads (latest-first) and stores (earliest-first).
fn apply_coupled_body(
    s: &mut Ims,
    (moves, loads, stores): (&[MoveOp], &[usize], &[usize]),
    log: CoupledLog<'_>,
) -> bool {
    let mem_buses: Vec<CoupledMem> = loads
        .iter()
        .chain(stores)
        .map(|&m| {
            (
                m,
                s.rows.t[m],
                s.rows.t[m].and_then(|t| s.rows.bus_at(m, t)),
            )
        })
        .collect();
    take_coupled_ops(s, moves, &mem_buses);
    if !moves.iter().all(|&mv| put_move_op(s, mv)) {
        return false;
    }
    place_coupled_mems(s, (&mem_buses, loads.len()), log) && s.edges_hold()
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-977
/// Place coupled stores earliest-first and coupled loads latest-first from `mem_buses`.
fn place_coupled_mems(
    s: &mut Ims,
    (mem_buses, n_ld): (&[CoupledMem], usize),
    log: CoupledLog<'_>,
) -> bool {
    place_mem_slice(s, (&mem_buses[n_ld..], false), (log.0, log.1))
        && place_mem_slice(s, (&mem_buses[..n_ld], true), (log.0, log.1))
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-977
/// Place every coupled memory op in `slice` tightly (`late` latest-first, else earliest-first).
fn place_mem_slice(
    s: &mut Ims,
    (slice, late): (&[CoupledMem], bool),
    (all_ops, snaps): CoupledLog<'_>,
) -> bool {
    slice
        .iter()
        .all(|&cm| place_mem_tight(s, (cm, late), (all_ops, snaps)))
}

// TRLC-LINKS: REQ-TC-971
/// Take every compute op in `moves` and every coupled memory op in `mem_buses` out of `s.rows`.
fn take_coupled_ops(s: &mut Ims, moves: &[MoveOp], mem_buses: &[CoupledMem]) {
    moves.iter().for_each(|&(o, _, _)| s.rows.take(o));
    mem_buses.iter().for_each(|&(m, _, _)| s.rows.take(m));
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-977
/// Place taken memory op `m` at its latest (`late = true`) or earliest fitting row in
/// `window(m)`, preferring a clean free bus slot within `clean_bus_slack` cycles, then any
/// near free slot, then a 1-hop same-bus swap on a saturated bus, then any remaining free row.
fn place_mem_tight(
    s: &mut Ims,
    ((m, old_m, bus), late): (CoupledMem, bool),
    log: CoupledLog<'_>,
) -> bool {
    let (lo, hi) = s.window(m);
    if lo > hi {
        return false;
    }
    let rows: Vec<i32> = if late {
        (lo..=hi).rev().collect()
    } else {
        (lo..=hi).collect()
    };
    if try_place_mem_clean(s, (m, bus), &rows) || try_place_mem_near(s, (m, bus), &rows) {
        return true;
    }
    if try_place_mem_swap(s, ((m, old_m, bus), &rows), log) {
        return true;
    }
    rows.into_iter().any(|t| put_move_op(s, (m, t, bus)))
}

// TRLC-LINKS: REQ-TC-971
/// Place taken memory op `m` on the first unshared bus row within `clean_bus_slack` of `rows[0]`.
fn try_place_mem_clean(s: &mut Ims, (m, bus): (usize, Option<Bus>), rows: &[i32]) -> bool {
    let slack = clean_bus_slack(&s.rows);
    let anchor = rows[0];
    rows.iter()
        .copied()
        .take_while(|&t| (t - anchor).abs() <= slack)
        .any(|t| !wave::shares_rec_tab(&s.rows, m, t) && put_move_op(s, (m, t, bus)))
}

// TRLC-LINKS: REQ-TC-977
/// Place taken memory op `m` on any free bus row within `clean_bus_slack` of `rows[0]`.
fn try_place_mem_near(s: &mut Ims, (m, bus): (usize, Option<Bus>), rows: &[i32]) -> bool {
    let slack = clean_bus_slack(&s.rows);
    let anchor = rows[0];
    rows.iter()
        .copied()
        .take_while(|&t| (t - anchor).abs() <= slack)
        .any(|t| put_move_op(s, (m, t, bus)))
}

// TRLC-LINKS: REQ-TC-977
/// On a saturated bus with no nearby free row, place taken memory op `m` at one of its top
/// `rows` by displacing a movable same-bus occupant `occ` onto a free row in `occ`'s window
/// (preferring `m`'s vacated modulo row), appending `occ` to `log` for exact rollback/sync.
fn try_place_mem_swap(
    s: &mut Ims,
    ((m, old_m, bus), rows): (CoupledMem, &[i32]),
    (all_ops, snaps): CoupledLog<'_>,
) -> bool {
    let Some(b) = bus else {
        return false;
    };
    for &t in rows.iter().take(12) {
        let Some(occ) = saturated_bus_occupant(s, (m, b, t), all_ops) else {
            continue;
        };
        if swap_in_coupled_mem(s, ((m, old_m, b), (occ, t)), (all_ops, snaps)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-977
/// Movable same-bus memory occupant on modulo row `t` eligible for 1-hop coupled displacement.
fn saturated_bus_occupant(
    s: &Ims,
    (m, bus, t): (usize, Bus, i32),
    all_ops: &[usize],
) -> Option<usize> {
    let sl = s.rows.mrt.at(t);
    let occ = match bus {
        Bus::Dm => sl.dm?,
        Bus::Pm => sl.pm?,
    };
    if all_ops.contains(&occ) || !movable_node(&s.rows, occ) || s.rows.cx.unit(occ) != Unit::Mem {
        return None;
    }
    let ok = s.rows.t[occ].is_some_and(|to| s.rows.bus_at(occ, to) == Some(bus))
        && !has_direct_edge(s, m, occ);
    ok.then_some(occ)
}

// TRLC-LINKS: REQ-TC-977
/// Displace `occ` from `t` onto a free slot in `occ`'s window so `m` can take `(t, bus)`.
fn swap_in_coupled_mem(
    s: &mut Ims,
    ((m, old_m, bus), (occ, t)): ((usize, Option<i32>, Bus), (usize, i32)),
    (all_ops, snaps): CoupledLog<'_>,
) -> bool {
    let Some((t_occ, claims)) = s.rows.snapshot(occ) else {
        return false;
    };
    let was_clean = s.rows.p.chains && is_clean_at(&s.rows, occ, t_occ);
    let Some(t_free) = pick_displaced_row(s, (occ, t_occ, bus), (old_m, was_clean)) else {
        return false;
    };
    s.rows.take(occ);
    if put_move_op(s, (m, t, Some(bus))) && put_move_op(s, (occ, t_free, Some(bus))) {
        all_ops.push(occ);
        snaps.push((occ, t_occ, claims));
        return true;
    }
    s.rows.take(m);
    s.rows.take(occ);
    s.rows.restore(occ, t_occ, claims);
    false
}

// TRLC-LINKS: REQ-TC-977
/// Best currently-free bus row in `occ`'s window, prioritizing `old_m`'s vacated modulo row.
fn pick_displaced_row(
    s: &Ims,
    (occ, t_occ, bus): (usize, i32, Bus),
    (old_m, was_clean): (Option<i32>, bool),
) -> Option<i32> {
    let (lo, hi) = s.window(occ);
    let ii = s.rows.ii;
    let want_mod = old_m.map(|om| om.rem_euclid(ii));
    (lo..=hi)
        .filter(|&cand| displaced_row_ok(s, (occ, t_occ, bus, was_clean), cand))
        .min_by_key(|&cand| {
            (
                want_mod != Some(cand.rem_euclid(ii)),
                (cand - t_occ).abs(),
                cand,
            )
        })
}

// TRLC-LINKS: REQ-TC-977
/// Whether row `cand` is a legal free destination for displaced memory occupant `occ`.
fn displaced_row_ok(
    s: &Ims,
    (occ, t_occ, bus, was_clean): (usize, i32, Bus, bool),
    cand: i32,
) -> bool {
    if cand == t_occ || !s.rows.mrt.bus_free(cand, bus) {
        return false;
    }
    if was_clean && wave::shares_rec_tab(&s.rows, occ, cand) {
        return false;
    }
    s.rows.plan_on(occ, cand, bus).is_some()
}

// TRLC-LINKS: REQ-TC-971
/// Try sliding compute op `o` onto the best improving empty/compatible row in its relaxed window.
fn slide_one_compute(s: &mut Ims, o: usize, fl: &mut FastLive) {
    let Some(old) = s.rows.t[o] else {
        return;
    };
    let (lo, hi) = relaxed_window(s, o);
    let mut cands: Vec<(LiveScore, i32)> = (lo..=hi)
        .filter(|&t| t != old && s.rows.fits(o, t))
        .filter_map(|t| {
            let sc = eval_with_coupled(s, fl, &[(o, t)]);
            (sc < fl.score).then_some((sc, t))
        })
        .collect();
    cands.sort_unstable();
    let _ = cands
        .into_iter()
        .take(6)
        .any(|(_, t)| try_commit_coupled(s, &[(o, t, None)], fl));
}

// TRLC-LINKS: REQ-TC-971
/// All-pairs zero-empty-row swaps between same-unit compute ops (`Mul`, `Alu`, `Sel`).
fn swap_same_unit_compute(s: &mut Ims, fl: &mut FastLive) {
    for unit in [Unit::Mul, Unit::Alu, Unit::Sel] {
        let ops = movable_of_unit(&s.rows, unit);
        swap_unit_list(s, &ops, fl);
    }
}

// TRLC-LINKS: REQ-TC-971
/// Collect all movable placed nodes of hardware `unit`.
fn movable_of_unit(r: &Rows, unit: Unit) -> Vec<usize> {
    (0..r.cx.g.ops.len())
        .filter(|&o| movable_node(r, o) && r.cx.unit(o) == unit)
        .collect()
}

// TRLC-LINKS: REQ-TC-971
/// Order movable compute ops hottest-first (ops touching longest-excess units first) so
/// late-indexed leaf/tail ops get first pick across all same-unit swap partners.
fn sort_ops_by_hotness(ops: &mut [usize], fl: &FastLive) {
    ops.sort_by_key(|&o| {
        let max_ex = fl.graph.op_units[o]
            .iter()
            .filter_map(|&u| {
                let (a, b) = fl.spans[u]?;
                Some((b - a + 1) - fl.graph.min_lat[u])
            })
            .max()
            .unwrap_or(0);
        (std::cmp::Reverse(max_ex), o)
    });
}

// TRLC-LINKS: REQ-TC-971
/// Scan hot ops `o1` against all other ops `o2 != o1` (using cached relaxed windows) and commit
/// the best legal coupled swap that strictly lowers `fl`.
fn swap_unit_list(s: &mut Ims, ops: &[usize], fl: &mut FastLive) {
    let mut ordered = ops.to_vec();
    sort_ops_by_hotness(&mut ordered, fl);
    let mut wins: Vec<(i32, i32)> = vec![(0, -1); s.rows.cx.g.ops.len()];
    for &o in &ordered {
        wins[o] = relaxed_window(s, o);
    }
    for &o1 in ordered.iter().take(40) {
        try_swap_one_compute(s, (o1, &ordered, &mut wins), fl);
    }
}

// TRLC-LINKS: REQ-TC-971
/// Try top improving coupled swap partners for hot compute op `o1`, updating cached `wins`.
fn try_swap_one_compute(
    s: &mut Ims,
    (o1, ordered, wins): (usize, &[usize], &mut [(i32, i32)]),
    fl: &mut FastLive,
) {
    let Some(t1) = s.rows.t[o1] else {
        return;
    };
    let (lo1, hi1) = relaxed_window(s, o1);
    wins[o1] = (lo1, hi1);
    let partners = sorted_swap_partners((s, fl), (o1, t1, lo1, hi1), (ordered, wins));
    for o2 in partners {
        let Some(t2) = s.rows.t[o2] else { continue };
        if try_commit_coupled(s, &[(o1, t2, None), (o2, t1, None)], fl) {
            wins[o1] = relaxed_window(s, o1);
            wins[o2] = relaxed_window(s, o2);
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Up to [`PARTNER_TRY_CAP`] partners `o2 != o1` in `all` whose coupled swap with `o1` lowers
/// `FastLive`, sorted best-first so MF-incompatible top partners fall through to legal swaps.
fn sorted_swap_partners(
    (s, fl): (&Ims, &FastLive),
    k1: (usize, i32, i32, i32),
    (all, wins): (&[usize], &[(i32, i32)]),
) -> Vec<usize> {
    let mut cands: Vec<(LiveScore, usize)> = all
        .iter()
        .copied()
        .filter_map(|o2| score_swap_partner((s, fl), k1, (o2, wins[o2])))
        .collect();
    cands.sort_unstable();
    cands
        .into_iter()
        .take(PARTNER_TRY_CAP)
        .map(|(_, o2)| o2)
        .collect()
}

// TRLC-LINKS: REQ-TC-971
/// Score one candidate coupled swap `(o1, o2)` if windows fit and `FastLive` improves.
fn score_swap_partner(
    (s, fl): (&Ims, &FastLive),
    (o1, t1, lo1, hi1): (usize, i32, i32, i32),
    (o2, win2): (usize, (i32, i32)),
) -> Option<(LiveScore, usize)> {
    if o2 == o1 || has_direct_edge(s, o1, o2) {
        return None;
    }
    let t2 = s.rows.t[o2]?;
    if !in_range(t2, (lo1, hi1)) || !in_range(t1, win2) {
        return None;
    }
    let sc = eval_with_coupled(s, fl, &[(o1, t2), (o2, t1)]);
    (sc < fl.score).then_some((sc, o2))
}

// TRLC-LINKS: REQ-TC-971
/// Whole-pair row swaps `(m1, a1) @ t1 <-> (m2, a2) @ t2` (keeps `pair_ok` invariant).
fn swap_whole_pairs(s: &mut Ims, fl: &mut FastLive) {
    let pairs = collect_packed_rows(&s.rows);
    for &(m1, a1) in &pairs {
        if let Some(t1) = same_cycle_of(&s.rows, (m1, a1)) {
            try_swap_one_whole_pair(s, ((m1, a1, t1), &pairs), fl);
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Collect all movable same-cycle packed `(mul, alu)` pairs currently placed in `r`.
fn collect_packed_rows(r: &Rows) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for m in 0..r.cx.g.ops.len() {
        if !movable_node(r, m) || r.cx.unit(m) != Unit::Mul {
            continue;
        }
        let Some(a) = partner_of(r, m) else {
            continue;
        };
        if movable_node(r, a) && r.t[m] == r.t[a] {
            out.push((m, a));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-971
/// Try top improving whole-pair partners in `rest` for `(m1, a1)` at `t1` and commit first legal.
fn try_swap_one_whole_pair(
    s: &mut Ims,
    ((m1, a1, t1), rest): (PlacedPair, &[(usize, usize)]),
    fl: &mut FastLive,
) {
    let win1 = pair_window(s, (m1, a1));
    let mut cands: Vec<(LiveScore, usize, usize, i32)> = rest
        .iter()
        .copied()
        .filter_map(|p2| score_whole_pair((s, fl), (m1, a1, t1, win1), p2))
        .collect();
    cands.sort_unstable();
    let _ = cands
        .into_iter()
        .take(PARTNER_TRY_CAP)
        .any(|(_, m2, a2, t2)| {
            let moves = [
                (m1, t2, None),
                (a1, t2, None),
                (m2, t1, None),
                (a2, t1, None),
            ];
            try_commit_coupled(s, &moves, fl)
        });
}

// TRLC-LINKS: REQ-TC-971
/// Score one candidate whole-pair swap `(m1, a1) <-> (m2, a2)` if improving `fl`.
fn score_whole_pair(
    (s, fl): (&Ims, &FastLive),
    (m1, a1, t1, win1): (usize, usize, i32, (i32, i32)),
    (m2, a2): (usize, usize),
) -> Option<(LiveScore, usize, usize, i32)> {
    if m2 == m1 || a2 == a1 {
        return None;
    }
    let t2 = same_cycle_of(&s.rows, (m2, a2))?;
    if !in_range(t2, win1) || !in_range(t1, pair_window(s, (m2, a2))) {
        return None;
    }
    let sc = eval_with_coupled(s, fl, &[(m1, t2), (a1, t2), (m2, t1), (a2, t1)]);
    (sc < fl.score).then_some((sc, m2, a2, t2))
}

// TRLC-LINKS: REQ-TC-971
/// Intersection of relaxed `[lo, hi]` windows of paired ops `(m, a)`.
fn pair_window(s: &Ims, (m, a): (usize, usize)) -> (i32, i32) {
    let (lm, hm) = relaxed_window(s, m);
    let (la, ha) = relaxed_window(s, a);
    (lm.max(la), hm.min(ha))
}

// TRLC-LINKS: REQ-TC-971
/// Zero-empty-row swaps between movable memory ops on the same bus.
fn swap_same_bus_mem(s: &mut Ims, fl: &mut FastLive) {
    let mems = movable_of_unit(&s.rows, Unit::Mem);
    for i in 0..mems.len() {
        let m1 = mems[i];
        let Some(t1) = s.rows.t[m1] else {
            continue;
        };
        let b1 = s.rows.bus_at(m1, t1);
        let (lo1, hi1) = s.window(m1);
        for &m2 in &mems[i + 1..] {
            try_swap_mem_pair(s, ((m1, t1, b1), (m2, lo1, hi1)), fl);
        }
    }
}

// TRLC-LINKS: REQ-TC-971, REQ-TC-914
/// Attempt swapping two same-bus or solo cross-bus memory ops `(m1, m2)` if `FastLive` improves.
fn try_swap_mem_pair(
    s: &mut Ims,
    ((m1, t1, b1), (m2, lo1, hi1)): (PlacedMem, (usize, i32, i32)),
    fl: &mut FastLive,
) {
    if !mem_swap_legal(s, (m1, t1, b1, lo1, hi1), m2) {
        return;
    }
    let Some(t2) = s.rows.t[m2] else {
        return;
    };
    let b2 = s.rows.bus_at(m2, t2);
    if fl.improves(s, &[(m1, t2), (m2, t1)]) {
        let _ = try_commit_moves(s, &[(m1, t2, b1), (m2, t1, b2)], fl);
    }
}

// TRLC-LINKS: REQ-TC-971
/// Pull delayed late-reader side-branch chains earlier by swapping each chain compute op with
/// compatible earlier same-unit ops and hoisting attached stores atomically.
fn pull_late_chains(s: &mut Ims, fl: &mut FastLive) {
    for u in fl.hot_excess_units() {
        let Some(reader) = latest_reader_node(s, &fl.graph, u) else {
            continue;
        };
        try_pull_chain_from(s, reader, fl);
    }
}

// TRLC-LINKS: REQ-TC-971
/// Push early producer ancestor chains later by swapping each chain compute op with
/// compatible later same-unit ops atomically.
fn push_early_chains(s: &mut Ims, fl: &mut FastLive) {
    for u in fl.hot_excess_units() {
        let Some(prod) = earliest_compute_prod(s, &fl.graph, u) else {
            continue;
        };
        try_push_chain_from(s, prod, fl);
    }
}

// TRLC-LINKS: REQ-TC-971
/// Latest movable non-load reader node of unit `u`.
fn latest_reader_node(s: &Ims, g: &UnitGraph, u: usize) -> Option<usize> {
    g.uses[u]
        .iter()
        .filter_map(|&(r, e_off)| {
            let nd = s.rows.node_of(r).0;
            let t = s.rows.t[r]? - e_off;
            movable_node(&s.rows, nd).then_some((t, nd))
        })
        .max_by_key(|&(t, nd)| (t, nd))
        .map(|(_, nd)| nd)
}

// TRLC-LINKS: REQ-TC-971
/// Earliest movable non-load compute producer node of unit `u`.
fn earliest_compute_prod(s: &Ims, g: &UnitGraph, u: usize) -> Option<usize> {
    g.prods[u]
        .iter()
        .filter_map(|&p| {
            let nd = s.rows.node_of(p).0;
            let ok = movable_node(&s.rows, nd) && !s.rows.is_load(nd);
            ok.then(|| s.rows.t[nd].map(|t| (t, nd))).flatten()
        })
        .min_by_key(|&(t, nd)| (t, nd))
        .map(|(_, nd)| nd)
}

// TRLC-LINKS: REQ-TC-971
/// Collect a compact forward-closed movable chain rooted at `root` and try pulling it earlier.
fn try_pull_chain_from(s: &mut Ims, root: usize, fl: &mut FastLive) {
    let (Some(chain), Some(t_root)) = (collect_forward_chain(s, root), s.rows.t[root]) else {
        return;
    };
    let t_base = chain_earliest_start(s, &chain, root);
    if t_base >= t_root - 1 {
        return;
    }
    for t_tgt in pull_target_rows(t_base, t_root) {
        if try_commit_chain_plan(s, plan_pull_chain(s, &chain, t_tgt), fl) {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Evaluate and atomically commit an optional chain move plan if it strictly improves `fl`.
fn try_commit_chain_plan(s: &mut Ims, plan: Option<Vec<MoveOp>>, fl: &mut FastLive) -> bool {
    let Some(plan) = plan else {
        return false;
    };
    let hyp: Vec<(usize, i32)> = plan.iter().map(|&(o, t, _)| (o, t)).collect();
    eval_with_coupled(s, fl, &hyp) < fl.score && try_commit_coupled(s, &plan, fl)
}

// TRLC-LINKS: REQ-TC-971
/// Collect tightly coupled movable descendants of `root` within [`CHAIN_SPAN_LIMIT`] cycles.
fn collect_forward_chain(s: &Ims, root: usize) -> Option<Vec<usize>> {
    let t0 = s.rows.t[root]?;
    let mut seen = BTreeSet::from([root]);
    let mut q = VecDeque::from([root]);
    while let Some(u) = q.pop_front() {
        expand_forward_chain(s, (u, t0), (&mut seen, &mut q))?;
    }
    let mut chain: Vec<usize> = seen.into_iter().collect();
    chain.sort_by_key(|&o| (s.rows.t[o].unwrap_or(0), o));
    (chain.len() >= 2).then_some(chain)
}

// TRLC-LINKS: REQ-TC-971
/// Append movable forward intra-iteration descendants of `u` within `CHAIN_SPAN_LIMIT` of `t0`.
fn expand_forward_chain(
    s: &Ims,
    (u, t0): (usize, i32),
    (seen, q): (&mut BTreeSet<usize>, &mut VecDeque<usize>),
) -> Option<()> {
    for &ei in &s.outs[u] {
        let e = s.edges[ei];
        if e.dist > 0 || e.lat < 0 {
            continue;
        }
        let v = s.rows.node_of(e.to).0;
        let Some(tv) = s.rows.t[v].filter(|&tv| !seen.contains(&v) && tv - t0 <= CHAIN_SPAN_LIMIT)
        else {
            continue;
        };
        let _ = tv;
        if !chain_node_ok(&s.rows, v) || seen.len() >= MAX_CHAIN_LEN {
            return None;
        }
        seen.insert(v);
        q.push_back(v);
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-971
/// Whether node `v` is movable and eligible for atomic chain shifting.
fn chain_node_ok(r: &Rows, v: usize) -> bool {
    movable_node(r, v) && r.cx.unit(v) != Unit::Gather
}

// TRLC-LINKS: REQ-TC-971
/// Earliest cycle `root` may start given external predecessors of `chain` and static `est`.
fn chain_earliest_start(s: &Ims, chain: &[usize], root: usize) -> i32 {
    let set: BTreeSet<usize> = chain.iter().copied().collect();
    let t_root = s.rows.t[root].unwrap_or(0);
    let mut base = s.est[root];
    for &c in chain {
        let off = s.rows.t[c].unwrap_or(t_root) - t_root;
        base = base.max(member_earliest_base(s, (c, off), &set));
    }
    base
}

// TRLC-LINKS: REQ-TC-971
/// Earliest start implied for chain root by member `c` (at relative offset `off`).
fn member_earliest_base(s: &Ims, (c, off): (usize, i32), set: &BTreeSet<usize>) -> i32 {
    let mut base = s.est[c] - off;
    for &ei in &s.ins[c] {
        let e = s.edges[ei];
        let p = s.rows.node_of(e.from).0;
        let tp = (!set.contains(&p))
            .then(|| pred_relaxed_time(s, (e.dist, p)))
            .flatten();
        if let Some(t) = tp {
            base = base.max(t + e.lat - e.dist as i32 * s.rows.ii - off);
        }
    }
    base
}

// TRLC-LINKS: REQ-TC-971
/// Deterministic target start rows for pulling a chain from `t_root` toward `t_base`.
fn pull_target_rows(t_base: i32, t_root: i32) -> Vec<i32> {
    let mut out = vec![t_base, t_base + 2, t_base + 5, (t_base + t_root) / 2];
    out.retain(|&t| t >= t_base && t < t_root);
    out.sort_unstable();
    out.dedup();
    out.truncate(CHAIN_TARGETS);
    out
}

// TRLC-LINKS: REQ-TC-971
/// Build an atomic move plan pulling every op in `chain` near `t_tgt` via free rows or swaps.
fn plan_pull_chain(s: &Ims, chain: &[usize], t_tgt: i32) -> Option<Vec<MoveOp>> {
    let set: BTreeSet<usize> = chain.iter().copied().collect();
    let t_root = s.rows.t[chain[0]]?;
    let mut assigned: BTreeMap<usize, i32> = BTreeMap::new();
    let mut claimed_rows: BTreeSet<(u8, i32)> = BTreeSet::new();
    let mut used_swaps: BTreeSet<usize> = BTreeSet::new();
    let mut plan: Vec<MoveOp> = Vec::new();
    for &c in chain {
        let old = s.rows.t[c]?;
        let min_t = pull_min_for_member(s, (c, t_tgt + (old - t_root)), &assigned);
        if min_t >= old {
            return None;
        }
        let ctx = (&set, &mut claimed_rows, &mut used_swaps, &mut plan);
        let placed_t = assign_pull_member(s, (c, min_t, old), ctx)?;
        assigned.insert(c, placed_t);
    }
    Some(plan)
}

// TRLC-LINKS: REQ-TC-971
/// Earliest feasible cycle for `c` respecting `want` and already-assigned chain predecessors.
fn pull_min_for_member(s: &Ims, (c, want): (usize, i32), assigned: &BTreeMap<usize, i32>) -> i32 {
    let mut lo = want.max(s.est[c]);
    for &ei in &s.ins[c] {
        let e = s.edges[ei];
        let p = s.rows.node_of(e.from).0;
        let pt = assigned.get(&p).copied().or_else(|| {
            if e.dist == 0 && movable_node(&s.rows, p) && s.rows.is_load(p) {
                Some(s.window(p).0)
            } else {
                s.rows.t[p]
            }
        });
        if let Some(tp) = pt {
            lo = lo.max(tp + e.lat - e.dist as i32 * s.rows.ii);
        }
    }
    lo
}

/// Mutable state threaded while building an atomic chain move plan.
type PlanCtx<'a> = (
    &'a BTreeSet<usize>,
    &'a mut BTreeSet<(u8, i32)>,
    &'a mut BTreeSet<usize>,
    &'a mut Vec<MoveOp>,
);

// TRLC-LINKS: REQ-TC-971
/// Compact deterministic tag for hardware unit `u`.
fn unit_tag(u: Unit) -> u8 {
    [
        Unit::Mul,
        Unit::Alu,
        Unit::Mem,
        Unit::Sel,
        Unit::Gather,
        Unit::Call,
        Unit::Move,
        Unit::Via,
    ]
    .iter()
    .position(|&x| x == u)
    .unwrap_or(0) as u8
}

// TRLC-LINKS: REQ-TC-971
/// Assign one pulled chain member `c` into `min_t..old` via a free row or compatible swap.
fn assign_pull_member(
    s: &Ims,
    (c, min_t, old): (usize, i32, i32),
    (set, claimed, used_swaps, plan): PlanCtx<'_>,
) -> Option<i32> {
    let tag = unit_tag(s.rows.cx.unit(c));
    let bus = s.rows.bus_at(c, old);
    for t in min_t..old {
        let mod_r = t.rem_euclid(s.rows.ii);
        if claimed.contains(&(tag, mod_r)) {
            continue;
        }
        if s.rows.fits(c, t) {
            claimed.insert((tag, mod_r));
            plan.push((c, t, bus));
            return Some(t);
        }
        if let Some(q) = find_swap_at_row(s, (c, t, old), (set, used_swaps)) {
            let qb = s.rows.bus_at(q, t);
            claimed.insert((tag, mod_r));
            used_swaps.insert(q);
            plan.push((c, t, bus));
            plan.push((q, old, qb));
            return Some(t);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-971
/// Find a movable same-unit op `q` occupying row `t` (not in `set` or `used_swaps`) whose
/// window allows relocating to `old`.
fn find_swap_at_row(
    s: &Ims,
    (c, t, old): (usize, i32, i32),
    (set, used_swaps): (&BTreeSet<usize>, &BTreeSet<usize>),
) -> Option<usize> {
    let r = &s.rows;
    let unit = r.cx.unit(c);
    let cand = slot_occupant_for_unit(r, (c, unit, t, old))?;
    let q = r.node_of(cand).0;
    if !swap_occupant_ok(s, (c, q, unit, t), (set, used_swaps)) {
        return None;
    }
    in_range(old, relaxed_window(s, q)).then_some(q)
}

// TRLC-LINKS: REQ-TC-971
/// Node currently occupying the hardware slot on row `t` matching `c`'s `unit` (and bus).
fn slot_occupant_for_unit(r: &Rows, (c, unit, t, old): (usize, Unit, i32, i32)) -> Option<usize> {
    let sl = r.mrt.at(t);
    match unit {
        Unit::Mul => sl.mul,
        Unit::Alu => sl.alu,
        Unit::Mem => {
            if r.bus_at(c, old) == Some(Bus::Pm) {
                sl.pm
            } else {
                sl.dm
            }
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-971
/// Whether candidate occupant `q` on row `t` is movable, unused, same-unit, and independent of `c`.
fn swap_occupant_ok(
    s: &Ims,
    (c, q, unit, t): (usize, usize, Unit, i32),
    (set, used_swaps): (&BTreeSet<usize>, &BTreeSet<usize>),
) -> bool {
    if set.contains(&q) || used_swaps.contains(&q) {
        return false;
    }
    if !movable_node(&s.rows, q) || s.rows.cx.unit(q) != unit {
        return false;
    }
    s.rows.t[q] == Some(t) && !has_direct_edge(s, c, q)
}

// TRLC-LINKS: REQ-TC-971
/// Collect a compact backward-closed non-load chain ending at `root` and try pushing it later.
fn try_push_chain_from(s: &mut Ims, root: usize, fl: &mut FastLive) {
    let (Some(chain), Some(t_root)) = (collect_backward_chain(s, root), s.rows.t[root]) else {
        return;
    };
    let t_top = chain_latest_end(s, &chain, root);
    if t_top <= t_root + 1 {
        return;
    }
    for t_tgt in push_target_rows(t_root, t_top) {
        if try_commit_chain_plan(s, plan_push_chain(s, &chain, t_tgt), fl) {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Collect tightly coupled movable non-load ancestors of `root` within [`CHAIN_SPAN_LIMIT`].
fn collect_backward_chain(s: &Ims, root: usize) -> Option<Vec<usize>> {
    let t0 = s.rows.t[root]?;
    let mut seen = BTreeSet::from([root]);
    let mut q = VecDeque::from([root]);
    while let Some(u) = q.pop_front() {
        expand_backward_chain(s, (u, t0), (&mut seen, &mut q))?;
    }
    let mut chain: Vec<usize> = seen.into_iter().collect();
    chain.sort_by_key(|&o| (std::cmp::Reverse(s.rows.t[o].unwrap_or(0)), o));
    (chain.len() >= 2).then_some(chain)
}

// TRLC-LINKS: REQ-TC-971
/// Append movable backward non-load ancestors of `u` within `CHAIN_SPAN_LIMIT` of `t0`.
fn expand_backward_chain(
    s: &Ims,
    (u, t0): (usize, i32),
    (seen, q): (&mut BTreeSet<usize>, &mut VecDeque<usize>),
) -> Option<()> {
    for &ei in &s.ins[u] {
        let Some(p) = backward_chain_cand(s, (ei, t0), seen) else {
            continue;
        };
        if !chain_node_ok(&s.rows, p) || seen.len() >= MAX_CHAIN_LEN {
            return None;
        }
        seen.insert(p);
        q.push_back(p);
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-971
/// Unseen non-load intra-iteration predecessor of `ei` within `CHAIN_SPAN_LIMIT` before `t0`.
fn backward_chain_cand(s: &Ims, (ei, t0): (usize, i32), seen: &BTreeSet<usize>) -> Option<usize> {
    let e = s.edges[ei];
    if e.dist > 0 || e.lat < 0 {
        return None;
    }
    let p = s.rows.node_of(e.from).0;
    if seen.contains(&p) || s.rows.is_load(p) {
        return None;
    }
    s.rows.t[p]
        .filter(|&tp| t0 - tp <= CHAIN_SPAN_LIMIT)
        .map(|_| p)
}

// TRLC-LINKS: REQ-TC-971
/// Latest cycle `root` may end given external consumers of `chain` and static `lst`.
fn chain_latest_end(s: &Ims, chain: &[usize], root: usize) -> i32 {
    let set: BTreeSet<usize> = chain.iter().copied().collect();
    let t_root = s.rows.t[root].unwrap_or(0);
    let mut top = s.lst[root];
    for &c in chain {
        let off = t_root - s.rows.t[c].unwrap_or(t_root);
        top = top.min(member_latest_end(s, (c, off), &set));
    }
    top
}

// TRLC-LINKS: REQ-TC-971
/// Latest end implied for chain root by member `c` (at relative offset `off` before root).
fn member_latest_end(s: &Ims, (c, off): (usize, i32), set: &BTreeSet<usize>) -> i32 {
    let mut top = s.lst[c] + off;
    for &ei in &s.outs[c] {
        let e = s.edges[ei];
        let w = s.rows.node_of(e.to).0;
        let tw = (!set.contains(&w))
            .then(|| succ_relaxed_time(s, (e.dist, w)))
            .flatten();
        if let Some(t) = tw {
            top = top.min(t - e.lat + e.dist as i32 * s.rows.ii + off);
        }
    }
    top
}

// TRLC-LINKS: REQ-TC-971
/// Deterministic target end rows for pushing a chain from `t_root` toward `t_top`.
fn push_target_rows(t_root: i32, t_top: i32) -> Vec<i32> {
    let mut out = vec![t_top, t_top - 2, t_top - 5, (t_root + t_top) / 2];
    out.retain(|&t| t > t_root && t <= t_top);
    out.sort_unstable_by(|a, b| b.cmp(a));
    out.dedup();
    out.truncate(CHAIN_TARGETS);
    out
}

// TRLC-LINKS: REQ-TC-971
/// Build an atomic move plan pushing every op in `chain` near `t_tgt` via free rows or swaps.
fn plan_push_chain(s: &Ims, chain: &[usize], t_tgt: i32) -> Option<Vec<MoveOp>> {
    let set: BTreeSet<usize> = chain.iter().copied().collect();
    let t_root = s.rows.t[chain[0]]?;
    let mut assigned: BTreeMap<usize, i32> = BTreeMap::new();
    let mut claimed_rows: BTreeSet<(u8, i32)> = BTreeSet::new();
    let mut used_swaps: BTreeSet<usize> = BTreeSet::new();
    let mut plan: Vec<MoveOp> = Vec::new();
    for &c in chain {
        let old = s.rows.t[c]?;
        let max_t = push_max_for_member(s, (c, t_tgt - (t_root - old)), &assigned);
        if max_t <= old {
            return None;
        }
        let ctx = (&set, &mut claimed_rows, &mut used_swaps, &mut plan);
        let placed_t = assign_push_member(s, (c, old, max_t), ctx)?;
        assigned.insert(c, placed_t);
    }
    Some(plan)
}

// TRLC-LINKS: REQ-TC-971
/// Latest feasible cycle for `c` respecting `want` and already-assigned chain successors.
fn push_max_for_member(s: &Ims, (c, want): (usize, i32), assigned: &BTreeMap<usize, i32>) -> i32 {
    let mut hi = want.min(s.lst[c]);
    for &ei in &s.outs[c] {
        let e = s.edges[ei];
        let w = s.rows.node_of(e.to).0;
        let is_st = matches!(s.rows.cx.g.ops[w].kind, Kind::Store { .. });
        let wt = assigned.get(&w).copied().or_else(|| {
            if e.dist == 0 && movable_node(&s.rows, w) && is_st {
                Some(s.window(w).1)
            } else {
                s.rows.t[w]
            }
        });
        if let Some(tw) = wt {
            hi = hi.min(tw - e.lat + e.dist as i32 * s.rows.ii);
        }
    }
    hi
}

// TRLC-LINKS: REQ-TC-971
/// Assign one pushed chain member `c` into `(old + 1)..=max_t` via a free row or swap.
fn assign_push_member(
    s: &Ims,
    (c, old, max_t): (usize, i32, i32),
    (set, claimed, used_swaps, plan): PlanCtx<'_>,
) -> Option<i32> {
    let tag = unit_tag(s.rows.cx.unit(c));
    let bus = s.rows.bus_at(c, old);
    for t in (old + 1..=max_t).rev() {
        let mod_r = t.rem_euclid(s.rows.ii);
        if claimed.contains(&(tag, mod_r)) {
            continue;
        }
        if s.rows.fits(c, t) {
            claimed.insert((tag, mod_r));
            plan.push((c, t, bus));
            return Some(t);
        }
        if let Some(q) = find_swap_at_row(s, (c, t, old), (set, used_swaps)) {
            let qb = s.rows.bus_at(q, t);
            claimed.insert((tag, mod_r));
            used_swaps.insert(q);
            plan.push((c, t, bus));
            plan.push((q, old, qb));
            return Some(t);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-971
/// Atomically commit `moves` into `s.rows`, checking `s.edges_hold()`, syncing `fl`, or rolling back.
fn try_commit_moves(s: &mut Ims, moves: &[MoveOp], fl: &mut FastLive) -> bool {
    let ops: Vec<usize> = moves.iter().map(|&(o, _, _)| o).collect();
    if !all_distinct_movable(&s.rows, &ops) {
        return false;
    }
    let Some(snaps) = snapshot_list(&s.rows, &ops) else {
        return false;
    };
    if apply_raw_moves(s, moves) {
        fl.sync_ops(s, &ops);
        return true;
    }
    rollback_snaps(s, snaps);
    false
}

// TRLC-LINKS: REQ-TC-971
/// Whether every node in `ops` is distinct and movable.
fn all_distinct_movable(r: &Rows, ops: &[usize]) -> bool {
    let mut seen = BTreeSet::new();
    ops.iter().all(|&o| movable_node(r, o) && seen.insert(o))
}

// TRLC-LINKS: REQ-TC-971
/// Snapshot `(op, old_time, claims)` for every op in `ops`.
fn snapshot_list(r: &Rows, ops: &[usize]) -> Option<Vec<Snap>> {
    ops.iter()
        .map(|&o| r.snapshot(o).map(|(t, c)| (o, t, c)))
        .collect()
}

// TRLC-LINKS: REQ-TC-971
/// Remove all ops in `moves`, re-place them at their target rows/buses, and check `edges_hold`.
fn apply_raw_moves(s: &mut Ims, moves: &[MoveOp]) -> bool {
    for &(o, _, _) in moves {
        s.rows.take(o);
    }
    for &(o, t, bus) in moves {
        if !put_move_op(s, (o, t, bus)) {
            return false;
        }
    }
    s.edges_hold()
}

// TRLC-LINKS: REQ-TC-971
/// Place node `o` at `t`, preserving `bus` for memory ops (falling back to any fitting bus).
fn put_move_op(s: &mut Ims, (o, t, bus): MoveOp) -> bool {
    if t < 0 || t > s.limit() {
        return false;
    }
    let keep_bus =
        s.rows.cx.unit(o) == Unit::Mem && (s.rows.p.chains || !wave::shares_rec_tab(&s.rows, o, t));
    if keep_bus && bus.is_some_and(|b| s.rows.put_on(o, t, b)) {
        return true;
    }
    s.rows.put(o, t)
}

// TRLC-LINKS: REQ-TC-971
/// Whether a direct precedence edge exists between `a` and `b` in either direction.
fn has_direct_edge(s: &Ims, a: usize, b: usize) -> bool {
    if !both_movable(&s.rows, a, b) {
        return true;
    }
    let out_ab = s.outs[a]
        .iter()
        .any(|&ei| s.edges[ei].dist == 0 && s.rows.node_of(s.edges[ei].to).0 == b);
    let out_ba = s.outs[b]
        .iter()
        .any(|&ei| s.edges[ei].dist == 0 && s.rows.node_of(s.edges[ei].to).0 == a);
    out_ab || out_ba
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Model;
    use crate::prep::Ctx;
    use crate::rows::Params;
    use sharc_isa::target::Cpu;

    // TRLC-LINKS: REQ-TC-971
    /// Zero-empty-row packed kernel (`8 Muls + 8 Alus = 8` packed pairs at `II = 8`) with 6
    /// pinned registers (`file_cap = 10`, balanced across all 4 MF groups).
    fn zero_empty_packed_ksd() -> String {
        let mut t = String::from(
            "kernel zpack\nlanes 1\nregion A stream step=4 bus=any\n\
             region OUT stream step=4 bus=dm\n",
        );
        for (i, r) in [0, 1, 4, 8, 9, 12].into_iter().enumerate() {
            t += &format!("pin p{i} r{r} 1.0\n");
        }
        for c in 0..4 {
            let (pm, pa) = if c >= 2 { ("p0", "p3") } else { ("p2", "p5") };
            t += &format!(
                "x{c} = load A@{c}\nm{c}0 = fmul x{c} {pm}\na{c}0 = fadd m{c}0 {pa}\n\
                 m{c}1 = fmul a{c}0 {pm}\na{c}1 = fadd m{c}1 {pa}\nstore OUT@{c} a{c}1\n"
            );
        }
        t
    }

    // TRLC-LINKS: REQ-TC-971
    /// Place all 4 chains into `II = 8` with 8/8 packed rows (zero empty compute rows) and
    /// stretched load/store lifetimes that overflow `file_cap = 8`.
    fn place_stretched_packed(s: &mut Ims) {
        let m1_t = [13, 14, 15, 20];
        let a1_t = [16, 17, 18, 27];
        let st_t = [24, 25, 26, 28];
        for c in 0..4usize {
            let base = c * 6;
            let ci = c as i32;
            assert!(s.rows.put_on(base, ci, Bus::Pm));
            assert!(s.rows.put(base + 1, 8 + ci));
            assert!(s.rows.put(base + 2, 12 + ci));
            assert!(s.rows.put(base + 3, m1_t[c]));
            assert!(s.rows.put(base + 4, a1_t[c]));
            assert!(s.rows.put_on(base + 5, st_t[c], Bus::Dm));
        }
        assert!(s.edges_hold());
    }

    // TRLC-LINKS: REQ-TC-971
    /// Zero-empty-row compaction (`pack_repair::compact`) resolves a register-file overflow on
    /// a 100%-packed schedule (0 empty compute rows) so it colours, emits, and validates.
    #[test]
    fn compact_reduces_zero_empty_row_packed_overflow() {
        let d = crate::ksd::parse(&zero_empty_packed_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let p = Params {
            gap: 60,
            stages: 4,
            swing: true,
            ..Params::default()
        };
        let mut s = Ims::new(Rows::new(&cx, &p, 8), None).expect("ims");
        place_stretched_packed(&mut s);
        orient::refresh_hints(&mut s);
        assert!(eval::evaluate(&s).file_excess > 0);
        assert!((0..8).all(|q| s.rows.mrt.at(q).mul.is_some() && s.rows.mrt.at(q).alu.is_some()));
        assert!(compact(&mut s));
        orient::refresh_hints(&mut s);
        assert_eq!(eval::evaluate(&s).file_excess, 0);
        s.split_loads();
        let sched = crate::color::color(&s).expect("color after zero-empty compaction");
        let k = crate::emit::emit(&cx, &sched).expect("emit");
        crate::validate::validate(&cx, &sched, &k).expect("validate");
    }
}
