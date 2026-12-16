// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Exact UNSAT-core-guided colouring repair for `KSYN_SWING` (REQ-TC-918): when a schedule
//! satisfies register-file and MF role-group bounds yet fails circular-arc or Hall list
//! colouring, extracts an exact UNSAT core via [`crate::colorsat::diagnose`] and applies
//! bounded targeted moves (free-component orientation flips, core reader unpacking/re-pairing,
//! core arc shortening, and core pair-shifts) to break the exact obstruction.

use std::collections::BTreeSet;

use super::eval::{self, EvalReport, UnitInfo};
use super::orient;
use super::repair::{self, Snap};
use crate::colorsat::{self, Core, Diag, Lives};
use crate::ims::Ims;
use crate::ir::Unit;
use crate::rows::Rows;

/// Maximum UNSAT-core repair rounds per schedule.
const FIX_ROUNDS: usize = 4;
/// Deterministic cap on incremental SAT core checks per [`resolve`] call.
const SAT_BUDGET: usize = 16;
/// Maximum core units targeted per repair stage.
const CORE_UNIT_CAP: usize = 16;
/// Maximum destination rows tried per single-op core move.
const CORE_ROW_CAP: usize = 12;
/// Maximum solo swap partners tried per packed core reader.
const CORE_SWAP_CAP: usize = 16;

/// Exact colourability status of a bounds-fitting [`EvalReport`].
pub(crate) enum ColorStatus {
    Colorable,
    Unsat(Core),
    Unknown,
}

/// Outcome of one targeted UNSAT-core repair round.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RoundOutcome {
    Solved,
    Improved,
    Stuck,
}

/// Verdict of one tentative schedule move during UNSAT-core repair.
#[derive(Clone, Copy, PartialEq, Eq)]
enum MoveVerdict {
    Solved,
    Improved,
    Reject,
}

/// Lexicographic core severity minimized when a move shrinks without fully solving the core:
/// `(pure_wrap, narrowed_len, core_len, at_file_cap, sum_live)`.
type CoreRank = (bool, usize, usize, usize, i64);

/// Mutable state maintained across bounded UNSAT-core repair rounds.
struct FixState {
    report: EvalReport,
    core: Core,
    hints: Vec<Option<bool>>,
    sat_left: usize,
}

// TRLC-LINKS: REQ-TC-918
/// Fast 3-order greedy circular-arc colourability check mirroring `crate::color::assign_in`
/// (zero SAT calls when greedy succeeds).
pub(crate) fn greedy_colorable(rep: &EvalReport) -> bool {
    if !eval::fits_color_bounds(rep.score) {
        return false;
    }
    if rep.units.is_empty() {
        return true;
    }
    let cut = cut_row(rep);
    let order_units = sorted_units(rep, cut);
    (0..3u8).any(|ord| greedy_order(rep, &order_units, ord))
}

// TRLC-LINKS: REQ-TC-918
/// Emptiest modulo row `0..ii` (matching `crate::color::assign_in`).
fn cut_row(rep: &EvalReport) -> usize {
    let ii = rep.ii as usize;
    (0..ii)
        .min_by_key(|&q| {
            let live = rep
                .units
                .iter()
                .filter(|u| eval::has_row(&u.cells, q))
                .count();
            (live, q)
        })
        .unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-918
/// Unit indices ordered with arcs crossing `cut` first, then by start offset past `cut`.
fn sorted_units(rep: &EvalReport, cut: usize) -> Vec<usize> {
    let ii = rep.ii;
    let mut idxs: Vec<usize> = (0..rep.units.len()).collect();
    idxs.sort_by_key(|&u| {
        let crosses = eval::has_row(&rep.units[u].cells, cut);
        (
            !crosses,
            (rep.units[u].w + 1 - cut as i32).rem_euclid(ii),
            u,
        )
    });
    idxs
}

// TRLC-LINKS: REQ-TC-918
/// Attempt greedy register assignment for one register-priority `order` (`0..3`).
fn greedy_order(rep: &EvalReport, order_units: &[usize], order: u8) -> bool {
    let words = (rep.ii as usize).div_ceil(64).max(1);
    let mut used = vec![vec![0u64; words]; 16];
    for &u in order_units {
        let Some(r) = pick_greedy_reg(rep, (&used, u, order)) else {
            return false;
        };
        for (a, b) in used[r as usize].iter_mut().zip(&rep.units[u].cells) {
            *a |= *b;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-918
/// First free register for unit `u` under greedy preference `order`.
fn pick_greedy_reg(rep: &EvalReport, (used, u, order): (&[Vec<u64>], usize, u8)) -> Option<u8> {
    let unit = &rep.units[u];
    let prev = unit.w.rem_euclid(rep.ii) as usize;
    let mut regs: Vec<u8> = (0..16u8)
        .filter(|&r| ((unit.mask >> r) & 1 != 0) && !reg_meets(&used[r as usize], &unit.cells))
        .collect();
    let narrowed = u8::from(unit.mask != rep.full_mask);
    match order {
        0 => regs.sort_by_key(|&r| (!eval::has_row(&used[r as usize], prev), narrowed, r)),
        1 => regs.sort_by_key(|&r| {
            (
                !eval::has_row(&used[r as usize], prev),
                std::cmp::Reverse(r),
            )
        }),
        _ => {}
    }
    regs.first().copied()
}

// TRLC-LINKS: REQ-TC-918
/// Whether register occupancy bitset `used` overlaps unit bitset `cells`.
fn reg_meets(used: &[u64], cells: &[u64]) -> bool {
    used.iter().zip(cells).any(|(a, b)| a & b != 0)
}

// TRLC-LINKS: REQ-TC-918
/// Exact colourability check for a bounds-fitting [`EvalReport`]: tries fast greedy first,
/// falling back to [`crate::colorsat::diagnose`] for exact SAT/UNSAT-core separation.
pub(crate) fn check_report(rep: &EvalReport, cap_ms: u64) -> ColorStatus {
    if !eval::fits_color_bounds(rep.score) {
        return ColorStatus::Unknown;
    }
    if greedy_colorable(rep) {
        return ColorStatus::Colorable;
    }
    let idxs: Vec<usize> = (0..rep.units.len()).collect();
    let cells: Vec<Vec<u64>> = rep.units.iter().map(|u| u.cells.clone()).collect();
    let mask: Vec<u16> = rep.units.iter().map(|u| u.mask).collect();
    let lives = Lives {
        cells: &cells,
        mask: &mask,
    };
    match colorsat::diagnose(&idxs, lives, (rep.full_mask, colorsat::CORE_EFFORT, cap_ms)) {
        Ok(Diag::Sat(_)) => ColorStatus::Colorable,
        Ok(Diag::Unsat(core)) => ColorStatus::Unsat(core),
        Ok(Diag::Unknown) | Err(_) => ColorStatus::Unknown,
    }
}

// TRLC-LINKS: REQ-TC-918
/// Whether placed schedule `s` fits register bounds and admits an exact register colouring.
pub(crate) fn is_colorable(s: &Ims) -> bool {
    let rep = eval::evaluate(s);
    eval::fits_color_bounds(rep.score)
        && matches!(check_report(&rep, s.rows.p.cap()), ColorStatus::Colorable)
}

// TRLC-LINKS: REQ-TC-918, REQ-TC-1011
/// When `s` fits register bounds yet fails exact list colouring, resolve the extracted UNSAT
/// core via bounded orientation flips, core reader unpacking, arc shortening, and pair-shifts;
/// also runs a zero-SAT greedy-escape pass unpacking at-cap MF-group units if SAT hits
/// `CORE_EFFORT` (`Unknown`) or core repair stalls. Returns `true` iff proven colourable.
pub(crate) fn resolve(s: &mut Ims, report: &mut EvalReport, hints: &mut Vec<Option<bool>>) -> bool {
    if !eval::fits_color_bounds(report.score) {
        return false;
    }
    let core = match check_report(report, s.rows.p.cap()) {
        ColorStatus::Colorable => return true,
        ColorStatus::Unsat(core) => core,
        ColorStatus::Unknown => return try_greedy_escape(s, report, hints),
    };
    if refine_narrow_core(s, &core, (report, hints)) {
        return true;
    }
    if run_fix_loop(s, (report, hints), core) {
        return true;
    }
    try_greedy_escape(s, report, hints)
}

// TRLC-LINKS: REQ-TC-918, REQ-TC-1011
/// When the UNSAT `core` has narrowed units and is not purely wrap-induced, try a SAT
/// orientation-hint refinement; on success refresh `report` and `hints`.
fn refine_narrow_core(
    s: &mut Ims,
    core: &Core,
    (report, hints): (&mut EvalReport, &mut Vec<Option<bool>>),
) -> bool {
    let has_narrow = !core.pure_wrap && !core.narrowed.is_empty();
    if !has_narrow || !orient::refine_hints_sat(s) {
        return false;
    }
    *report = eval::evaluate(s);
    *hints = s.rows.orient_hints();
    true
}

// TRLC-LINKS: REQ-TC-1011
/// Zero-SAT greedy-escape pass: unpacks longest-lived units bound to at-cap MF groups via
/// 1-op partner re-pairing or compute-free moves, accepting the first move that makes the
/// schedule immediately `greedy_colorable` without spending any SAT conflicts.
fn try_greedy_escape(s: &mut Ims, report: &mut EvalReport, hints: &mut Vec<Option<bool>>) -> bool {
    let cands = tight_group_units(report);
    for ui in cands {
        let ops = unit_packed_readers(s, &report.units[ui]);
        if ops.is_empty() {
            continue;
        }
        if greedy_unpack_ops(s, &ops, (report, hints)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-1011
/// Longest-lived units bound to an at-cap MF role group (`4/4` or `3/3`), capped at 16.
fn tight_group_units(rep: &EvalReport) -> Vec<usize> {
    let mut ranked: Vec<(u32, usize)> = rep
        .units
        .iter()
        .enumerate()
        .filter(|(_, u)| u.bound_group.is_some())
        .map(|(i, u)| (u.life, i))
        .collect();
    ranked.sort_by_key(|&(life, i)| (std::cmp::Reverse(life), i));
    ranked.into_iter().take(16).map(|(_, i)| i).collect()
}

// TRLC-LINKS: REQ-TC-1011
/// Try atomically unpacking `ops` (via compute-free or 0-row partner re-pairing), accepting iff
/// `fits_color_bounds` and `greedy_colorable` succeed.
fn greedy_unpack_ops(
    s: &mut Ims,
    ops: &[usize],
    (report, hints): (&mut EvalReport, &mut Vec<Option<bool>>),
) -> bool {
    let mut snaps: Vec<Snap> = Vec::new();
    let mut touched = BTreeSet::new();
    let ok = ops
        .iter()
        .all(|&o| unpack_recorded_one(s, o, (&mut snaps, &mut touched)));
    if ok && s.edges_hold() {
        orient::refresh_hints(s);
        let rep = eval::evaluate(s);
        if eval::fits_color_bounds(rep.score) && greedy_colorable(&rep) {
            *report = rep;
            *hints = s.rows.orient_hints();
            return true;
        }
        s.rows.set_orient_hints(hints.clone());
    }
    repair::rollback_snaps(s, snaps);
    false
}

// TRLC-LINKS: REQ-TC-918
/// Run bounded UNSAT-core repair rounds starting from `core`, writing final state back.
fn run_fix_loop(
    s: &mut Ims,
    (report, hints): (&mut EvalReport, &mut Vec<Option<bool>>),
    core: Core,
) -> bool {
    let mut st = FixState {
        report: eval::evaluate(s),
        core,
        hints: hints.clone(),
        sat_left: SAT_BUDGET,
    };
    let mut solved = false;
    for _ in 0..FIX_ROUNDS {
        match run_fix_round(s, &mut st) {
            RoundOutcome::Solved => {
                solved = true;
                break;
            }
            RoundOutcome::Improved => {}
            RoundOutcome::Stuck => break,
        }
    }
    *report = st.report;
    *hints = st.hints;
    s.rows.set_orient_hints(hints.clone());
    solved
}

// TRLC-LINKS: REQ-TC-918
/// One repair round: free orientation flips, core narrowed unpacking, core arc shortening,
/// and core pair-shifts.
fn run_fix_round(s: &mut Ims, st: &mut FixState) -> RoundOutcome {
    if !st.core.pure_wrap && !st.core.narrowed.is_empty() {
        if try_orient_step(s, st) {
            return RoundOutcome::Solved;
        }
        let got = try_unpack_narrowed(s, st);
        if got != RoundOutcome::Stuck {
            return got;
        }
    }
    let got = try_shorten_core(s, st);
    if got != RoundOutcome::Stuck {
        return got;
    }
    try_pair_shift_core(s, st)
}

// TRLC-LINKS: REQ-TC-918
/// Try resolving the current non-wrap core purely by flipping free commutative orientations.
fn try_orient_step(s: &mut Ims, st: &mut FixState) -> bool {
    if !orient::refine_hints_sat(s) {
        return false;
    }
    st.report = eval::evaluate(s);
    st.hints = s.rows.orient_hints();
    true
}

// TRLC-LINKS: REQ-TC-918
/// Lexicographic progress rank of an UNSAT core and its [`EvalReport`].
fn core_rank(core: &Core, rep: &EvalReport) -> CoreRank {
    (
        core.pure_wrap,
        core.narrowed.len(),
        core.units.len(),
        rep.score.3,
        rep.score.6,
    )
}

// TRLC-LINKS: REQ-TC-918
/// Evaluate a tentative schedule move: keeps `Solved` or strictly lower `CoreRank`, else reverts hints.
fn evaluate_move(s: &mut Ims, st: &mut FixState) -> MoveVerdict {
    orient::refresh_hints(s);
    let rep = eval::evaluate(s);
    if !eval::fits_color_bounds(rep.score) {
        s.rows.set_orient_hints(st.hints.clone());
        return MoveVerdict::Reject;
    }
    if greedy_colorable(&rep) {
        return accept_solved(s, rep, st);
    }
    evaluate_move_sat(s, rep, st)
}

// TRLC-LINKS: REQ-TC-918
/// Run bounded SAT check for a non-greedy-colourable tentative move.
fn evaluate_move_sat(s: &mut Ims, rep: EvalReport, st: &mut FixState) -> MoveVerdict {
    if st.sat_left == 0 {
        s.rows.set_orient_hints(st.hints.clone());
        return MoveVerdict::Reject;
    }
    st.sat_left -= 1;
    match check_report(&rep, s.rows.p.cap()) {
        ColorStatus::Colorable => accept_solved(s, rep, st),
        ColorStatus::Unsat(nc) if core_rank(&nc, &rep) < core_rank(&st.core, &st.report) => {
            st.report = rep;
            st.core = nc;
            st.hints = s.rows.orient_hints();
            MoveVerdict::Improved
        }
        ColorStatus::Unsat(_) | ColorStatus::Unknown => {
            s.rows.set_orient_hints(st.hints.clone());
            MoveVerdict::Reject
        }
    }
}

// TRLC-LINKS: REQ-TC-918
/// Commit a colourable state into `st` and report [`MoveVerdict::Solved`].
fn accept_solved(s: &Ims, rep: EvalReport, st: &mut FixState) -> MoveVerdict {
    st.report = rep;
    st.hints = s.rows.orient_hints();
    MoveVerdict::Solved
}

// TRLC-LINKS: REQ-TC-918
/// Convert an accepted [`MoveVerdict`] into its matching [`RoundOutcome`].
fn verdict_to_round(v: MoveVerdict) -> RoundOutcome {
    match v {
        MoveVerdict::Solved => RoundOutcome::Solved,
        MoveVerdict::Improved => RoundOutcome::Improved,
        MoveVerdict::Reject => RoundOutcome::Stuck,
    }
}

// TRLC-LINKS: REQ-TC-918
/// Longest-lived unit indices from `idxs`, capped at `cap` (deterministic tie-break by index).
fn ranked_core_units(rep: &EvalReport, idxs: &[usize], cap: usize) -> Vec<usize> {
    let mut ranked: Vec<(u32, usize)> = idxs.iter().map(|&i| (rep.units[i].life, i)).collect();
    ranked.sort_by_key(|&(life, i)| (std::cmp::Reverse(life), i));
    ranked.into_iter().take(cap).map(|(_, i)| i).collect()
}

// TRLC-LINKS: REQ-TC-918
/// Unpack or solo-swap packed readers of units in `st.core.narrowed`.
fn try_unpack_narrowed(s: &mut Ims, st: &mut FixState) -> RoundOutcome {
    let targets = ranked_core_units(&st.report, &st.core.narrowed, CORE_UNIT_CAP / 2);
    for ui in targets {
        if st.sat_left == 0 {
            break;
        }
        let ops = unit_packed_readers(s, &st.report.units[ui]);
        let got = try_unpack_unit(s, &ops, st);
        if got != RoundOutcome::Stuck {
            return got;
        }
    }
    RoundOutcome::Stuck
}

// TRLC-LINKS: REQ-TC-918
/// Packed compute ops reading unit `u` (preferring reads inside `u`'s live span for split loads).
fn unit_packed_readers(s: &Ims, u: &UnitInfo) -> Vec<usize> {
    let all = repair::packed_readers(s, u.val);
    let r = &s.rows;
    let target = r.val_units[u.val];
    let in_span: Vec<usize> = all
        .iter()
        .copied()
        .filter(|&o| op_reads_unit_in_span(s, o, (target, u.w, u.e)))
        .collect();
    if in_span.is_empty() {
        all
    } else {
        in_span
    }
}

// TRLC-LINKS: REQ-TC-918
/// Whether packed op `o` reads register unit `target` at a time inside `(w, e]`.
fn op_reads_unit_in_span(s: &Ims, o: usize, (target, w, e): (usize, i32, i32)) -> bool {
    let r = &s.rows;
    r.cx.g.ops[o].srcs.iter().enumerate().any(|(pos, &v)| {
        let rt = s.read_time((o, pos));
        r.val_units[v] == target && rt > w && rt <= e
    })
}

// TRLC-LINKS: REQ-TC-918
/// Try atomic unpacking, then single-op unpacking/re-pairing and solo-swapping for `ops`.
fn try_unpack_unit(s: &mut Ims, ops: &[usize], st: &mut FixState) -> RoundOutcome {
    let atomic = if ops.len() > 1 {
        try_atomic_unpack(s, ops, st)
    } else {
        MoveVerdict::Reject
    };
    if atomic != MoveVerdict::Reject {
        return verdict_to_round(atomic);
    }
    try_unpack_each_op(s, ops, st)
}

// TRLC-LINKS: REQ-TC-918
/// Try unpacking or solo-swapping each individual packed op in `ops`.
fn try_unpack_each_op(s: &mut Ims, ops: &[usize], st: &mut FixState) -> RoundOutcome {
    for &o in ops {
        if st.sat_left == 0 {
            break;
        }
        let v = try_unpack_or_swap_one(s, o, st);
        if v != MoveVerdict::Reject {
            return verdict_to_round(v);
        }
    }
    RoundOutcome::Stuck
}

// TRLC-LINKS: REQ-TC-918
/// Try unpacking packed op `o` or swapping it with a solo same-unit op.
fn try_unpack_or_swap_one(s: &mut Ims, o: usize, st: &mut FixState) -> MoveVerdict {
    let v = try_unpack_single_op(s, o, st);
    if v != MoveVerdict::Reject {
        return v;
    }
    try_swap_solo_op(s, o, st)
}

// TRLC-LINKS: REQ-TC-918
/// Atomically unpack all packed readers `ops` of a narrowed core unit before evaluating once.
fn try_atomic_unpack(s: &mut Ims, ops: &[usize], st: &mut FixState) -> MoveVerdict {
    let mut snaps: Vec<Snap> = Vec::new();
    let mut touched = BTreeSet::new();
    let all_ok = ops
        .iter()
        .all(|&o| unpack_recorded_one(s, o, (&mut snaps, &mut touched)));
    if all_ok && s.edges_hold() {
        let v = evaluate_move(s, st);
        if v != MoveVerdict::Reject {
            return v;
        }
    }
    repair::rollback_snaps(s, snaps);
    MoveVerdict::Reject
}

// TRLC-LINKS: REQ-TC-918
/// Move `o`'s partner onto a free same-unit row or `o` onto a compute-free row, recording snaps.
fn unpack_recorded_one(
    s: &mut Ims,
    o: usize,
    (snaps, touched): (&mut Vec<Snap>, &mut BTreeSet<usize>),
) -> bool {
    let Some(partner) = repair::partner_of(&s.rows, o) else {
        return true;
    };
    let p_rows = partner_unpack_rows(s, partner);
    if move_rows_recorded(s, (partner, &p_rows), (snaps, touched)) {
        return true;
    }
    let o_rows = s.rows.t[o]
        .map(|old| repair::solo_compute_rows(&s.rows, old, s.window(o)))
        .unwrap_or_default();
    move_rows_recorded(s, (o, &o_rows), (snaps, touched))
}

// TRLC-LINKS: REQ-TC-918
/// Candidate rows where moving `partner` unpacks its current row: empty compute rows first,
/// then rows with only `partner`'s slot free (0-row re-pairing).
fn partner_unpack_rows(s: &Ims, partner: usize) -> Vec<i32> {
    let Some(old) = s.rows.t[partner] else {
        return Vec::new();
    };
    let (lo, hi) = s.window(partner);
    let unit = s.rows.cx.unit(partner);
    let mut rows: Vec<i32> = (lo..=hi)
        .filter(|&t| t != old && slot_free_for(&s.rows, t, unit))
        .collect();
    rows.sort_by_key(|&t| (!is_compute_free(&s.rows, t), (t - old).abs(), t));
    rows.truncate(CORE_ROW_CAP);
    rows
}

// TRLC-LINKS: REQ-TC-918
/// Whether row `t` has `unit`'s compute slot open.
fn slot_free_for(r: &Rows, t: i32, unit: Unit) -> bool {
    let sl = r.mrt.at(t);
    match unit {
        Unit::Mul => sl.mul.is_none(),
        Unit::Alu => sl.alu.is_none(),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-918
/// Whether row `t` has both `Mul` and `Alu` compute slots open.
fn is_compute_free(r: &Rows, t: i32) -> bool {
    let sl = r.mrt.at(t);
    sl.mul.is_none() && sl.alu.is_none()
}

// TRLC-LINKS: REQ-TC-918
/// Relocate movable op `o` to the first legal row in `rows`, recording its snapshot once.
fn move_rows_recorded(
    s: &mut Ims,
    (o, rows): (usize, &[i32]),
    (snaps, touched): (&mut Vec<Snap>, &mut BTreeSet<usize>),
) -> bool {
    if !repair::movable_node(&s.rows, o) {
        return false;
    }
    let Some((old, claims)) = s.rows.snapshot(o) else {
        return false;
    };
    s.rows.take(o);
    for &t in rows {
        if !s.rows.put(o, t) || !s.edges_hold() {
            s.rows.take(o);
            continue;
        }
        if touched.insert(o) {
            snaps.push((o, old, claims));
        }
        return true;
    }
    s.rows.restore(o, old, claims);
    false
}

// TRLC-LINKS: REQ-TC-918
/// Try unpacking packed op `o` by moving its partner (empty or re-pair row) or moving `o` solo.
fn try_unpack_single_op(s: &mut Ims, o: usize, st: &mut FixState) -> MoveVerdict {
    let Some(partner) = repair::partner_of(&s.rows, o) else {
        return MoveVerdict::Reject;
    };
    let v = try_move_partner_away(s, partner, st);
    if v != MoveVerdict::Reject {
        return v;
    }
    try_move_op_solo(s, o, st)
}

// TRLC-LINKS: REQ-TC-918
/// Try moving `partner` to any open same-unit row in its window to unpack its paired op.
fn try_move_partner_away(s: &mut Ims, partner: usize, st: &mut FixState) -> MoveVerdict {
    if !repair::movable_node(&s.rows, partner) {
        return MoveVerdict::Reject;
    }
    let Some((old, claims)) = s.rows.snapshot(partner) else {
        return MoveVerdict::Reject;
    };
    let rows = partner_unpack_rows(s, partner);
    try_move_rows_core(s, (partner, old, claims), (&rows, st))
}

// TRLC-LINKS: REQ-TC-918
/// Try moving packed op `o` onto a compute-free row in its `[lo, hi]` window.
fn try_move_op_solo(s: &mut Ims, o: usize, st: &mut FixState) -> MoveVerdict {
    if !repair::movable_node(&s.rows, o) {
        return MoveVerdict::Reject;
    }
    let Some((old, claims)) = s.rows.snapshot(o) else {
        return MoveVerdict::Reject;
    };
    let mut rows = repair::solo_compute_rows(&s.rows, old, s.window(o));
    rows.truncate(CORE_ROW_CAP);
    try_move_rows_core(s, (o, old, claims), (&rows, st))
}

// TRLC-LINKS: REQ-TC-918
/// Try swapping packed op `o` with a solo same-unit op inside `o`'s window (0 extra rows).
fn try_swap_solo_op(s: &mut Ims, o: usize, st: &mut FixState) -> MoveVerdict {
    if !repair::movable_node(&s.rows, o) {
        return MoveVerdict::Reject;
    }
    let Some(t1) = s.rows.t[o] else {
        return MoveVerdict::Reject;
    };
    let mut cands = repair::solo_same_unit(&s.rows, o, s.window(o));
    cands.truncate(CORE_SWAP_CAP);
    for o2 in cands {
        if st.sat_left == 0 {
            break;
        }
        let v = try_swap_pair_core(s, (o, t1, o2), st);
        if v != MoveVerdict::Reject {
            return v;
        }
    }
    MoveVerdict::Reject
}

// TRLC-LINKS: REQ-TC-918
/// Attempt swapping `o` (at `t1`) with solo op `o2`, keeping if the UNSAT core improves or solves.
fn try_swap_pair_core(
    s: &mut Ims,
    (o, t1, o2): (usize, i32, usize),
    st: &mut FixState,
) -> MoveVerdict {
    let (lo2, hi2) = s.window(o2);
    if t1 < lo2 || t1 > hi2 {
        return MoveVerdict::Reject;
    }
    let (Some((_, c1)), Some((t2, c2))) = (s.rows.snapshot(o), s.rows.snapshot(o2)) else {
        return MoveVerdict::Reject;
    };
    s.rows.take(o);
    s.rows.take(o2);
    if s.rows.put(o, t2) && s.rows.put(o2, t1) && s.edges_hold() {
        let v = evaluate_move(s, st);
        if v != MoveVerdict::Reject {
            return v;
        }
    }
    repair::rollback_snaps(s, vec![(o, t1, c1), (o2, t2, c2)]);
    MoveVerdict::Reject
}

// TRLC-LINKS: REQ-TC-918
/// Shorten lifetimes of units in `st.core.units` via single-op producer/reader row shifts.
fn try_shorten_core(s: &mut Ims, st: &mut FixState) -> RoundOutcome {
    let targets: Vec<(Option<usize>, Option<usize>)> =
        ranked_core_units(&st.report, &st.core.units, CORE_UNIT_CAP)
            .into_iter()
            .map(|i| (st.report.units[i].prod_op, st.report.units[i].last_reader))
            .collect();
    for pair in targets {
        if st.sat_left == 0 {
            break;
        }
        let got = try_shorten_unit(s, pair, st);
        if got != RoundOutcome::Stuck {
            return got;
        }
    }
    RoundOutcome::Stuck
}

// TRLC-LINKS: REQ-TC-918
/// Try pushing `prod_op` later and pulling `last_reader` earlier for one core unit.
fn try_shorten_unit(
    s: &mut Ims,
    (prod_op, last_reader): (Option<usize>, Option<usize>),
    st: &mut FixState,
) -> RoundOutcome {
    let v = try_opt_shift(s, (prod_op, true), st);
    if v != MoveVerdict::Reject {
        return verdict_to_round(v);
    }
    let reader = last_reader.filter(|_| st.sat_left > 0);
    verdict_to_round(try_opt_shift(s, (reader, false), st))
}

// TRLC-LINKS: REQ-TC-918
/// Shift optional op `opt` later (`later = true`) or earlier (`later = false`) if present.
fn try_opt_shift(
    s: &mut Ims,
    (opt, later): (Option<usize>, bool),
    st: &mut FixState,
) -> MoveVerdict {
    opt.map_or(MoveVerdict::Reject, |o| try_shift_op(s, (o, later), st))
}

// TRLC-LINKS: REQ-TC-918
/// Shift single op `o` later (`later = true`) or earlier (`later = false`) inside its window.
fn try_shift_op(s: &mut Ims, (o, later): (usize, bool), st: &mut FixState) -> MoveVerdict {
    let node = s.rows.node_of(o).0;
    if !repair::movable_node(&s.rows, node) {
        return MoveVerdict::Reject;
    }
    let Some((old, claims)) = s.rows.snapshot(node) else {
        return MoveVerdict::Reject;
    };
    let mut cand = repair::directional_rows(&s.rows, (node, old, later), s.window(node));
    cand.truncate(CORE_ROW_CAP);
    try_move_rows_core(s, (node, old, claims), (&cand, st))
}

// TRLC-LINKS: REQ-TC-918
/// Try placing taken node `o` on each candidate row in `cand`, keeping the first accepted move.
fn try_move_rows_core(
    s: &mut Ims,
    (o, old, claims): Snap,
    (cand, st): (&[i32], &mut FixState),
) -> MoveVerdict {
    if cand.is_empty() {
        return MoveVerdict::Reject;
    }
    s.rows.take(o);
    for &t in cand {
        if st.sat_left == 0 {
            break;
        }
        if !s.rows.put(o, t) || !s.edges_hold() {
            s.rows.take(o);
            continue;
        }
        let v = evaluate_move(s, st);
        if v != MoveVerdict::Reject {
            return v;
        }
        s.rows.take(o);
    }
    s.rows.restore(o, old, claims);
    MoveVerdict::Reject
}

// TRLC-LINKS: REQ-TC-918
/// Slide tightly coupled pairs touching `st.core.units` to break circular-arc wraps when
/// single-op shifts are blocked by tight edges or short bridging arcs.
fn try_pair_shift_core(s: &mut Ims, st: &mut FixState) -> RoundOutcome {
    let pairs = core_pairs(s, &st.report, &st.core.units);
    for pair in pairs {
        if st.sat_left == 0 {
            break;
        }
        let v = try_shift_pair_core(s, pair, st);
        if v != MoveVerdict::Reject {
            return verdict_to_round(v);
        }
    }
    RoundOutcome::Stuck
}

// TRLC-LINKS: REQ-TC-918
/// Build candidate `(op_a, op_b, later)` pair shifts for units in `core_units`.
fn core_pairs(s: &Ims, rep: &EvalReport, core_units: &[usize]) -> Vec<(usize, usize, bool)> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for ui in ranked_core_units(rep, core_units, CORE_UNIT_CAP) {
        repair::collect_unit_pairs(s, &rep.units[ui], (&mut seen, &mut out));
    }
    out.truncate(CORE_UNIT_CAP);
    out
}

// TRLC-LINKS: REQ-TC-918
/// Jointly shift movable pair `(a, b)` by `+-1..=4` cycles to break a core overlap.
fn try_shift_pair_core(
    s: &mut Ims,
    (a, b, later): (usize, usize, bool),
    st: &mut FixState,
) -> MoveVerdict {
    if !repair::both_movable(&s.rows, a, b) {
        return MoveVerdict::Reject;
    }
    let (Some((ta, ca)), Some((tb, cb))) = (s.rows.snapshot(a), s.rows.snapshot(b)) else {
        return MoveVerdict::Reject;
    };
    let deltas: [i32; 4] = if later {
        [1, 2, 3, 4]
    } else {
        [-1, -2, -3, -4]
    };
    s.rows.take(a);
    s.rows.take(b);
    for d in deltas {
        if st.sat_left == 0 {
            break;
        }
        let v = try_place_pair_core(s, ((a, ta + d), (b, tb + d)), st);
        if v != MoveVerdict::Reject {
            return v;
        }
    }
    repair::rollback_snaps(s, vec![(a, ta, ca), (b, tb, cb)]);
    MoveVerdict::Reject
}

// TRLC-LINKS: REQ-TC-918
/// Attempt placing shifted pair `(a -> na, b -> nb)` and evaluating against the UNSAT core.
fn try_place_pair_core(
    s: &mut Ims,
    ((a, na), (b, nb)): ((usize, i32), (usize, i32)),
    st: &mut FixState,
) -> MoveVerdict {
    let in_win = repair::in_static_window(s, a, na) && repair::in_static_window(s, b, nb);
    let ok = in_win && s.rows.put(a, na) && s.rows.put(b, nb);
    if ok && s.edges_hold() {
        let v = evaluate_move(s, st);
        if v != MoveVerdict::Reject {
            return v;
        }
    }
    s.rows.take(a);
    s.rows.take(b);
    MoveVerdict::Reject
}
