// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Index-register-budgeted second loads on `Why::Full` and `Why::Again` under `KSYN_SWING`
//! (REQ-TC-916, REQ-TC-917): cuts over-live loaded values spanning critical register-pressure
//! rows with second loads on free bus slots before falling back to scratch spills, preferring
//! loads whose extra access costs zero extra index registers (already-hot objects, regions
//! already holding an index register, broadcast loads, or PM tables while the conflict cache
//! has room).

use std::collections::BTreeSet;

use super::eval::{self, EvalReport};
use super::orient;
use crate::color::Full;
use crate::desc::{Bus as DBus, Desc, RegionKind, Stmt};
use crate::ims::{Carry, Ims};
use crate::ir::{Kind, Unit};
use crate::laid::{self, Laid};
use crate::mrt::Bus;
use crate::prep::Ctx;
use crate::rows::{Params, Rows};
use crate::spill::Spill;

/// Maximum second loads committed in a single `Params::swing` repair round.
const SWING_AGAIN_BATCH: usize = 2;
/// Residual `file_excess` threshold below which stalled zero-cost reloads escalate to paid cuts.
const SMALL_EXCESS_CAP: usize = 16;

/// Immutable context shared by reload-budgeting queries for one repair round.
struct ReloadCtx<'c, 'a> {
    cx: &'c Ctx<'a>,
    d: &'c Desc,
    laid: Laid,
    dm_hot_tab_objs: usize,
    dm_iregs_used: usize,
    pm_iregs_used: usize,
    tab_free_pm: i32,
}

/// Exact remaining bus-slot slack `(dm, pm, tot)` plus unused conflict-free PM table slots `tab_pm`.
#[derive(Clone, Copy, Debug)]
struct BusSlack {
    dm: i32,
    pm: i32,
    tot: i32,
    tab_pm: i32,
}

impl BusSlack {
    // TRLC-LINKS: REQ-TC-1011
    /// Whether at least one DM or PM bus slot remains within the total slot budget.
    fn any_free(self) -> bool {
        self.tot > 0 && (self.dm > 0 || self.pm > 0)
    }
}

/// Rank of a small-excess spill candidate `(crit_hits, span, life, -val)`.
type SpillKey = (usize, i32, u32, std::cmp::Reverse<usize>);
/// Rank of a spill `direct` split `(crit_hits, span, -direct_len)`.
type DirectKey = (usize, i32, std::cmp::Reverse<usize>);

/// One `Why::Again` candidate `(val, direct_stmts)`.
type AgainEntry = (usize, Vec<usize>);

/// Deduplicating candidate accumulator `(seen_vals, out_cands)`.
type CandAcc<'a> = (&'a mut BTreeSet<usize>, &'a mut Vec<FullCand>);

/// Candidate loaded value ranked for `Why::Full` second-load cutting (`REQ-TC-917`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct FullCand {
    tier: u8,
    dist: i32,
    rev_hits: std::cmp::Reverse<usize>,
    rev_life: std::cmp::Reverse<u32>,
    val: usize,
}

/// Ranked `Why::Again` candidate `(hits, gap, orig_idx, val, direct)`.
type RankedAgain = (usize, i32, usize, usize, Vec<usize>);

/// The values needed again with their readers.
type AgainVals = [(usize, Vec<usize>)];

// TRLC-LINKS: REQ-TC-916, REQ-TC-917, REQ-TC-977, REQ-TC-1010, REQ-TC-1011
/// Select up to [`SWING_AGAIN_BATCH`] second loads for a `Why::Again` miss under `Params::swing`:
/// re-computes each load's split cut to cross critical over-capacity rows (`hot_file_rows`, else
/// `hot_grp_rows`, or `tight_file_rows` when stalled at zero excess) accounting for `load_lat`,
/// prioritizes zero-cost cuts (escalating to paid cuts when `escalate` is set on small residual
/// `file_excess`), and avoids wasting slots on non-cutting reloads on small excess.
pub(crate) fn pick_again_reloads(
    (cx, ii, p): (&Ctx, i32, &Params),
    (d, carry): (&Desc, &Option<Carry>),
    (vals, escalate, batch): (&AgainVals, bool, Option<usize>),
) -> Vec<Spill> {
    let mut slack = compute_bus_slack(cx, d, ii);
    let ims = rebuild_ims((cx, ii, p), carry);
    let rep = ims.as_ref().map(eval::evaluate);
    let rctx = build_reload_ctx((cx, p), (d, ims.as_ref()), slack.tab_pm);
    let limit = batch.unwrap_or_else(|| again_batch_limit(rep.as_ref()));
    let (primary, fallback) =
        again_cut_passes(&rctx, (ims.as_ref(), rep.as_ref()), (vals, escalate));
    let pick = first_owned_batch(&rctx, primary, (limit, &mut slack));
    if !pick.is_empty() {
        return pick;
    }
    let tight = escalated_tight_load(&rctx, (ims.as_ref(), rep.as_ref()), (escalate, &mut slack));
    if !tight.is_empty() {
        return tight;
    }
    first_owned_batch(&rctx, fallback, (limit, &mut slack))
}

// TRLC-LINKS: REQ-TC-916, REQ-TC-917, REQ-TC-977, REQ-TC-1010, REQ-TC-1011
/// The first non-empty batch claimed from the reload passes `groups`, in order (empty if none).
fn first_owned_batch(
    rctx: &ReloadCtx,
    groups: Vec<Vec<AgainEntry>>,
    (limit, slack): (usize, &mut BusSlack),
) -> Vec<Spill> {
    for group in groups {
        let pick = take_owned_batch(rctx, &group, (limit, &mut *slack));
        if !pick.is_empty() {
            return pick;
        }
    }
    Vec::new()
}

// TRLC-LINKS: REQ-TC-916, REQ-TC-917, REQ-TC-977, REQ-TC-1010, REQ-TC-1011
/// When `escalate` is set and a carried schedule was evaluated, cut one tight-row load.
fn escalated_tight_load(
    rctx: &ReloadCtx,
    (ims, rep): (Option<&Ims>, Option<&EvalReport>),
    (escalate, slack): (bool, &mut BusSlack),
) -> Vec<Spill> {
    if !escalate {
        return Vec::new();
    }
    let Some((s, r)) = ims.zip(rep) else {
        return Vec::new();
    };
    pick_tight_row_load(rctx, (s, r), slack)
}

// TRLC-LINKS: REQ-TC-1011
/// Split up to `limit` non-scratch loaded values shared by both MF `Mul` and MF `Alu` ops
/// into separate Mul-side and Alu-side loads within the bus and index-register budgets so
/// `optMF` gains consistent `(Mul, Alu)` pairs without `R=R` copies.
pub(crate) fn pick_times_splits(
    (cx, ii, p): (&Ctx, i32, &Params),
    d: &Desc,
    (limit, zero_only): (usize, bool),
) -> Vec<Spill> {
    let mut slack = compute_bus_slack(cx, d, ii);
    if limit == 0 || !slack.any_free() {
        return Vec::new();
    }
    let rctx = build_reload_ctx((cx, p), (d, None), slack.tab_pm);
    let mut cands = collect_shared_mf_loads(&rctx, p);
    if zero_only {
        cands.retain(|c| !c.0);
    }
    take_times_split_batch(&rctx, &cands, (limit, &mut slack))
}

/// Candidate shared `(Mul, Alu)` loaded value split: `(paid, -min_side, -tot_side, val, direct)`.
type TimesSplitCand = (
    bool,
    std::cmp::Reverse<usize>,
    std::cmp::Reverse<usize>,
    usize,
    Vec<usize>,
);

// TRLC-LINKS: REQ-TC-1011
/// Collect and rank all non-scratch loaded values read by both MF `Mul` and MF `Alu` ops.
fn collect_shared_mf_loads(rctx: &ReloadCtx, p: &Params) -> Vec<TimesSplitCand> {
    let (units, _, apart) = orient::init_tables(rctx.cx, p);
    let mut out = Vec::new();
    for v in 0..rctx.cx.g.prod.len() {
        if apart[units[v]] || load_info(rctx.d, v).is_none() {
            continue;
        }
        if let Some(cand) = score_shared_mf_load(rctx, v) {
            out.push(cand);
        }
    }
    out.sort_by_key(|c| (c.0, c.1, c.2, c.3));
    out
}

// TRLC-LINKS: REQ-TC-1011
/// Score one shared `(Mul, Alu)` loaded value `v` if a valid second load separates all MF Mul
/// readers from all MF Alu readers cleanly within the index-register budget.
fn score_shared_mf_load(rctx: &ReloadCtx, v: usize) -> Option<TimesSplitCand> {
    let (muls, alus, others) = partition_mf_readers(rctx.cx, v);
    if muls.is_empty() || alus.is_empty() {
        return None;
    }
    let is_zero = zero_ireg_cost(rctx, v, rctx.tab_free_pm);
    if !is_zero && !paid_allowed(rctx, v) {
        return None;
    }
    let direct = pick_mf_split_direct(rctx.d, v, (&muls, &alus, &others))?;
    let gain = muls.len().min(alus.len());
    let total = muls.len() + alus.len();
    Some((
        !is_zero,
        std::cmp::Reverse(gain),
        std::cmp::Reverse(total),
        v,
        direct,
    ))
}

// TRLC-LINKS: REQ-TC-1011
/// Partition distinct statement indices reading `v` into `(mf_muls, mf_alus, non_mf_others)`.
fn partition_mf_readers(cx: &Ctx, v: usize) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
    let (mut muls, mut alus, mut others) = (Vec::new(), Vec::new(), Vec::new());
    for &(o, _) in &cx.g.uses[v] {
        if cx.roles[o].is_some() && cx.unit(o) == Unit::Mul {
            muls.push(o);
        } else if cx.roles[o].is_some() && cx.unit(o) == Unit::Alu {
            alus.push(o);
        } else {
            others.push(o);
        }
    }
    for list in [&mut muls, &mut alus, &mut others] {
        list.sort_unstable();
        list.dedup();
    }
    (muls, alus, others)
}

// TRLC-LINKS: REQ-TC-1011
/// Choose `direct` keeping the earlier of `(muls, alus)` (plus `others`) on the first load so
/// the second load cleanly separates every MF Mul reader from every MF Alu reader.
fn pick_mf_split_direct(
    d: &Desc,
    v: usize,
    (muls, alus, others): (&[usize], &[usize], &[usize]),
) -> Option<Vec<usize>> {
    let m_first = muls[0] <= alus[0];
    let order = if m_first {
        [(muls, alus), (alus, muls)]
    } else {
        [(alus, muls), (muls, alus)]
    };
    for (keep, move_side) in order {
        let mut direct = keep.to_vec();
        direct.extend_from_slice(others);
        direct.sort_unstable();
        direct.dedup();
        let sp = make_again(v, direct.clone());
        let ok = crate::reload::moved(d, &sp)
            .is_some_and(|(_, _, moved)| move_side.iter().all(|s| moved.contains(s)));
        if ok {
            return Some(direct);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-1011
/// Claim up to `limit` shared-load splits from `cands`, spending at most one new paid region
/// index register per batch so DM/PM addressing stays feasible.
fn take_times_split_batch(
    rctx: &ReloadCtx,
    cands: &[TimesSplitCand],
    (limit, slack): (usize, &mut BusSlack),
) -> Vec<Spill> {
    let mut pick = Vec::new();
    let mut paid_rg: Option<usize> = None;
    for &(paid, _, _, val, ref direct) in cands {
        if pick.len() >= limit {
            break;
        }
        let Some((obj, _)) = load_info(rctx.d, val) else {
            continue;
        };
        let rg = rctx.d.objs[obj].region;
        if paid && !paid_split_fits(rctx, rg, paid_rg) {
            continue;
        }
        let sp = make_again(val, direct.clone());
        if !take_bus_slot(rctx.d, &sp, slack) {
            continue;
        }
        if paid {
            paid_rg = Some(rg);
        }
        pick.push(sp);
    }
    pick
}

// TRLC-LINKS: REQ-TC-1011
/// Whether a paid split on region `rg` stays within one newly opened hot window for this batch.
fn paid_split_fits(rctx: &ReloadCtx, rg: usize, paid_rg: Option<usize>) -> bool {
    match paid_rg {
        None => true,
        Some(prev) if prev == rg => {
            rctx.d.regions[rg].kind == RegionKind::Record
                && ((rctx.laid.hot[rg] + 2) as i64 * rctx.laid.w <= laid::WINDOW)
        }
        Some(_) => false,
    }
}

// TRLC-LINKS: REQ-TC-1010
/// Critical modulo rows to relieve first (`hot_file_rows` if non-empty, else `hot_grp_rows`;
/// empty at zero excess so `color::why_swing`'s exact UNSAT-core candidate order is preserved).
fn crit_rows_of(rep: &EvalReport) -> BTreeSet<usize> {
    if !rep.hot_file_rows.is_empty() {
        return rep.hot_file_rows.iter().copied().collect();
    }
    rep.hot_grp_rows.iter().map(|&(_, q)| q).collect()
}

// TRLC-LINKS: REQ-TC-977, REQ-TC-1010, REQ-TC-1011
/// Build `(primary, fallback)` ordered reload passes for `Why::Again`: critical-row-cutting
/// splits first (`z_cut` and `p_cut`, flipping `p_cut` ahead of `z_cut` when stalled on small
/// `file_excess`), followed by non-cutting fallbacks only when group excess remains or file
/// excess is large/zero. At zero excess, preserves exact UNSAT-core order on round 1 and
/// targets `rep.tight_file_rows` when stalled on repeated wrap-colouring misses.
fn again_cut_passes(
    rctx: &ReloadCtx,
    (ims, rep): (Option<&Ims>, Option<&EvalReport>),
    (vals, escalate): (&[AgainEntry], bool),
) -> (Vec<Vec<AgainEntry>>, Vec<Vec<AgainEntry>>) {
    let Some((s, rep)) = ims.zip(rep) else {
        return (legacy_again_passes(rctx, vals), Vec::new());
    };
    let crit = crit_rows_of(rep);
    if crit.is_empty() {
        return zero_excess_passes(rctx, (s, rep), (vals, escalate));
    }
    let (z_cut, p_cut, z_rest, p_rest) = split_again_by_crit(rctx, (s, &crit), vals);
    let paid_first = escalate && small_file_excess(rep) && !p_cut.is_empty();
    let primary = if paid_first {
        vec![p_cut, z_cut]
    } else {
        vec![z_cut, p_cut]
    };
    let fallback = if rest_allowed(rep) {
        vec![z_rest, p_rest]
    } else {
        Vec::new()
    };
    (primary, fallback)
}

// TRLC-LINKS: REQ-TC-977, REQ-TC-1010, REQ-TC-1011
/// Whether the residual `file_excess` is small but non-zero (`1..=SMALL_EXCESS_CAP`).
fn small_file_excess(rep: &EvalReport) -> bool {
    rep.file_excess > 0 && rep.file_excess <= SMALL_EXCESS_CAP
}

// TRLC-LINKS: REQ-TC-977, REQ-TC-1010, REQ-TC-1011
/// Whether non-cutting fallbacks may run: group excess remains or file excess is large or zero.
fn rest_allowed(rep: &EvalReport) -> bool {
    rep.file_excess == 0 || rep.grp_excess > 0 || rep.file_excess > SMALL_EXCESS_CAP
}

// TRLC-LINKS: REQ-TC-1011
/// Pass order when `file_excess == 0 && grp_excess == 0`: preserves `color::why_swing`'s exact
/// UNSAT-core zero-cost order on round 1, then targets `rep.tight_file_rows` (`file == file_cap`)
/// to open 1 register of circular-arc headroom when wrap-colouring stalls.
fn zero_excess_passes(
    rctx: &ReloadCtx,
    (s, rep): (&Ims, &EvalReport),
    (vals, escalate): (&[AgainEntry], bool),
) -> (Vec<Vec<AgainEntry>>, Vec<Vec<AgainEntry>>) {
    if !escalate {
        return (legacy_again_passes(rctx, vals), Vec::new());
    }
    let tight: BTreeSet<usize> = rep.tight_file_rows.iter().copied().collect();
    let (z_cut, p_cut, z_rest, p_rest) = split_again_by_crit(rctx, (s, &tight), vals);
    (vec![z_cut, p_cut], vec![p_rest, z_rest])
}

// TRLC-LINKS: REQ-TC-1011
/// When stalled at `(file_excess == 0, grp_excess == 0)` and no `Why::Again` candidate cuts a
/// tight exact-capacity row, scan all loads spanning `rep.tight_file_rows` and cut one (zero-cost
/// first, else paid) to drop peak register pressure by 1 and break circular-arc wrap UNSAT.
fn pick_tight_row_load(
    rctx: &ReloadCtx,
    (s, rep): (&Ims, &EvalReport),
    slack: &mut BusSlack,
) -> Vec<Spill> {
    if rep.file_excess > 0 || rep.grp_excess > 0 || rep.tight_file_rows.is_empty() {
        return Vec::new();
    }
    let mut seen = BTreeSet::new();
    let mut cands = Vec::new();
    collect_row_loads((s, rep), (&rep.tight_file_rows, 0), (&mut seen, &mut cands));
    cands.sort_by_key(|c| (c.tier, c.dist, c.rev_hits, c.rev_life, c.val));
    choose_full_batch((rctx, s, rep), &cands, (1, slack))
}

// TRLC-LINKS: REQ-TC-1010
/// Fallback pass ordering when no carried schedule or critical rows are available.
fn legacy_again_passes(rctx: &ReloadCtx, vals: &[AgainEntry]) -> Vec<Vec<AgainEntry>> {
    let (mut zero, mut paid) = (Vec::new(), Vec::new());
    for entry in vals {
        if zero_ireg_cost(rctx, entry.0, rctx.tab_free_pm) {
            zero.push(entry.clone());
        } else if paid_allowed(rctx, entry.0) {
            paid.push(entry.clone());
        }
    }
    vec![zero, paid]
}

// TRLC-LINKS: REQ-TC-1010
/// Partition `vals` into `(z_cut, p_cut, z_rest, p_rest)` ranked by `(crit_hits, gap)`.
fn split_again_by_crit(
    rctx: &ReloadCtx,
    (s, crit): (&Ims, &BTreeSet<usize>),
    vals: &[AgainEntry],
) -> (
    Vec<AgainEntry>,
    Vec<AgainEntry>,
    Vec<AgainEntry>,
    Vec<AgainEntry>,
) {
    let (mut z_cut, mut p_cut): (Vec<RankedAgain>, Vec<RankedAgain>) = (Vec::new(), Vec::new());
    let (mut z_rest, mut p_rest): (Vec<AgainEntry>, Vec<AgainEntry>) = (Vec::new(), Vec::new());
    for (idx, (val, orig)) in vals.iter().enumerate() {
        let is_zero = zero_ireg_cost(rctx, *val, rctx.tab_free_pm);
        if !is_zero && !paid_allowed(rctx, *val) {
            continue;
        }
        let (cut, rest) = if is_zero {
            (&mut z_cut, &mut z_rest)
        } else {
            (&mut p_cut, &mut p_rest)
        };
        match best_split_scored(s, rctx.d, (*val, crit)) {
            Some((hits, gap, direct)) => cut.push((hits, gap, idx, *val, direct)),
            None => rest.push((*val, orig.clone())),
        }
    }
    (sort_ranked(z_cut), sort_ranked(p_cut), z_rest, p_rest)
}

// TRLC-LINKS: REQ-TC-1010
/// Sort critical-row-cutting candidates by widest freed gap first (then hits, then original index)
/// so multi-read loads cut their largest span before wasting slots on narrow sub-gaps.
fn sort_ranked(mut list: Vec<RankedAgain>) -> Vec<AgainEntry> {
    list.sort_by_key(|&(hits, gap, idx, val, _)| {
        (std::cmp::Reverse(gap), std::cmp::Reverse(hits), idx, val)
    });
    list.into_iter().map(|(_, _, _, v, d)| (v, d)).collect()
}

// TRLC-LINKS: REQ-TC-977, REQ-TC-1010, REQ-TC-1011
/// Whether a paid second load of `val` fits in its bus's index-register or table-absorption budget.
fn paid_allowed(rctx: &ReloadCtx, val: usize) -> bool {
    can_spend_ireg(rctx, val) || table_absorbable(rctx, val)
}

// TRLC-LINKS: REQ-TC-977
/// Whether `val` loads a `main` `Table` object whose region has room to absorb a hot object onto
/// its `main_chain` via free modify registers / immediate steps.
fn table_absorbable(rctx: &ReloadCtx, val: usize) -> bool {
    let Some((obj, _)) = load_info(rctx.d, val) else {
        return false;
    };
    let rg_idx = rctx.d.objs[obj].region;
    let rg = &rctx.d.regions[rg_idx];
    rg.kind == RegionKind::Table && rctx.laid.main[obj] && rctx.laid.hot[rg_idx] < 2
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-971
/// Reload one value at a time once the carried schedule is already near register capacity so
/// `carry-patch` absorbs each reload gently without disrupting the packed placement.
fn again_batch_limit(rep: Option<&EvalReport>) -> usize {
    let near = rep.is_some_and(|r| r.file_excess <= 20);
    if near {
        1
    } else {
        SWING_AGAIN_BATCH
    }
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-919, REQ-TC-1010
/// Cut at most one over-live load spanning `hot_file_rows` before applying `Why::Apart`: uses
/// zero-cost loads spanning `>= 2` hot rows normally, or `>= 1` row (with paid fallback) when
/// stalled on small `file_excess`.
pub(crate) fn pick_hot_reloads(
    (cx, ii, p): (&Ctx, i32, &Params),
    (d, carry): (&Desc, &Option<Carry>),
    escalate: bool,
) -> Vec<Spill> {
    let mut slack = compute_bus_slack(cx, d, ii);
    if !slack.any_free() {
        return Vec::new();
    }
    let Some(ims) = rebuild_ims((cx, ii, p), carry) else {
        return Vec::new();
    };
    let rep = eval::evaluate(&ims);
    if rep.hot_file_rows.is_empty() {
        return Vec::new();
    }
    let rctx = build_reload_ctx((cx, p), (d, Some(&ims)), slack.tab_pm);
    let small_esc = escalate && rep.file_excess <= SMALL_EXCESS_CAP;
    let best = collect_hot_cands(&ims, &rep, if small_esc { 1 } else { 2 });
    let crit: BTreeSet<usize> = rep.hot_file_rows.iter().copied().collect();
    let pick = choose_full_pass((&rctx, &ims, &crit), (&best, true), (1, &mut slack));
    if !pick.is_empty() || !small_esc {
        return pick;
    }
    choose_full_pass((&rctx, &ims, &crit), (&best, false), (1, &mut slack))
}

// TRLC-LINKS: REQ-TC-1010
/// Collect loaded candidates spanning at least `min_hits` rows of `rep.hot_file_rows`.
fn collect_hot_cands(ims: &Ims, rep: &EvalReport, min_hits: usize) -> Vec<FullCand> {
    let mut best = Vec::new();
    let mut seen = BTreeSet::new();
    collect_row_loads((ims, rep), (&rep.hot_file_rows, 1), (&mut seen, &mut best));
    best.retain(|c| c.rev_hits.0 >= min_hits);
    best.sort_by_key(|c| (c.tier, c.dist, c.rev_hits, c.rev_life, c.val));
    best
}

// TRLC-LINKS: REQ-TC-1010, REQ-TC-1012
/// Select one scratch spill of a computed value spanning `hot_file_rows` (or `tight_file_rows`
/// when stalled on zero-excess wrap-colouring) to close a small residual `file_excess <= max_excess`
/// when no critical-row-cutting second load closes it and bus/index-register budgets allow.
pub(crate) fn pick_small_excess_spill(
    (cx, ii, p): (&Ctx, i32, &Params),
    (d, carry): (&Desc, &Option<Carry>),
    (already_spilled, max_excess): (&BTreeSet<usize>, usize),
) -> Vec<Spill> {
    let slack = compute_bus_slack(cx, d, ii);
    let Some(ims) = rebuild_ims((cx, ii, p), carry) else {
        return Vec::new();
    };
    let rep = eval::evaluate(&ims);
    if rep.file_excess > max_excess {
        return Vec::new();
    }
    let crit_rows = if rep.hot_file_rows.is_empty() {
        &rep.tight_file_rows
    } else {
        &rep.hot_file_rows
    };
    if crit_rows.is_empty() {
        return Vec::new();
    }
    let rctx = build_reload_ctx((cx, p), (d, Some(&ims)), slack.tab_pm);
    if !can_spill_scratch(&rctx, slack) {
        return Vec::new();
    }
    let crit: BTreeSet<usize> = crit_rows.iter().copied().collect();
    best_small_spill_cand((&ims, &rep, d), (&crit, already_spilled))
        .into_iter()
        .collect()
}

// TRLC-LINKS: REQ-TC-1010, REQ-TC-1011, REQ-TC-1012
/// Whether bus and index-register budgets allow adding one scratch spill (1 store + 1 reload).
fn can_spill_scratch(rctx: &ReloadCtx, slack: BusSlack) -> bool {
    if slack.tot < 2 || (slack.dm < 2 && slack.pm < 2) {
        return false;
    }
    if scratch_window_has_room(rctx) {
        return true;
    }
    slack.tab_pm >= 2 || can_spend_dm_ireg(rctx) || can_spend_pm_ireg(rctx)
}

// TRLC-LINKS: REQ-TC-1010, REQ-TC-1011, REQ-TC-1012
/// Whether the first `Scratch` region exists and its window fits one more hot object.
fn scratch_window_has_room(rctx: &ReloadCtx) -> bool {
    let existing = rctx
        .d
        .regions
        .iter()
        .enumerate()
        .find(|(_, rg)| rg.kind == RegionKind::Scratch);
    existing
        .is_some_and(|(rg_idx, _)| (rctx.laid.hot[rg_idx] + 1) as i64 * rctx.laid.w <= laid::WINDOW)
}

// TRLC-LINKS: REQ-TC-1010
/// Pick the single highest-impact computed value spanning `crit` to scratch-spill.
fn best_small_spill_cand(
    (s, rep, d): (&Ims, &EvalReport, &Desc),
    (crit, already_spilled): (&BTreeSet<usize>, &BTreeSet<usize>),
) -> Option<Spill> {
    let mut best: Option<(SpillKey, Spill)> = None;
    for u in &rep.units {
        if already_spilled.contains(&u.val) || d.is_pinned(u.val) || load_info(d, u.val).is_some() {
            continue;
        }
        let Some((hits, span, direct)) = best_spill_direct(s, d, (u.val, u.w, crit)) else {
            continue;
        };
        let key = (hits, span, u.life, std::cmp::Reverse(u.val));
        if best.as_ref().is_none_or(|b| key > b.0) {
            best = Some((key, make_spill(u.val, direct)));
        }
    }
    best.map(|(_, sp)| sp)
}

// TRLC-LINKS: REQ-TC-1010, REQ-TC-1012
/// Choose the `direct` statement set for scratch-spilling computed value `val` (written at `w`)
/// that frees the most rows in `crit` (and longest span). For values crossing an exit guard,
/// preserves the pre-guard direct split so the store precedes `guard exit` and the reload follows
/// it; non-crossing pre-guard or post-guard values use standard read-gap splits.
fn best_spill_direct(
    s: &Ims,
    d: &Desc,
    (val, w, crit): (usize, i32, &BTreeSet<usize>),
) -> Option<(usize, i32, Vec<usize>)> {
    let def = crate::spill::def_stmt(d, val)?;
    if let Some(g) = super::exit_fix::exit_guard_index(d) {
        if def < g && (g + 1..d.stmts.len()).any(|j| crate::spill::reads(&d.stmts[j], val)) {
            return exit_spill_direct(s, d, (val, w, g, crit));
        }
    }
    non_exit_spill_direct(s, d, (val, w, def, crit))
}

// TRLC-LINKS: REQ-TC-1010
/// Pre-guard `direct` split for an exit-guard crossing value `val`.
fn exit_spill_direct(
    s: &Ims,
    d: &Desc,
    (val, w, g, crit): (usize, i32, usize, &BTreeSet<usize>),
) -> Option<(usize, i32, Vec<usize>)> {
    let has_post = (g + 1..d.stmts.len()).any(|j| crate::spill::renamable(d, &d.stmts[j], val));
    if !has_post {
        return None;
    }
    let pre: Vec<usize> = (0..=g)
        .filter(|&j| crate::spill::reads(&d.stmts[j], val))
        .collect();
    eval_spill_direct(s, d, (val, w, &pre, crit)).map(|(h, sp)| (h, sp, pre))
}

// TRLC-LINKS: REQ-TC-1010
/// Evaluate `must_direct` and read-gap `direct` splits for a non-exit scratch spill of `val`.
fn non_exit_spill_direct(
    s: &Ims,
    d: &Desc,
    (val, w, def, crit): (usize, i32, usize, &BTreeSet<usize>),
) -> Option<(usize, i32, Vec<usize>)> {
    let must: Vec<usize> = (def + 1..d.stmts.len())
        .filter(|&j| {
            crate::spill::reads(&d.stmts[j], val) && !crate::spill::renamable(d, &d.stmts[j], val)
        })
        .collect();
    let mut cands: Vec<Vec<usize>> = vec![must.clone()];
    for cut in sorted_read_times(s, val) {
        let mut dir = direct_stmts_up_to(s, val, cut);
        dir.extend(must.iter().copied());
        dir.sort_unstable();
        dir.dedup();
        cands.push(dir);
    }
    let mut best: Option<(DirectKey, Vec<usize>)> = None;
    for dir in cands {
        let Some((hits, span)) = eval_spill_direct(s, d, (val, w, &dir, crit)) else {
            continue;
        };
        let key = (hits, span, std::cmp::Reverse(dir.len()));
        if best.as_ref().is_none_or(|b| key > b.0) {
            best = Some((key, dir));
        }
    }
    best.map(|((h, sp, _), d)| (h, sp, d))
}

// TRLC-LINKS: REQ-TC-1010
/// Compute `(crit_hits, freed_span)` for spilling `val` (defined at `w`) with direct readers `dir`.
fn eval_spill_direct(
    s: &Ims,
    d: &Desc,
    (val, w, dir, crit): (usize, i32, &[usize], &BTreeSet<usize>),
) -> Option<(usize, i32)> {
    let def = crate::spill::def_stmt(d, val)?;
    let moved_stmts: BTreeSet<usize> = (def + 1..d.stmts.len())
        .filter(|j| !dir.contains(j) && crate::spill::renamable(d, &d.stmts[*j], val))
        .collect();
    if moved_stmts.is_empty() {
        return None;
    }
    let res_lat = s.rows.cx.m.result_lat().max(1);
    let load_lat = s.rows.cx.m.load_lat().max(1);
    let mut t0 = w + res_lat;
    let mut t1 = i32::MAX;
    for &(o, pos) in &s.rows.cx.g.uses[val] {
        let rt = s.read_time((o, pos));
        if moved_stmts.contains(&o) {
            t1 = t1.min(rt);
        } else {
            t0 = t0.max(rt);
        }
    }
    let span = t1.saturating_sub(load_lat) - t0;
    if t1 == i32::MAX || span <= 0 {
        return None;
    }
    let hits = gap_crit_hits((t0, t1), (load_lat, s.rows.ii), crit);
    (hits > 0).then_some((hits, span))
}

// TRLC-LINKS: REQ-TC-1010
/// Construct a scratch-spill [`Spill`] entry for `val` keeping `direct` on the original value.
fn make_spill(val: usize, direct: Vec<usize>) -> Spill {
    Spill {
        val,
        direct,
        remat: false,
        again: false,
        skip: false,
    }
}

// TRLC-LINKS: REQ-TC-917
/// Select zero-index-register second loads for a `Why::Full` miss under `Params::swing`,
/// inspecting `full.loads`, over-full rows, and tight exact-capacity rows before any scratch
/// spill is allowed. Returns empty when no zero-index-register cuttable load exists.
pub(crate) fn pick_full_reloads(
    (cx, ii, p): (&Ctx, i32, &Params),
    (d, carry): (&Desc, &Option<Carry>),
    full: &Full,
) -> Vec<Spill> {
    let mut slack = compute_bus_slack(cx, d, ii);
    if !slack.any_free() {
        return Vec::new();
    }
    let Some(ims) = rebuild_ims((cx, ii, p), carry) else {
        return Vec::new();
    };
    let rctx = build_reload_ctx((cx, p), (d, Some(&ims)), slack.tab_pm);
    let rep = eval::evaluate(&ims);
    let cands = rank_full_candidates(&ims, &rep, full);
    let limit = full.over.clamp(1, SWING_AGAIN_BATCH);
    choose_full_batch((&rctx, &ims, &rep), &cands, (limit, &mut slack))
}

// TRLC-LINKS: REQ-TC-917
/// Reconstruct the placed `Ims` from `carry` (with refreshed orientation hints) for exact
/// liveness and addressing-cost queries.
fn rebuild_ims<'c, 'a>(
    (cx, ii, p): (&'c Ctx<'a>, i32, &'c Params),
    carry: &Option<Carry>,
) -> Option<Ims<'c, 'a>> {
    let c = carry.as_ref()?;
    let times = c.times();
    if times.len() != cx.g.ops.len() {
        return None;
    }
    let mut s = Ims::new(Rows::new(cx, p, ii), None)?;
    if !s.place(&times) {
        return None;
    }
    orient::refresh_hints(&mut s);
    Some(s)
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-1011
/// Build [`ReloadCtx`] summarizing laid-out object state and static DM/PM index-register demand.
fn build_reload_ctx<'c, 'a>(
    (cx, p): (&'c Ctx<'a>, &Params),
    (d, ims): (&'c Desc, Option<&Ims<'c, 'a>>),
    tab_free_pm: i32,
) -> ReloadCtx<'c, 'a> {
    let hot: Vec<usize> = p.hot.iter().copied().collect();
    let laid = Laid::with_levels(cx, (&hot, p.levels));
    let dm_hot_tab_objs = ims.map_or(0, |s| count_dm_hot_tab_objs(&s.rows, &laid));
    let dm_iregs_used = static_dm_iregs((cx, d, &laid), (ims, dm_hot_tab_objs, tab_free_pm));
    let pm_iregs_used = static_pm_iregs((cx, d, &laid), ims);
    ReloadCtx {
        cx,
        d,
        laid,
        dm_hot_tab_objs,
        dm_iregs_used,
        pm_iregs_used,
        tab_free_pm,
    }
}

// TRLC-LINKS: REQ-TC-1011
/// Minimum non-broadcast general PM index registers required by `d`'s base layout.
fn static_pm_iregs((cx, d, laid): (&Ctx, &Desc, &Laid), ims: Option<&Ims>) -> usize {
    let mut regs = 0usize;
    for rg_idx in 0..d.regions.len() {
        regs += region_pm_iregs((cx, d, laid), rg_idx, ims);
    }
    regs
}

// TRLC-LINKS: REQ-TC-1011
/// Base PM general index registers required by region `rg_idx`.
fn region_pm_iregs((cx, d, laid): (&Ctx, &Desc, &Laid), rg_idx: usize, ims: Option<&Ims>) -> usize {
    let rg = &d.regions[rg_idx];
    if rg.bus == DBus::Dm || !region_has_non_bcast_access(d, rg_idx) {
        return 0;
    }
    if rg.bus == DBus::Any {
        let on_pm = ims.is_none_or(|s| region_used_on_bus(&s.rows, rg_idx, Bus::Pm));
        return usize::from(on_pm);
    }
    if !laid::laid(cx, rg_idx) {
        return 1;
    }
    let has_main = d
        .objs
        .iter()
        .enumerate()
        .any(|(o, ob)| ob.region == rg_idx && laid.main[o]);
    let runs = laid.runs.iter().filter(|r| r.region == rg_idx).count();
    usize::from(has_main) + laid.windows(rg_idx) + runs
}

// TRLC-LINKS: REQ-TC-917
/// Count distinct hot flexible `Table` objects currently accessed on DM in `r`.
fn count_dm_hot_tab_objs(r: &Rows, laid: &Laid) -> usize {
    let mut objs = BTreeSet::new();
    for o in 0..r.cx.g.ops.len() {
        let Some(t) = r.t[o] else {
            continue;
        };
        let Some(obj) = laid::obj_of(r.cx, o) else {
            continue;
        };
        if r.bus_at(o, t) == Some(Bus::Dm) && is_hot_table_obj(r.cx.d, laid, obj) {
            objs.insert(obj);
        }
    }
    objs.len()
}

// TRLC-LINKS: REQ-TC-917
/// Whether `obj` belongs to a `Table` region and is currently classified as hot.
fn is_hot_table_obj(d: &Desc, laid: &Laid, obj: usize) -> bool {
    let rg = &d.regions[d.objs[obj].region];
    rg.kind == RegionKind::Table && !laid.main[obj] && !laid.level[obj]
}

// TRLC-LINKS: REQ-TC-917
/// Minimum non-broadcast general DM index registers required by `d`'s base layout (excluding
/// temporary `exact_chains` from un-repaired shared rows).
fn static_dm_iregs(
    (cx, d, laid): (&Ctx, &Desc, &Laid),
    (ims, dm_hot_tabs, free_pm): (Option<&Ims>, usize, i32),
) -> usize {
    let mut regs = 0usize;
    for rg_idx in 0..d.regions.len() {
        regs += region_dm_iregs((cx, d, laid), rg_idx, (ims, dm_hot_tabs, free_pm));
    }
    regs
}

// TRLC-LINKS: REQ-TC-917
/// Base DM general index registers required by region `rg_idx`.
fn region_dm_iregs(
    (cx, d, laid): (&Ctx, &Desc, &Laid),
    rg_idx: usize,
    (ims, dm_hot_tabs, free_pm): (Option<&Ims>, usize, i32),
) -> usize {
    let rg = &d.regions[rg_idx];
    if rg.bus == DBus::Pm || !region_has_non_bcast_access(d, rg_idx) {
        return 0;
    }
    if rg.bus == DBus::Any {
        return flex_region_dm_iregs((d, laid), rg_idx, (ims, dm_hot_tabs, free_pm));
    }
    if !laid::laid(cx, rg_idx) {
        return 1;
    }
    let has_main = d
        .objs
        .iter()
        .enumerate()
        .any(|(o, ob)| ob.region == rg_idx && laid.main[o]);
    let runs = laid.runs.iter().filter(|r| r.region == rg_idx).count();
    usize::from(has_main) + laid.windows(rg_idx) + runs
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-1012
/// Base DM index registers needed by a `bus=any` region (`Table` or `Scratch`).
fn flex_region_dm_iregs(
    (d, laid): (&Desc, &Laid),
    rg_idx: usize,
    (ims, dm_hot_tabs, free_pm): (Option<&Ims>, usize, i32),
) -> usize {
    let rg = &d.regions[rg_idx];
    let has_dm = ims.is_some_and(|s| region_used_on_dm(&s.rows, rg_idx));
    if rg.kind == RegionKind::Table {
        let hot_w = (dm_hot_tabs as i64 * laid.w + laid::WINDOW - 1) / laid::WINDOW;
        let main_r = usize::from(free_pm == 0 || has_dm);
        return main_r + (hot_w.max(0) as usize);
    }
    usize::from(ims.map_or(free_pm == 0, |s| region_used_on_dm(&s.rows, rg_idx)))
}

// TRLC-LINKS: REQ-TC-917
/// Whether any statement in `d` performs a non-broadcast memory access on region `rg_idx`.
fn region_has_non_bcast_access(d: &Desc, rg_idx: usize) -> bool {
    d.stmts.iter().any(|st| match *st {
        Stmt::Load { obj, bcast, .. } => !bcast && d.objs[obj].region == rg_idx,
        Stmt::Store { obj, .. } | Stmt::Gather { obj, .. } | Stmt::Scatter { obj, .. } => {
            d.objs[obj].region == rg_idx
        }
        _ => false,
    })
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-1011
/// Whether any placed op of region `rg_idx` currently uses `bus` in `r`.
fn region_used_on_bus(r: &Rows, rg_idx: usize, bus: Bus) -> bool {
    (0..r.cx.g.ops.len()).any(|o| {
        let hit = r.t[o].is_some_and(|t| r.bus_at(o, t) == Some(bus));
        hit && crate::rows::region_of(r.cx, o) == Some(rg_idx)
    })
}

// TRLC-LINKS: REQ-TC-917
/// Whether any placed op of region `rg_idx` currently uses `Bus::Dm` in `r`.
fn region_used_on_dm(r: &Rows, rg_idx: usize) -> bool {
    region_used_on_bus(r, rg_idx, Bus::Dm)
}

// TRLC-LINKS: REQ-TC-916, REQ-TC-917, REQ-TC-977, REQ-TC-1011
/// Remaining `(dm, pm, tot)` bus-slot slack and unused PM table cache slots `tab_pm` at `ii`,
/// accounting for flexible `Table` accesses shifting between PM and DM so PM-only regions (`bus=pm`)
/// are not starved whenever `dm + pm + tab < avail + pm_cap`.
fn compute_bus_slack(cx: &Ctx, d: &Desc, ii: i32) -> BusSlack {
    let (dm, pm, tab, whole, alone) = count_bus_demand(cx, d);
    let avail = (ii - alone).max(0);
    let has_pm = d.regions.iter().any(|r| r.bus != DBus::Dm);
    let pm_cap = if has_pm {
        ((cx.m.pm().sets * cx.m.pm().ways) as i32).min(avail)
    } else {
        0
    };
    let (whole_dm, whole_pm) = split_whole_regions(&whole, (pm_cap - pm).max(0));
    let tot = (avail + pm_cap - dm - pm - whole_dm - whole_pm - tab).max(0);
    let dm_free = (avail - dm - whole_dm).max(0).min(tot);
    let pm_free = (pm_cap - pm - whole_pm).max(0).min(tot);
    let tab_pm = (pm_cap - pm - whole_pm - tab).max(0);
    BusSlack {
        dm: dm_free,
        pm: pm_free,
        tot,
        tab_pm,
    }
}

// TRLC-LINKS: REQ-TC-977
/// Count `(dm, pm, flex_tab, flex_whole_per_region, alone)` accesses matching `bound::accesses`.
fn count_bus_demand(cx: &Ctx, d: &Desc) -> (i32, i32, i32, Vec<i32>, i32) {
    let mut per_rg = vec![0i32; d.regions.len()];
    let mut alone = 0i32;
    for o in 0..cx.g.ops.len() {
        tally_op_access(cx, d, (o, &mut per_rg, &mut alone));
    }
    let (dm, pm, tab, whole) = classify_region_demand(d, &per_rg);
    (dm, pm, tab, whole, alone)
}

// TRLC-LINKS: REQ-TC-977
/// Tally one op `o`'s region access or whole-instruction (`alone`) slot demand.
fn tally_op_access(cx: &Ctx, d: &Desc, (o, per_rg, alone): (usize, &mut [i32], &mut i32)) {
    match cx.g.ops[o].kind {
        Kind::Store { lane: Some(_), .. } if cx.tf_lane(o) => *alone += 1,
        Kind::Store { lane: Some(_), .. } | Kind::Load { via: true, .. } => *alone += 2,
        Kind::Load { obj, .. } | Kind::Store { obj, .. } => per_rg[d.objs[obj].region] += 1,
        _ => {
            let solo = matches!(
                cx.unit(o),
                Unit::Gather | Unit::Call | Unit::Sel | Unit::Move
            );
            *alone += i32::from(solo);
        }
    }
}

// TRLC-LINKS: REQ-TC-977
/// Group non-empty region counts into `(dm, pm, flex_tab, flex_whole_per_region)`.
fn classify_region_demand(d: &Desc, per_rg: &[i32]) -> (i32, i32, i32, Vec<i32>) {
    let (mut dm, mut pm, mut tab, mut whole) = (0, 0, 0, Vec::new());
    for (r, rg) in d.regions.iter().enumerate() {
        if per_rg[r] == 0 {
            continue;
        }
        match (rg.bus, rg.kind) {
            (DBus::Dm, _) => dm += per_rg[r],
            (DBus::Pm, _) => pm += per_rg[r],
            (DBus::Any, RegionKind::Table) => tab += per_rg[r],
            (DBus::Any, _) => whole.push(per_rg[r]),
        }
    }
    (dm, pm, tab, whole)
}

// TRLC-LINKS: REQ-TC-977
/// Place `bus=any` non-table regions (`whole`, e.g. `Scratch`) on PM while `pm_room` allows.
fn split_whole_regions(whole: &[i32], mut pm_room: i32) -> (i32, i32) {
    let (mut w_dm, mut w_pm) = (0, 0);
    for &n in whole {
        if n <= pm_room {
            w_pm += n;
            pm_room -= n;
        } else {
            w_dm += n;
        }
    }
    (w_dm, w_pm)
}

// TRLC-LINKS: REQ-TC-917
/// Find `(obj, bcast)` for loaded value `v` in `d` (`None` if `v` is not a non-scratch load).
fn load_info(d: &Desc, v: usize) -> Option<(usize, bool)> {
    d.stmts.iter().find_map(|s| match *s {
        Stmt::Load { dst, obj, bcast } if dst == v && !d.scratch(obj) => Some((obj, bcast)),
        _ => None,
    })
}

// TRLC-LINKS: REQ-TC-917
/// Whether adding a second load of loaded value `val` costs zero extra general index registers:
/// broadcast loads, non-laid streams/fixed places, already-hot objects on a held window, or
/// PM-placed tables while the PM conflict cache has room.
fn zero_ireg_cost(rctx: &ReloadCtx, val: usize, free_pm: i32) -> bool {
    let Some((obj, bcast)) = load_info(rctx.d, val) else {
        return false;
    };
    if bcast {
        return true;
    }
    let rg_idx = rctx.d.objs[obj].region;
    if !laid::laid(rctx.cx, rg_idx) {
        return true;
    }
    laid_zero_ireg_cost(rctx, (obj, rg_idx), free_pm)
}

// TRLC-LINKS: REQ-TC-917
/// Zero-index-register test for a non-broadcast load of laid-out object `obj` in region `rg_idx`.
fn laid_zero_ireg_cost(rctx: &ReloadCtx, (obj, rg_idx): (usize, usize), free_pm: i32) -> bool {
    let rg = &rctx.d.regions[rg_idx];
    let laid = &rctx.laid;
    if rg.kind == RegionKind::Table && rg.bus == DBus::Any {
        return flex_table_zero_cost(rctx, obj, free_pm);
    }
    if laid.level[obj] {
        return false;
    }
    if !laid.main[obj] {
        return true;
    }
    let next_words = (laid.hot[rg_idx] + 1) as i64 * laid.w;
    laid.hot[rg_idx] > 0 && next_words <= laid::WINDOW
}

// TRLC-LINKS: REQ-TC-917
/// Zero-index-register test for a flexible-bus `Table` object: free when PM cache still has room,
/// or when `TAB_dm` already holds a hot window with room for `obj`.
fn flex_table_zero_cost(rctx: &ReloadCtx, obj: usize, free_pm: i32) -> bool {
    if free_pm > 0 {
        return true;
    }
    let add = usize::from(rctx.laid.main[obj]);
    let next_words = (rctx.dm_hot_tab_objs + add) as i64 * rctx.laid.w;
    rctx.dm_hot_tab_objs > 0 && next_words <= laid::WINDOW
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-977
/// Whether the DM general index-register pool still has a spare register for a paid reload.
fn can_spend_dm_ireg(rctx: &ReloadCtx) -> bool {
    rctx.dm_iregs_used < crate::addr::chain_pool(Bus::Dm)
}

// TRLC-LINKS: REQ-TC-1011
/// Whether the PM general index-register pool still has a spare register for a paid reload.
fn can_spend_pm_ireg(rctx: &ReloadCtx) -> bool {
    rctx.pm_iregs_used < crate::addr::chain_pool(Bus::Pm)
}

// TRLC-LINKS: REQ-TC-1011
/// Whether the index-register pool for `val`'s region bus still has a spare register.
fn can_spend_ireg(rctx: &ReloadCtx, val: usize) -> bool {
    let Some((obj, _)) = load_info(rctx.d, val) else {
        return false;
    };
    match rctx.d.regions[rctx.d.objs[obj].region].bus {
        DBus::Pm => can_spend_pm_ireg(rctx),
        _ => can_spend_dm_ireg(rctx),
    }
}

// TRLC-LINKS: REQ-TC-916, REQ-TC-917, REQ-TC-1010, REQ-TC-1011
/// Take up to `limit` valid budgeted reloads from owned `entries`, deducting from `slack`.
fn take_owned_batch(
    rctx: &ReloadCtx,
    entries: &[AgainEntry],
    (limit, slack): (usize, &mut BusSlack),
) -> Vec<Spill> {
    let mut pick = Vec::new();
    for entry in entries {
        if pick.len() >= limit {
            break;
        }
        let sp = make_again(entry.0, entry.1.clone());
        if take_bus_slot(rctx.d, &sp, slack) {
            pick.push(sp);
        }
    }
    pick
}

// TRLC-LINKS: REQ-TC-917
/// Collect and rank all loaded values spanning critical rows for `Why::Full`:
/// tier 0 = `full.loads`, tier 1 = over-full rows (`hot_file_rows`), or exact-cap rows
/// (`tight_file_rows`) only when no row exceeds capacity (e.g. a circular-arc wrap at `16/16`).
fn rank_full_candidates(s: &Ims, rep: &EvalReport, full: &Full) -> Vec<FullCand> {
    let mut best: Vec<FullCand> = Vec::new();
    let mut seen = BTreeSet::new();
    for &val in &full.loads {
        push_cand_for_val(rep, (val, 0, 0, 1), (&mut seen, &mut best));
    }
    if rep.hot_file_rows.is_empty() {
        collect_row_loads((s, rep), (&rep.tight_file_rows, 1), (&mut seen, &mut best));
    } else {
        collect_row_loads((s, rep), (&rep.hot_file_rows, 1), (&mut seen, &mut best));
    }
    best.sort_by_key(|c| (c.tier, c.dist, c.rev_hits, c.rev_life, c.val));
    best
}

// TRLC-LINKS: REQ-TC-917
/// Record a candidate entry for loaded value `val` if unseen.
fn push_cand_for_val(
    rep: &EvalReport,
    (val, tier, dist, hits): (usize, u8, i32, usize),
    (seen, out): CandAcc<'_>,
) {
    if !seen.insert(val) {
        return;
    }
    let life = rep
        .units
        .iter()
        .filter(|u| u.val == val)
        .map(|u| u.life)
        .max()
        .unwrap_or(0);
    out.push(FullCand {
        tier,
        dist,
        rev_hits: std::cmp::Reverse(hits),
        rev_life: std::cmp::Reverse(life),
        val,
    });
}

// TRLC-LINKS: REQ-TC-917
/// Append unseen loaded values spanning any row in `rows` with distance to `rep.hot_file_rows`.
fn collect_row_loads(
    (s, rep): (&Ims, &EvalReport),
    (rows, tier): (&[usize], u8),
    (seen, out): CandAcc<'_>,
) {
    if rows.is_empty() {
        return;
    }
    for u in &rep.units {
        if load_info(s.rows.cx.d, u.val).is_none() {
            continue;
        }
        let hits: Vec<usize> = rows
            .iter()
            .copied()
            .filter(|&q| eval::has_row(&u.cells, q))
            .collect();
        if hits.is_empty() {
            continue;
        }
        let dist = min_row_dist(&hits, &rep.hot_file_rows, rep.ii);
        push_cand_for_val(rep, (u.val, tier, dist, hits.len()), (seen, out));
    }
}

// TRLC-LINKS: REQ-TC-917
/// Minimum circular distance modulo `ii` between any row in `hits` and any row in `targets`.
fn min_row_dist(hits: &[usize], targets: &[usize], ii: i32) -> i32 {
    if targets.is_empty() {
        return 0;
    }
    hits.iter()
        .flat_map(|&a| {
            targets
                .iter()
                .map(move |&b| circ_dist(a as i32, b as i32, ii))
        })
        .min()
        .unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-917
/// Circular distance between modulo rows `a` and `b` on ring `0..ii`.
fn circ_dist(a: i32, b: i32, ii: i32) -> i32 {
    let d = (a - b).abs();
    d.min(ii - d)
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-977
/// Pick up to `limit` second loads from ranked `cands` for `Why::Full`: tries zero-index-register
/// reloads first, falling back to paid reloads only when no zero-cost load exists and a spare DM
/// index register (or absorbable `Table` `main_chain`) is available.
fn choose_full_batch(
    (rctx, s, rep): (&ReloadCtx, &Ims, &EvalReport),
    cands: &[FullCand],
    (limit, slack): (usize, &mut BusSlack),
) -> Vec<Spill> {
    let crit_rows = if rep.hot_file_rows.is_empty() {
        &rep.tight_file_rows
    } else {
        &rep.hot_file_rows
    };
    let crit: BTreeSet<usize> = crit_rows.iter().copied().collect();
    let pick = choose_full_pass((rctx, s, &crit), (cands, true), (limit, slack));
    if !pick.is_empty() {
        return pick;
    }
    choose_full_pass((rctx, s, &crit), (cands, false), (limit.min(1), slack))
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-977, REQ-TC-1011
/// Single pass selecting `zero_only` or paid second loads from `cands` for `Why::Full`.
fn choose_full_pass(
    (rctx, s, crit): (&ReloadCtx, &Ims, &BTreeSet<usize>),
    (cands, zero_only): (&[FullCand], bool),
    (limit, slack): (usize, &mut BusSlack),
) -> Vec<Spill> {
    let mut pick = Vec::new();
    for c in cands {
        if pick.len() >= limit {
            break;
        }
        if !full_cand_allowed(rctx, (c.val, slack.tab_pm, zero_only)) {
            continue;
        }
        let Some(direct) = best_split_direct(s, rctx.d, (c.val, crit)) else {
            continue;
        };
        let sp = make_again(c.val, direct);
        if take_bus_slot(rctx.d, &sp, slack) {
            pick.push(sp);
        }
    }
    pick
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-977, REQ-TC-1011
/// Whether candidate loaded value `val` is eligible in a `zero_only` or paid `Why::Full` pass.
fn full_cand_allowed(rctx: &ReloadCtx, (val, tab_free_pm, zero_only): (usize, i32, bool)) -> bool {
    let is_zero = zero_ireg_cost(rctx, val, tab_free_pm);
    if zero_only {
        return is_zero;
    }
    !is_zero && paid_allowed(rctx, val)
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-1010
/// Choose the `direct` statement set that cuts loaded value `val` across a critical row (or
/// its widest read gap `> load_lat` when `crit` is empty) such that `reload::moved` succeeds.
fn best_split_direct(
    s: &Ims,
    d: &Desc,
    (val, crit): (usize, &BTreeSet<usize>),
) -> Option<Vec<usize>> {
    best_split_scored(s, d, (val, crit)).map(|(_, _, direct)| direct)
}

// TRLC-LINKS: REQ-TC-1010
/// Return `(crit_hits, gap, direct)` for the highest-impact valid reload split of `val`.
fn best_split_scored(
    s: &Ims,
    d: &Desc,
    (val, crit): (usize, &BTreeSet<usize>),
) -> Option<(usize, i32, Vec<usize>)> {
    for (hits, gap, cut) in ranked_split_cuts(s, val, crit) {
        let direct = direct_stmts_up_to(s, val, cut);
        let sp = make_again(val, direct.clone());
        if crate::reload::moved(d, &sp).is_some() {
            return Some((hits, gap, direct));
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-1010
/// Candidate `(crit_hits, gap, cut)` tuples between consecutive reads of `val` (`gap > load_lat`):
/// when `crit` is non-empty, requires at least one critical row in `(t0 + 1)..=(t1 - load_lat)`
/// so every emitted second load can strictly relieve pressure on a critical row.
fn ranked_split_cuts(s: &Ims, val: usize, crit: &BTreeSet<usize>) -> Vec<(usize, i32, i32)> {
    let lat = s.rows.cx.m.load_lat().max(1);
    let reads = sorted_read_times(s, val);
    let mut cuts: Vec<(usize, i32, i32)> = reads
        .windows(2)
        .filter(|w| w[1] - w[0] > lat)
        .filter_map(|w| {
            let hits = if crit.is_empty() {
                (w[1] - lat - w[0]) as usize
            } else {
                gap_crit_hits((w[0], w[1]), (lat, s.rows.ii), crit)
            };
            (hits > 0).then_some((hits, w[1] - w[0], w[0]))
        })
        .collect();
    cuts.sort_by_key(|&(hits, gap, cut)| {
        (
            std::cmp::Reverse(gap),
            std::cmp::Reverse(hits),
            std::cmp::Reverse(cut),
        )
    });
    cuts
}

// TRLC-LINKS: REQ-TC-917
/// Sorted read times of every use of value `val` in placed schedule `s`.
fn sorted_read_times(s: &Ims, val: usize) -> Vec<i32> {
    let mut reads: Vec<i32> = s.rows.cx.g.uses[val]
        .iter()
        .map(|&u| s.read_time(u))
        .collect();
    reads.sort_unstable();
    reads
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-1010
/// Count rows in `crit` that fall inside the actually freeable interval `(t0 + 1)..=(t1 - load_lat)`.
fn gap_crit_hits(
    (t0, t1): (i32, i32),
    (load_lat, ii): (i32, i32),
    crit: &BTreeSet<usize>,
) -> usize {
    let end = (t1 - load_lat).min(t0 + ii);
    if end <= t0 {
        return 0;
    }
    (t0 + 1..=end)
        .filter(|&t| crit.contains(&(t.rem_euclid(ii) as usize)))
        .count()
}

// TRLC-LINKS: REQ-TC-917
/// Sorted deduplicated statement indices reading `val` at or before `cut`.
fn direct_stmts_up_to(s: &Ims, val: usize, cut: i32) -> Vec<usize> {
    let mut direct: Vec<usize> = s.rows.cx.g.uses[val]
        .iter()
        .filter(|&&u| s.read_time(u) <= cut)
        .map(|&(o, _)| o)
        .collect();
    direct.sort_unstable();
    direct.dedup();
    direct
}

// TRLC-LINKS: REQ-TC-916, REQ-TC-917, REQ-TC-1011
/// Claim one bus slot from `slack` for valid second-load `sp`, tracking both per-bus and total
/// slack so flexible `Table` accesses shifting to DM free PM slots for `DBus::Pm` reloads.
fn take_bus_slot(d: &Desc, sp: &Spill, slack: &mut BusSlack) -> bool {
    let Some((obj, _)) = load_info(d, sp.val) else {
        return false;
    };
    if slack.tot <= 0 || crate::reload::moved(d, sp).is_none() {
        return false;
    }
    let rg = &d.regions[d.objs[obj].region];
    match rg.bus {
        DBus::Pm => claim_pm_slot(slack),
        DBus::Dm => claim_dm_slot(slack),
        DBus::Any => claim_any_slot(slack, rg.kind == RegionKind::Table),
    }
}

// TRLC-LINKS: REQ-TC-1011
/// Deduct one PM-only slot from `slack` if available.
fn claim_pm_slot(slack: &mut BusSlack) -> bool {
    if slack.pm <= 0 {
        return false;
    }
    slack.pm -= 1;
    slack.tot -= 1;
    slack.dm = slack.dm.min(slack.tot);
    slack.tab_pm = (slack.tab_pm - 1).max(0);
    true
}

// TRLC-LINKS: REQ-TC-1011
/// Deduct one DM-only slot from `slack` if available.
fn claim_dm_slot(slack: &mut BusSlack) -> bool {
    if slack.dm <= 0 {
        return false;
    }
    slack.dm -= 1;
    slack.tot -= 1;
    slack.pm = slack.pm.min(slack.tot);
    true
}

// TRLC-LINKS: REQ-TC-1011
/// Deduct one flexible (`bus=any`) slot from `slack`, preferring unused PM cache for tables.
fn claim_any_slot(slack: &mut BusSlack, is_table: bool) -> bool {
    if is_table && slack.tab_pm > 0 {
        return claim_pm_slot(slack);
    }
    slack.tot -= 1;
    slack.dm = slack.dm.min(slack.tot);
    slack.pm = slack.pm.min(slack.tot);
    true
}

// TRLC-LINKS: REQ-TC-917
/// Construct a second-load [`Spill`] entry for `val` keeping `direct` on the first load.
fn make_again(val: usize, direct: Vec<usize>) -> Spill {
    Spill {
        val,
        direct,
        remat: false,
        again: true,
        skip: false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Model;
    use sharc_isa::target::Cpu;

    // TRLC-LINKS: REQ-TC-917
    /// Verify `zero_ireg_cost` accepts already-hot `REC` loads and `TAB` loads when PM has room,
    /// while rejecting a fresh `main` `TAB` load when PM cache is full and `TAB_dm` has no hot window.
    #[test]
    fn zero_ireg_cost_prefers_hot_rec_over_main_tab_when_pm_full() {
        let mut src = String::from(
            "kernel cost_test\nlanes 2\nregion REC record bus=dm\nobj REC.r0\nregion TAB table bus=any\n",
        );
        for i in 0..4 {
            src += &format!("obj TAB.t{i} x=c:{i} y=c:{i}\n");
        }
        src +=
            "r0 = load REC.r0\nt0 = load TAB.t0\na = fadd r0 t0\nb = fadd a r0\nstore REC.r0 b\n";
        let d = crate::ksd::parse(&src).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let p = Params {
            swing: true,
            chains: true,
            ..Params::default()
        };
        let rctx = build_reload_ctx((&cx, &p), (&d, None), 0);
        // val 0 is hot REC.r0 (load + store) -> 0 extra index regs even when PM is full
        assert!(zero_ireg_cost(&rctx, 0, 0));
        // val 1 is main TAB.t0 -> free while PM has room, costs +1 DM reg when PM is full
        assert!(zero_ireg_cost(&rctx, 1, 1));
        assert!(!zero_ireg_cost(&rctx, 1, 0));
    }

    // TRLC-LINKS: REQ-TC-917
    /// Verify `pick_full_reloads` cuts an already-hot `REC` load in `full.loads` when PM cache is
    /// full while refusing a fresh `main` `TAB` load that would spawn an extra DM index register.
    #[test]
    fn pick_full_reloads_cuts_zero_ireg_rec_load_over_paid_tab_load() {
        let mut src = String::from(
            "kernel full_pick\nlanes 2\nregion REC record bus=dm\nobj REC.r0\nregion TAB table bus=any\n",
        );
        for i in 0..34 {
            src += &format!("obj TAB.t{i} x=c:{i} y=c:{i}\n");
        }
        src += "r0 = load REC.r0\nt0 = load TAB.t0\na0 = fadd r0 t0\n";
        for i in 1..34 {
            src += &format!("t{i} = load TAB.t{i}\na{i} = fadd a{} t{i}\n", i - 1);
        }
        src += "b0 = fadd a33 t0\nb1 = fadd b0 r0\nstore REC.r0 b1\n";
        let d = crate::ksd::parse(&src).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let p = Params {
            gap: 6,
            stages: 3,
            swing: true,
            chains: true,
            ..Params::default()
        };
        let s = super::super::build(&cx, (44, &p), (None, false)).expect("swing build");
        let carry = Some(s.carry_placed());
        let full_both = Full {
            vals: Vec::new(),
            over: 1,
            loads: vec![1, 0], // val 1 = main TAB.t0 (paid), val 0 = hot REC.r0 (0 regs)
        };
        let pick = pick_full_reloads((&cx, 44, &p), (&d, &carry), &full_both);
        assert_eq!(pick.len(), 1);
        assert_eq!(
            pick[0].val, 0,
            "must cut zero-ireg hot REC.r0, not main TAB.t0"
        );
        assert!(pick[0].again);
    }
}
