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

/// Immutable context shared by reload-budgeting queries for one repair round.
struct ReloadCtx<'c, 'a> {
    cx: &'c Ctx<'a>,
    d: &'c Desc,
    laid: Laid,
    dm_hot_tab_objs: usize,
    dm_iregs_used: usize,
    free_pm_init: i32,
}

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

// TRLC-LINKS: REQ-TC-916, REQ-TC-917, REQ-TC-977
/// Select up to [`SWING_AGAIN_BATCH`] second loads for a `Why::Again` miss under `Params::swing`:
/// prioritizes reloads spanning over-capacity file rows (`zero`-cost first, then budgeted paid
/// reloads) before falling back to non-hot reloads so single-row residual overflow (e.g. a long
/// table constant crossing the last 17/16 row) is cut instead of stalling on non-hot loads.
pub(crate) fn pick_again_reloads(
    (cx, ii, p): (&Ctx, i32, &Params),
    (d, carry): (&Desc, &Option<Carry>),
    vals: &[(usize, Vec<usize>)],
) -> Vec<Spill> {
    let (mut free_dm, mut free_pm) = bus_slack(cx, d, ii);
    let ims = rebuild_ims((cx, ii, p), carry);
    let rep = ims.as_ref().map(eval::evaluate);
    let rctx = build_reload_ctx((cx, p), (d, ims.as_ref()), free_pm);
    let limit = again_batch_limit(rep.as_ref());
    let hot = hot_file_vals(rep.as_ref());
    let (zero, paid) = partition_by_ireg_cost(&rctx, vals);
    let passes = again_pass_order(&rctx, (&zero, &paid), &hot);
    for group in passes {
        let pick = take_batch(&rctx, &group, (limit, &mut free_dm, &mut free_pm));
        if !pick.is_empty() {
            return pick;
        }
    }
    Vec::new()
}

// TRLC-LINKS: REQ-TC-977
/// Values spanning at least one over-capacity file row in `rep` (empty when `file_excess == 0`).
fn hot_file_vals(rep: Option<&EvalReport>) -> BTreeSet<usize> {
    let Some(rep) = rep.filter(|r| !r.hot_file_rows.is_empty()) else {
        return BTreeSet::new();
    };
    rep.units
        .iter()
        .filter(|u| {
            rep.hot_file_rows
                .iter()
                .any(|&q| eval::has_row(&u.cells, q))
        })
        .map(|u| u.val)
        .collect()
}

// TRLC-LINKS: REQ-TC-977
/// Order `Again` candidate passes: hot zero-cost, hot safe-paid, remaining zero-cost, remaining
/// safe-paid (collapsing to `[zero, safe_paid]` when `hot` is empty).
fn again_pass_order<'a>(
    rctx: &ReloadCtx,
    (zero, paid): (&[&'a AgainEntry], &[&'a AgainEntry]),
    hot: &BTreeSet<usize>,
) -> Vec<Vec<&'a AgainEntry>> {
    let safe_paid: Vec<&AgainEntry> = paid
        .iter()
        .copied()
        .filter(|e| can_spend_dm_ireg(rctx) || table_absorbable(rctx, e.0))
        .collect();
    if hot.is_empty() {
        return vec![zero.to_vec(), safe_paid];
    }
    let (z_hot, z_rest): (Vec<_>, Vec<_>) = zero.iter().copied().partition(|e| hot.contains(&e.0));
    let (p_hot, p_rest): (Vec<_>, Vec<_>) = safe_paid.into_iter().partition(|e| hot.contains(&e.0));
    vec![z_hot, p_hot, z_rest, p_rest]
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

// TRLC-LINKS: REQ-TC-917, REQ-TC-919
/// Cut at most one zero-index-register over-live load spanning `>= 2` `hot_file_rows` before
/// applying `Why::Apart` (avoiding premature `apart` rebuilds or paid DM-ireg spills).
pub(crate) fn pick_hot_reloads(
    (cx, ii, p): (&Ctx, i32, &Params),
    (d, carry): (&Desc, &Option<Carry>),
) -> Vec<Spill> {
    let (mut free_dm, mut free_pm) = bus_slack(cx, d, ii);
    if free_dm <= 0 && free_pm <= 0 {
        return Vec::new();
    }
    let Some(ims) = rebuild_ims((cx, ii, p), carry) else {
        return Vec::new();
    };
    let rep = eval::evaluate(&ims);
    if rep.hot_file_rows.is_empty() {
        return Vec::new();
    }
    let rctx = build_reload_ctx((cx, p), (d, Some(&ims)), free_pm);
    let mut best = Vec::new();
    let mut seen = BTreeSet::new();
    collect_row_loads(
        (&ims, &rep),
        (&rep.hot_file_rows, 1),
        (&mut seen, &mut best),
    );
    best.retain(|c| c.rev_hits.0 >= 2);
    best.sort_by_key(|c| (c.tier, c.dist, c.rev_hits, c.rev_life, c.val));
    let crit: BTreeSet<usize> = rep.hot_file_rows.iter().copied().collect();
    choose_full_pass(
        (&rctx, &ims, &crit),
        (&best, true),
        (1, &mut free_dm, &mut free_pm),
    )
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
    let (mut free_dm, mut free_pm) = bus_slack(cx, d, ii);
    if free_dm <= 0 && free_pm <= 0 {
        return Vec::new();
    }
    let Some(ims) = rebuild_ims((cx, ii, p), carry) else {
        return Vec::new();
    };
    let rctx = build_reload_ctx((cx, p), (d, Some(&ims)), free_pm);
    let rep = eval::evaluate(&ims);
    let cands = rank_full_candidates(&ims, &rep, full);
    let limit = full.over.clamp(1, SWING_AGAIN_BATCH);
    choose_full_batch(
        (&rctx, &ims, &rep),
        &cands,
        (limit, &mut free_dm, &mut free_pm),
    )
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

// TRLC-LINKS: REQ-TC-917
/// Build [`ReloadCtx`] summarizing laid-out object state and static base DM index-register demand.
fn build_reload_ctx<'c, 'a>(
    (cx, p): (&'c Ctx<'a>, &Params),
    (d, ims): (&'c Desc, Option<&Ims<'c, 'a>>),
    free_pm_init: i32,
) -> ReloadCtx<'c, 'a> {
    let hot: Vec<usize> = p.hot.iter().copied().collect();
    let laid = Laid::with_levels(cx, (&hot, p.levels));
    let dm_hot_tab_objs = ims.map_or(0, |s| count_dm_hot_tab_objs(&s.rows, &laid));
    let dm_iregs_used = static_dm_iregs((cx, d, &laid), (ims, dm_hot_tab_objs, free_pm_init));
    ReloadCtx {
        cx,
        d,
        laid,
        dm_hot_tab_objs,
        dm_iregs_used,
        free_pm_init,
    }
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

// TRLC-LINKS: REQ-TC-917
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
    usize::from(free_pm == 0 || has_dm)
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

// TRLC-LINKS: REQ-TC-917
/// Whether any placed op of region `rg_idx` currently uses `Bus::Dm` in `r`.
fn region_used_on_dm(r: &Rows, rg_idx: usize) -> bool {
    (0..r.cx.g.ops.len()).any(|o| {
        let on_dm = r.t[o].is_some_and(|t| r.bus_at(o, t) == Some(Bus::Dm));
        on_dm && crate::rows::region_of(r.cx, o) == Some(rg_idx)
    })
}

// TRLC-LINKS: REQ-TC-916, REQ-TC-917, REQ-TC-977
/// Remaining `(free_dm, free_pm)` bus slots of `d` at `ii`, matching `bound::accesses` on
/// whole-instruction (`alone`) rows and returning `free_pm == 0` when no region may use PM.
pub(crate) fn bus_slack(cx: &Ctx, d: &Desc, ii: i32) -> (i32, i32) {
    let (dm, pm, tab, whole, alone) = count_bus_demand(cx, d);
    let avail = (ii - alone).max(0);
    let has_pm = d.regions.iter().any(|r| r.bus != DBus::Dm);
    let pm_cap = if has_pm {
        ((cx.m.pm().sets * cx.m.pm().ways) as i32).min(avail)
    } else {
        0
    };
    let (whole_dm, whole_pm) = split_whole_regions(&whole, (pm_cap - pm).max(0));
    let tab_pm = tab.min((pm_cap - pm - whole_pm).max(0));
    let free_pm = (pm_cap - pm - whole_pm - tab_pm).max(0);
    let free_dm = (avail - dm - whole_dm - (tab - tab_pm)).max(0);
    (free_dm, free_pm)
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

// TRLC-LINKS: REQ-TC-916, REQ-TC-917
/// Split `Why::Again` candidates into `(zero_ireg_cost, paid_ireg_cost)` keeping original order.
fn partition_by_ireg_cost<'a>(
    rctx: &ReloadCtx,
    vals: &'a [AgainEntry],
) -> (Vec<&'a AgainEntry>, Vec<&'a AgainEntry>) {
    let (mut zero, mut paid) = (Vec::new(), Vec::new());
    for entry in vals {
        if zero_ireg_cost(rctx, entry.0, rctx.free_pm_init) {
            zero.push(entry);
        } else {
            paid.push(entry);
        }
    }
    (zero, paid)
}

// TRLC-LINKS: REQ-TC-916, REQ-TC-917
/// Take up to `limit` valid budgeted reloads from `entries`, deducting from `(free_dm, free_pm)`.
fn take_batch(
    rctx: &ReloadCtx,
    entries: &[&AgainEntry],
    (limit, free_dm, free_pm): (usize, &mut i32, &mut i32),
) -> Vec<Spill> {
    let mut pick = Vec::new();
    for entry in entries {
        if pick.len() >= limit {
            break;
        }
        let sp = make_again(entry.0, entry.1.clone());
        if take_bus_slot(rctx.d, &sp, (free_dm, free_pm)) {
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
    (limit, free_dm, free_pm): (usize, &mut i32, &mut i32),
) -> Vec<Spill> {
    let crit_rows = if rep.hot_file_rows.is_empty() {
        &rep.tight_file_rows
    } else {
        &rep.hot_file_rows
    };
    let crit: BTreeSet<usize> = crit_rows.iter().copied().collect();
    let pick = choose_full_pass((rctx, s, &crit), (cands, true), (limit, free_dm, free_pm));
    if !pick.is_empty() {
        return pick;
    }
    choose_full_pass(
        (rctx, s, &crit),
        (cands, false),
        (limit.min(1), free_dm, free_pm),
    )
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-977
/// Single pass selecting `zero_only` or paid second loads from `cands` for `Why::Full`.
fn choose_full_pass(
    (rctx, s, crit): (&ReloadCtx, &Ims, &BTreeSet<usize>),
    (cands, zero_only): (&[FullCand], bool),
    (limit, free_dm, free_pm): (usize, &mut i32, &mut i32),
) -> Vec<Spill> {
    let mut pick = Vec::new();
    for c in cands {
        if pick.len() >= limit {
            break;
        }
        if !full_cand_allowed(rctx, (c.val, *free_pm, zero_only)) {
            continue;
        }
        let Some(direct) = best_split_direct(s, rctx.d, (c.val, crit)) else {
            continue;
        };
        let sp = make_again(c.val, direct);
        if take_bus_slot(rctx.d, &sp, (free_dm, free_pm)) {
            pick.push(sp);
        }
    }
    pick
}

// TRLC-LINKS: REQ-TC-917, REQ-TC-977
/// Whether candidate loaded value `val` is eligible in a `zero_only` or paid `Why::Full` pass.
fn full_cand_allowed(rctx: &ReloadCtx, (val, free_pm, zero_only): (usize, i32, bool)) -> bool {
    let is_zero = zero_ireg_cost(rctx, val, free_pm);
    if zero_only {
        return is_zero;
    }
    !is_zero && (can_spend_dm_ireg(rctx) || table_absorbable(rctx, val))
}

// TRLC-LINKS: REQ-TC-917
/// Choose the `direct` statement set that cuts loaded value `val` across a critical row (or
/// its widest read gap `> 1` when `crit` is empty) such that `reload::moved` succeeds.
fn best_split_direct(
    s: &Ims,
    d: &Desc,
    (val, crit): (usize, &BTreeSet<usize>),
) -> Option<Vec<usize>> {
    for cut in ranked_split_cuts(s, val, crit) {
        let direct = direct_stmts_up_to(s, val, cut);
        let sp = make_again(val, direct.clone());
        if crate::reload::moved(d, &sp).is_some() {
            return Some(direct);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-917
/// Candidate cut times between consecutive reads of `val` (gap `> 1`): when `crit` is
/// non-empty, restricts to gaps crossing at least one critical row so every emitted second
/// load strictly relieves pressure on a critical row.
fn ranked_split_cuts(s: &Ims, val: usize, crit: &BTreeSet<usize>) -> Vec<i32> {
    let reads = sorted_read_times(s, val);
    let mut cuts: Vec<(i32, i32)> = reads
        .windows(2)
        .filter(|w| w[1] - w[0] > 1)
        .filter(|w| crit.is_empty() || gap_crosses_crit((w[0], w[1]), crit, s.rows.ii))
        .map(|w| (w[1] - w[0], w[0]))
        .collect();
    cuts.sort_by_key(|&(gap, cut)| (std::cmp::Reverse(gap), std::cmp::Reverse(cut)));
    cuts.into_iter().map(|x| x.1).collect()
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

// TRLC-LINKS: REQ-TC-917
/// Whether the open interval `(t0, t1)` between consecutive reads crosses any row in `crit`.
fn gap_crosses_crit((t0, t1): (i32, i32), crit: &BTreeSet<usize>, ii: i32) -> bool {
    let end = t1.min(t0 + ii);
    (t0 + 1..=end).any(|t| crit.contains(&(t.rem_euclid(ii) as usize)))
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

// TRLC-LINKS: REQ-TC-916, REQ-TC-917
/// Claim one bus slot from `(free_dm, free_pm)` for valid second-load `sp`, preferring PM for
/// flexible `Table` reloads while PM cache has room.
fn take_bus_slot(d: &Desc, sp: &Spill, (free_dm, free_pm): (&mut i32, &mut i32)) -> bool {
    let Some((obj, _)) = load_info(d, sp.val) else {
        return false;
    };
    if crate::reload::moved(d, sp).is_none() {
        return false;
    }
    let rg = &d.regions[d.objs[obj].region];
    let slot = match rg.bus {
        DBus::Pm => free_pm,
        DBus::Any if rg.kind == RegionKind::Table && *free_pm > 0 => free_pm,
        _ => free_dm,
    };
    if *slot <= 0 {
        return false;
    }
    *slot -= 1;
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
