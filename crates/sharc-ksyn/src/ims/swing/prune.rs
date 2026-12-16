// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Pre-round sound II feasibility pruning and heuristic per-II register-excess early stop under
//! `KSYN_SWING` (REQ-TC-973): skips IIs below a sound lower bound of the whole search at that II
//! (the bus-budgeted consistent-pair compute floor without `R=R` copies, accounting for every
//! shared value that later second-load, scratch-spill, or exit-remat rounds could split within
//! the free DM/PM bus slots, or the sound register-cycle lower bound), and heuristically stops
//! an II early when repair rounds stall on `file_excess > 0` (the stall stop is a heuristic
//! early stop, not a sound bound).

use super::{eval, exit_fix, orient};
use crate::desc::{Bus as DBus, Desc, Stmt};
use crate::ims::{Carry, Ims};
use crate::ir::{Kind, Unit};
use crate::prep::Ctx;
use crate::rows::{Params, Rows};
use sharc_isa::machine::Hazard;

/// Maximum shared `Mul`/`Alu` register units enumerated exhaustively for the exact pair floor.
const EXACT_SHARED_MAX: usize = 16;
/// Maximum shared units in one connected component for 3-state budgeted enumeration.
const COMP_BUDGET_MAX: usize = 8;
/// Maximum total free bus slots tracked explicitly in the 2D component budget DP.
const MAX_BUDGET_DP: usize = 16;
/// Maximum total shared units tracked by bitmasks in [`max_sound_consistent_pairs`].
const MAX_SHARED_UNITS: usize = 64;
/// Consecutive register-miss rounds with `file_excess > 0` and no strict progress before stopping.
const STALE_EXCESS_LIMIT: usize = 3;
/// Multiplier over `file_cap` above which unrecoverable slow progress stops an II early.
const HUGE_EXCESS_MULT: usize = 4;

// TRLC-LINKS: REQ-TC-973
/// Stale-round threshold scaled by residual `file_excess`: 3 near capacity (`<= 4 * cap`),
/// 2 at moderate overflow (`<= 8 * cap`), and 1 at huge overflow (`> 8 * cap`).
fn stale_limit_for(file_excess: usize, file_cap: usize) -> usize {
    if file_excess > 2 * HUGE_EXCESS_MULT * file_cap {
        1
    } else if file_excess > HUGE_EXCESS_MULT * file_cap {
        2
    } else {
        STALE_EXCESS_LIMIT
    }
}

/// Heuristic per-II register-pressure early-stop tracker for `core::at_ii` under
/// `Params::swing` (REQ-TC-973, REQ-TC-1010). This stall gate is a heuristic early stop, not a
/// sound bound, and never stops an II whose `(file_excess, file_excess + grp_excess)` is falling.
pub(crate) struct SwingGate {
    best_excess: usize,
    best_total: usize,
    stale_rounds: usize,
    zero_rounds: usize,
}

impl SwingGate {
    // TRLC-LINKS: REQ-TC-973, REQ-TC-1010, REQ-TC-1011
    /// Initialize a fresh progress gate at the start of an II.
    pub(crate) fn new() -> Self {
        Self {
            best_excess: usize::MAX,
            best_total: usize::MAX,
            stale_rounds: 0,
            zero_rounds: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-1010, REQ-TC-1011
    /// Consecutive non-improving rounds (either `file_excess > 0` stalls or repeated `(0, 0)`
    /// wrap-colouring misses past the first `(0, 0)` round) used to escalate paid cuts.
    pub(crate) fn stale_rounds(&self) -> usize {
        self.stale_rounds.max(self.zero_rounds.saturating_sub(1))
    }

    // TRLC-LINKS: REQ-TC-973, REQ-TC-1010, REQ-TC-1011
    /// Record one `Miss::Registers` round's pre-color `(file_excess, grp_excess)` and return
    /// `Some(reason)` for a heuristic early stop only when `file_excess > 0` stalls without
    /// progress. Never stops while `file_excess == 0` or while `(file_excess, total)` is falling.
    pub(crate) fn check(
        &mut self,
        cx: &Ctx,
        (file_excess, grp_excess): (usize, usize),
    ) -> Option<String> {
        if file_excess == 0 {
            self.best_excess = usize::MAX;
            self.best_total = usize::MAX;
            self.stale_rounds = 0;
            self.zero_rounds = if grp_excess == 0 {
                self.zero_rounds + 1
            } else {
                0
            };
            return None;
        }
        self.zero_rounds = 0;
        let total = file_excess + grp_excess;
        if (file_excess, total) < (self.best_excess, self.best_total) {
            self.best_excess = file_excess;
            self.best_total = total;
            self.stale_rounds = 0;
            return None;
        }
        self.stale_rounds += 1;
        let file_cap = (16 - cx.pinned.count_ones()) as usize;
        let limit = stale_limit_for(file_excess, file_cap);
        if self.stale_rounds >= limit {
            return Some(format!(
                "no file_excess progress for {} rounds (best={}, cur={file_excess})",
                self.stale_rounds, self.best_excess
            ));
        }
        None
    }
}

// TRLC-LINKS: REQ-TC-973
/// Sound pre-round feasibility check for `Params::swing`: returns `Some(reason)` only when `ii`
/// provably cannot yield a valid swing schedule on `cx` under `p` across the whole search at `ii`
/// (accounting for any second loads, scratch spills, or exit rematerializations that later rounds
/// could add within the free DM/PM bus slots at `ii`, without `R=R` copies).
pub(crate) fn infeasible_reason(cx: &Ctx, ii: i32, p: &Params) -> Option<String> {
    let bound = crate::bound::Bounds::of(cx, p.stages);
    let top = bound.top();
    if top.ii > ii {
        return Some(format!("bound {} > II {ii} ({})", top.ii, top.why));
    }
    let floor = sound_compute_floor(cx, ii, p);
    if floor > ii {
        return Some(format!(
            "sound bus-budgeted consistent-pair compute floor {floor} > II {ii}"
        ));
    }
    let reg_ii = min_reg_ii(cx, ii);
    if reg_ii > ii {
        return Some(format!("register-cycle lower bound {reg_ii} > II {ii}"));
    }
    None
}

// TRLC-LINKS: REQ-TC-973
/// Exact compute-row floor of the current description `cx` under `p` without `R=R` copies or
/// future rewrites (used for diagnostics and unit verification).
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn exact_compute_floor(cx: &Ctx, p: &Params) -> i32 {
    let (base_rows, alu_rows) = compute_row_demands(cx);
    let max_pairs = max_consistent_pairs(cx, p);
    base_rows.saturating_sub(max_pairs).max(alu_rows) as i32
}

// TRLC-LINKS: REQ-TC-973
/// Sound compute-row lower bound of the whole swing search at `ii` (without `R=R` copies):
/// maximizes consistent `(Mul, Alu)` pairs over the most favourable set of shared register units
/// that later rounds could split via second loads (`1` slot on the object's bus), scratch spills
/// (`2` slots on `Any`), or exit-guard rematerialization (`0` bus slots) within the free DM/PM
/// bus budget at `ii`.
pub(crate) fn sound_compute_floor(cx: &Ctx, ii: i32, p: &Params) -> i32 {
    let (base_rows, alu_rows) = compute_row_demands(cx);
    let max_pairs = max_sound_consistent_pairs(cx, ii, p);
    base_rows.saturating_sub(max_pairs).max(alu_rows) as i32
}

// TRLC-LINKS: REQ-TC-973
/// Exact `(base_compute_rows, alu_blocked_rows)` matching `Rows::template` and `Rows::guard_block`.
fn compute_row_demands(cx: &Ctx) -> (usize, usize) {
    let flag = guard_flag_lat(cx);
    let call_extra =
        usize::from(flag.is_some() && cx.m.clear_dist(Hazard::CondBranchAfterCompute) > 1);
    let no_alu = flag.map_or(0, |q| (q - 1).max(0) as usize);
    let (mut base, mut alu) = (0usize, 0usize);
    for o in 0..cx.g.ops.len() {
        let (db, da) = op_row_demand(cx, o, (call_extra, no_alu));
        base += db;
        alu += da;
    }
    (base, alu)
}

// TRLC-LINKS: REQ-TC-973
/// Compute-row and ALU-row demand of single op `o` matching `Rows::template`.
fn op_row_demand(cx: &Ctx, o: usize, (call_extra, no_alu): (usize, usize)) -> (usize, usize) {
    match cx.unit(o) {
        Unit::Mul => (1, 0),
        Unit::Alu => (1, 1),
        Unit::Sel => (2, 2),
        Unit::Call => (1 + call_extra, 1 + no_alu),
        _ if cx.tf_lane(o) => (1, 1),
        _ => (0, 0),
    }
}

// TRLC-LINKS: REQ-TC-973
/// Latency `q` of the guard's folded ALU flag edge (`None` if no ALU flag feeds a guard),
/// matching `rows::flag_of`.
fn guard_flag_lat(cx: &Ctx) -> Option<i32> {
    let g = cx.g.ops.iter().position(|o| o.kind == Kind::Guard)?;
    let f = cx.g.prod[cx.g.ops[g].srcs[0]]?;
    let e = cx.g.edges.iter().find(|e| e.from == f && e.to == g)?;
    matches!(cx.unit(f), Unit::Alu).then_some(e.lat)
}

/// Minimum bus-slot cost `(dm, pm, tot)` to split a shared register unit across halves in a
/// later repair round (`Free` for exit-guard remat; `Unsplittable` for pinned/unrenamable units).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SplitCost {
    Free,
    Slot(i32, i32, i32),
    Unsplittable,
}

/// Sound upper-bound free bus-slot budget `(rem_dm, rem_pm, rem_tot)` at `ii`.
type BusBudget = (i32, i32, i32);

// TRLC-LINKS: REQ-TC-973, REQ-TC-1013
/// Sound upper bound on simultaneously packable `(Mul, Alu)` pairs in `Rows` under `p` on the
/// current description `cx` without future rewrites, exact via op-connected component DP.
#[cfg_attr(not(test), allow(dead_code))]
fn max_consistent_pairs(cx: &Ctx, p: &Params) -> usize {
    let (units, base_mask, apart) = orient::init_tables(cx, p);
    let (muls, alus, used_m, used_a) = collect_eligible_mf(cx, (&units, &base_mask, &apart));
    let shared: Vec<usize> = (0..units.len())
        .filter(|&u| used_m[u] && used_a[u])
        .collect();
    if shared.is_empty() {
        return muls.len().min(alus.len());
    }
    exact_max_pairs_active(cx, (&muls, &alus), (&units, &shared))
}

// TRLC-LINKS: REQ-TC-973, REQ-TC-1013
/// Sound upper bound on simultaneously packable `(Mul, Alu)` pairs over all subsets of shared
/// register units that later rounds could split within the free DM/PM bus slots at `ii`, using
/// op-connected component DP so descriptions with `> 16` shared units stay exact and sound.
fn max_sound_consistent_pairs(cx: &Ctx, ii: i32, p: &Params) -> usize {
    let (units, base_mask, apart) = orient::init_tables(cx, p);
    let (muls, alus, used_m, used_a) = collect_eligible_mf(cx, (&units, &base_mask, &apart));
    let shared: Vec<usize> = (0..units.len())
        .filter(|&u| used_m[u] && used_a[u])
        .collect();
    if shared.is_empty() || shared.len() > MAX_SHARED_UNITS {
        return muls.len().min(alus.len());
    }
    let budget = free_bus_budget(cx, ii);
    let crossing = exit_fix::crossing_values(cx.d);
    let costs: Vec<SplitCost> = shared
        .iter()
        .map(|&su| filter_split_cost(unit_split_cost(cx, (&units, &crossing), su), budget))
        .collect();
    if let Some(masks) = feasible_split_masks(&costs, budget) {
        return masks
            .into_iter()
            .map(|sm| exact_max_pairs_split(cx, (&muls, &alus), (&units, &shared, sm)))
            .max()
            .unwrap_or(0);
    }
    sound_comp_budget_pairs(cx, (&muls, &alus), (&units, &shared, &costs, budget.2))
}

// TRLC-LINKS: REQ-TC-1013
/// Downgrade any single split whose bus cost alone exceeds `budget` to `Unsplittable`.
fn filter_split_cost(cost: SplitCost, budget: BusBudget) -> SplitCost {
    match cost {
        SplitCost::Slot(d, p, t) if !budget_covers((d, p, t), budget) => SplitCost::Unsplittable,
        other => other,
    }
}

// TRLC-LINKS: REQ-TC-973
/// Sound upper-bound free bus slots `(rem_dm, rem_pm, rem_tot)` at `ii`, matching
/// `bound::accesses` and `bound::BusLoad::cycles` (`d <= avail`, `p <= pm_max`, `d + p <= avail + min(avail, cap)`).
fn free_bus_budget(cx: &Ctx, ii: i32) -> BusBudget {
    let (dm, pm, any, alone) = count_bus_ops(cx);
    let avail = (ii - alone).max(0);
    let cap = (cx.m.pm().sets * cx.m.pm().ways) as i32;
    let pm_max = if avail <= cap {
        avail
    } else {
        (avail + cap) / 2
    };
    let tot_max = avail + cap.min(avail);
    (
        (avail - dm).max(0),
        (pm_max - pm).max(0),
        (tot_max - dm - pm - any).max(0),
    )
}

// TRLC-LINKS: REQ-TC-973
/// Count `(dm, pm, any, alone)` bus slot demands in `cx`, matching `bound::accesses`.
fn count_bus_ops(cx: &Ctx) -> (i32, i32, i32, i32) {
    let mut acc = (0i32, 0i32, 0i32, 0i32);
    for o in 0..cx.g.ops.len() {
        tally_bus_op(cx, o, &mut acc);
    }
    acc
}

// TRLC-LINKS: REQ-TC-973
/// Add op `o`'s bus or whole-instruction slot demand to `(dm, pm, any, alone)`.
fn tally_bus_op(cx: &Ctx, o: usize, acc: &mut (i32, i32, i32, i32)) {
    match cx.g.ops[o].kind {
        Kind::Store { lane: Some(_), .. } if cx.tf_lane(o) => acc.3 += 1,
        Kind::Store { lane: Some(_), .. } | Kind::Load { via: true, .. } => acc.3 += 2,
        Kind::Load { obj, .. } | Kind::Store { obj, .. } => tally_mem_bus(cx, obj, acc),
        _ => {
            let solo = matches!(
                cx.unit(o),
                Unit::Gather | Unit::Call | Unit::Sel | Unit::Move
            );
            acc.3 += i32::from(solo);
        }
    }
}

// TRLC-LINKS: REQ-TC-973
/// Increment the DM, PM, or Any counter in `acc` for plain memory access to `obj`.
fn tally_mem_bus(cx: &Ctx, obj: usize, acc: &mut (i32, i32, i32, i32)) {
    match cx.d.regions[cx.d.objs[obj].region].bus {
        DBus::Dm => acc.0 += 1,
        DBus::Pm => acc.1 += 1,
        DBus::Any => acc.2 += 1,
    }
}

// TRLC-LINKS: REQ-TC-973
/// Minimum rewrite cost to split shared unit `su` across halves in a later round.
fn unit_split_cost(cx: &Ctx, (units, crossing): (&[usize], &[usize]), su: usize) -> SplitCost {
    let mut best = SplitCost::Unsplittable;
    for (v, &u) in units.iter().enumerate() {
        if u != su || cx.d.is_pinned(v) {
            continue;
        }
        if crossing.contains(&v) {
            return SplitCost::Free;
        }
        let cost = val_split_cost(cx, v);
        best = cheaper_split(best, cost);
    }
    best
}

// TRLC-LINKS: REQ-TC-973
/// Minimum bus-slot cost to split non-pinned value `v`: `1` bus slot for a reloadable non-scratch
/// load, else `2` `Any` slots for a scratch spill (`KSPILL`), else `Unsplittable`.
fn val_split_cost(cx: &Ctx, v: usize) -> SplitCost {
    let Some(def) = crate::spill::def_stmt(cx.d, v) else {
        return SplitCost::Unsplittable;
    };
    let has_renamable_mf = (def + 1..cx.d.stmts.len()).any(|j| {
        matches!(cx.unit(j), Unit::Mul | Unit::Alu)
            && crate::spill::renamable(cx.d, &cx.d.stmts[j], v)
    });
    if !has_renamable_mf {
        return SplitCost::Unsplittable;
    }
    match cx.d.stmts[def] {
        Stmt::Load { obj, .. } if !cx.d.scratch(obj) => load_split_cost(cx.d, obj),
        _ => SplitCost::Slot(0, 0, 2),
    }
}

// TRLC-LINKS: REQ-TC-973
/// Single-slot second-load split cost for a non-scratch load of `obj`.
fn load_split_cost(d: &Desc, obj: usize) -> SplitCost {
    match d.regions[d.objs[obj].region].bus {
        DBus::Dm => SplitCost::Slot(1, 0, 1),
        DBus::Pm => SplitCost::Slot(0, 1, 1),
        DBus::Any => SplitCost::Slot(0, 0, 1),
    }
}

// TRLC-LINKS: REQ-TC-973
/// Choose the lower-cost split option (`Free` < `1`-slot < `2`-slot < `Unsplittable`).
fn cheaper_split(a: SplitCost, b: SplitCost) -> SplitCost {
    match (a, b) {
        (SplitCost::Free, _) | (_, SplitCost::Free) => SplitCost::Free,
        (SplitCost::Unsplittable, x) | (x, SplitCost::Unsplittable) => x,
        (SplitCost::Slot(ad, ap, at), SplitCost::Slot(bd, bp, bt)) => {
            if (at, ad + ap) <= (bt, bd + bp) {
                SplitCost::Slot(ad, ap, at)
            } else {
                SplitCost::Slot(bd, bp, bt)
            }
        }
    }
}

/// A shared unit left after free splits: `(unit, Some(slot_cost))` when a paid split is
/// possible, `None` when unsplittable.
type RemUnit = (usize, Option<usize>);

/// Maximum feasible split subsets enumerated before switching to component budget DP.
const SPLIT_SUBSET_CAP: usize = 256;

// TRLC-LINKS: REQ-TC-973, REQ-TC-1013
/// Sound set of `u64` split bitmasks dominating every feasible split subset within `budget`, or
/// `None` when maximal subsets exceed [`SPLIT_SUBSET_CAP`] (handled by component budget DP).
fn feasible_split_masks(costs: &[SplitCost], budget: BusBudget) -> Option<Vec<u64>> {
    let (free_mask, paid, sum) = collect_paid_splits(costs);
    let all_paid = paid.iter().fold(0u64, |m, &(i, _)| m | (1u64 << i));
    if paid.is_empty() || budget_covers(sum, budget) {
        return Some(vec![free_mask | all_paid]);
    }
    if budget.2 <= 0 {
        return Some(vec![free_mask]);
    }
    let mut out = Vec::new();
    let mut overflow = false;
    enum_maximal_splits(&paid, (0, free_mask, budget), (&mut out, &mut overflow));
    if overflow || out.is_empty() {
        return None;
    }
    Some(out)
}

// TRLC-LINKS: REQ-TC-973, REQ-TC-1013
/// Partition `costs` into `(free_mask, paid_entries, total_paid_cost)`.
fn collect_paid_splits(costs: &[SplitCost]) -> (u64, Vec<(usize, BusBudget)>, BusBudget) {
    let mut free_mask = 0u64;
    let mut paid = Vec::new();
    let mut sum = (0, 0, 0);
    for (i, &c) in costs.iter().enumerate() {
        match c {
            SplitCost::Free => free_mask |= 1u64 << i,
            SplitCost::Slot(d, p, t) => {
                paid.push((i, (d, p, t)));
                sum = (sum.0 + d, sum.1 + p, sum.2 + t);
            }
            SplitCost::Unsplittable => {}
        }
    }
    (free_mask, paid, sum)
}

// TRLC-LINKS: REQ-TC-973
/// Whether remaining bus budget `rem` covers required split slots `need`.
fn budget_covers(need: BusBudget, rem: BusBudget) -> bool {
    need.0 <= rem.0 && need.1 <= rem.1 && need.2 <= rem.2
}

// TRLC-LINKS: REQ-TC-973
/// Subtract slot cost `cost` from remaining bus budget `rem`.
fn sub_budget(rem: BusBudget, cost: BusBudget) -> BusBudget {
    (rem.0 - cost.0, rem.1 - cost.1, rem.2 - cost.2)
}

// TRLC-LINKS: REQ-TC-973, REQ-TC-1013
/// Recursively enumerate feasible split masks in `paid[idx..]` fitting in `rem`, stopping if
/// `out.len() >= SPLIT_SUBSET_CAP` (setting `overflow = true` for sound DP fallback).
fn enum_maximal_splits(
    paid: &[(usize, BusBudget)],
    (idx, mask, rem): (usize, u64, BusBudget),
    acc: (&mut Vec<u64>, &mut bool),
) {
    if *acc.1 {
        return;
    }
    if idx == paid.len() {
        record_maximal_split(paid, (mask, rem), acc);
        return;
    }
    let (bit, cost) = paid[idx];
    if budget_covers(cost, rem) {
        let next = (idx + 1, mask | (1u64 << bit), sub_budget(rem, cost));
        enum_maximal_splits(paid, next, (acc.0, acc.1));
    }
    enum_maximal_splits(paid, (idx + 1, mask, rem), acc);
}

// TRLC-LINKS: REQ-TC-973, REQ-TC-1013
/// Record `mask` if no unselected paid split fits in `rem`, flagging `overflow` at cap.
fn record_maximal_split(
    paid: &[(usize, BusBudget)],
    (mask, rem): (u64, BusBudget),
    (out, overflow): (&mut Vec<u64>, &mut bool),
) {
    let can_add = paid
        .iter()
        .any(|&(i, cost)| (mask & (1u64 << i)) == 0 && budget_covers(cost, rem));
    if can_add {
        return;
    }
    out.push(mask);
    if out.len() >= SPLIT_SUBSET_CAP {
        *overflow = true;
    }
}

/// Eligible MF op lists and per-unit usage flags `(muls, alus, used_m, used_a)`.
type EligibleMf = (Vec<usize>, Vec<usize>, Vec<bool>, Vec<bool>);

// TRLC-LINKS: REQ-TC-973
/// Collect packable MF `Mul` and `Alu` ops satisfying `apart`, `base_mask`, and distinct units.
fn collect_eligible_mf(
    cx: &Ctx,
    (units, base_mask, apart): (&[usize], &[u16], &[bool]),
) -> EligibleMf {
    let (mut muls, mut alus) = (Vec::new(), Vec::new());
    let (mut used_m, mut used_a) = (vec![false; units.len()], vec![false; units.len()]);
    for o in 0..cx.g.ops.len() {
        if !op_eligible(cx, o, (units, base_mask, apart)) {
            continue;
        }
        match cx.unit(o) {
            Unit::Mul => {
                muls.push(o);
                cx.g.ops[o]
                    .srcs
                    .iter()
                    .for_each(|&v| used_m[units[v]] = true);
            }
            Unit::Alu => {
                alus.push(o);
                cx.g.ops[o]
                    .srcs
                    .iter()
                    .for_each(|&v| used_a[units[v]] = true);
            }
            _ => {}
        }
    }
    (muls, alus, used_m, used_a)
}

// TRLC-LINKS: REQ-TC-973
/// Whether op `o` can legally participate in a packed `(Mul, Alu)` pair under `Params::swing`.
fn op_eligible(cx: &Ctx, o: usize, (units, base_mask, apart): (&[usize], &[u16], &[bool])) -> bool {
    if cx.roles[o].is_none() || cx.g.ops[o].srcs.iter().any(|&v| apart[units[v]]) {
        return false;
    }
    orient::op_fits_base_tables(cx, o, (units, base_mask))
}

// TRLC-LINKS: REQ-TC-973, REQ-TC-1013
/// Exact maximum `min(pm, pa)` over all half assignments of unsplit `shared` register units
/// (`split_mask` bits are split across halves so both Muls and Alus may read them simultaneously).
fn exact_max_pairs_split(
    cx: &Ctx,
    (muls, alus): (&[usize], &[usize]),
    (units, shared, split_mask): (&[usize], &[usize], u64),
) -> usize {
    let active: Vec<usize> = shared
        .iter()
        .enumerate()
        .filter(|&(i, _)| (split_mask & (1u64 << i)) == 0)
        .map(|(_, &su)| su)
        .collect();
    exact_max_pairs_active(cx, (muls, alus), (units, &active))
}

// TRLC-LINKS: REQ-TC-1013
/// Exact maximum `min(pm, pa)` over all half assignments of `active` shared units via op-connected
/// component decomposition and 1D Pareto DP (`muls.len().min(alus.len())` if any component > 16).
fn exact_max_pairs_active(
    cx: &Ctx,
    (muls, alus): (&[usize], &[usize]),
    (units, active): (&[usize], &[usize]),
) -> usize {
    if active.is_empty() {
        return muls.len().min(alus.len());
    }
    let comps = active_components(cx, (muls, alus), (units, active));
    if comps.iter().any(|c| c.len() > EXACT_SHARED_MAX) {
        return muls.len().min(alus.len());
    }
    let mut dp = vec![usize::MAX; muls.len() + 1];
    dp[0] = 0;
    for comp in &comps {
        let c_units: Vec<usize> = comp.iter().map(|&i| active[i]).collect();
        let opts = comp_pareto_pairs(cx, (muls, alus), (units, &c_units));
        dp = dp_merge_pareto(&dp, &opts, muls.len());
    }
    best_pairs_from_dp(&dp, (muls.len(), alus.len()))
}

// TRLC-LINKS: REQ-TC-1013
/// Partition `active` indices into connected components linked by sharing a `Mul` or `Alu` op.
fn active_components(
    cx: &Ctx,
    (muls, alus): (&[usize], &[usize]),
    (units, active): (&[usize], &[usize]),
) -> Vec<Vec<usize>> {
    let mut adj = vec![Vec::<usize>::new(); active.len()];
    for &o in muls.iter().chain(alus) {
        let hit: Vec<usize> = active
            .iter()
            .enumerate()
            .filter(|&(_, &su)| cx.g.ops[o].srcs.iter().any(|&v| units[v] == su))
            .map(|(i, _)| i)
            .collect();
        for i in 1..hit.len() {
            adj[hit[0]].push(hit[i]);
            adj[hit[i]].push(hit[0]);
        }
    }
    collect_components(&adj)
}

// TRLC-LINKS: REQ-TC-1013
/// DFS connected components of undirected adjacency list `adj`.
fn collect_components(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut vis = vec![false; adj.len()];
    let mut out = Vec::new();
    for start in 0..adj.len() {
        if vis[start] {
            continue;
        }
        out.push(dfs_component(adj, start, &mut vis));
    }
    out
}

// TRLC-LINKS: REQ-TC-1013
/// DFS from unvisited `start`, marking `vis`; returns the component in visit order.
fn dfs_component(adj: &[Vec<usize>], start: usize, vis: &mut [bool]) -> Vec<usize> {
    let mut comp = Vec::new();
    let mut stack = vec![start];
    vis[start] = true;
    while let Some(u) = stack.pop() {
        comp.push(u);
        push_unvisited(&adj[u], vis, &mut stack);
    }
    comp
}

// TRLC-LINKS: REQ-TC-1013
/// Mark and push, in order, each neighbour in `nbrs` not yet visited.
fn push_unvisited(nbrs: &[usize], vis: &mut [bool], stack: &mut Vec<usize>) {
    for &v in nbrs {
        if !vis[v] {
            vis[v] = true;
            stack.push(v);
        }
    }
}

// TRLC-LINKS: REQ-TC-1013
/// Exact Pareto table `(lost_m, min_lost_a)` over all `2^k` half assignments of component `c_units`.
fn comp_pareto_pairs(
    cx: &Ctx,
    (muls, alus): (&[usize], &[usize]),
    (units, c_units): (&[usize], &[usize]),
) -> Vec<(usize, usize)> {
    let cm = ops_touching(cx, muls, (units, c_units));
    let ca = ops_touching(cx, alus, (units, c_units));
    let mb: Vec<u32> = cm
        .iter()
        .map(|&o| op_shared_unit_bits(cx, o, (units, c_units)))
        .collect();
    let ab: Vec<u32> = ca
        .iter()
        .map(|&o| op_shared_unit_bits(cx, o, (units, c_units)))
        .collect();
    let mut best = vec![usize::MAX; cm.len() + 1];
    for mask in 0..(1u32 << c_units.len()) {
        let lm = mb.iter().filter(|&&b| b & mask != 0).count();
        let la = ab.iter().filter(|&&b| b & !mask != 0).count();
        best[lm] = best[lm].min(la);
    }
    best.into_iter()
        .enumerate()
        .filter(|&(_, la)| la != usize::MAX)
        .collect()
}

// TRLC-LINKS: REQ-TC-1013
/// Subset of `ops` reading at least one unit in `c_units`.
fn ops_touching(cx: &Ctx, ops: &[usize], (units, c_units): (&[usize], &[usize])) -> Vec<usize> {
    ops.iter()
        .copied()
        .filter(|&o| {
            cx.g.ops[o]
                .srcs
                .iter()
                .any(|&v| c_units.contains(&units[v]))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-1013
/// Merge one component's Pareto options `(dlm, dla)` into 1D DP `dp[lost_m] = min_lost_a`.
fn dp_merge_pareto(dp: &[usize], opts: &[(usize, usize)], max_m: usize) -> Vec<usize> {
    let mut next = vec![usize::MAX; max_m + 1];
    for (lm0, &la0) in dp.iter().enumerate().filter(|&(_, &la)| la != usize::MAX) {
        for &(dlm, dla) in opts.iter().filter(|&&(dlm, _)| lm0 + dlm <= max_m) {
            let lm1 = lm0 + dlm;
            next[lm1] = next[lm1].min(la0 + dla);
        }
    }
    next
}

// TRLC-LINKS: REQ-TC-1013
/// Extract `max min(nm - lm, na - la)` from final DP table `dp[lm] = min_la`.
fn best_pairs_from_dp(dp: &[usize], (nm, na): (usize, usize)) -> usize {
    dp.iter()
        .enumerate()
        .filter(|&(_, &la)| la <= na)
        .map(|(lm, &la)| (nm - lm).min(na - la))
        .max()
        .unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-1013
/// Sound 2D component knapsack DP upper bound on consistent pairs under total free bus-slot
/// budget `rem_tot` when maximal split subsets exceed [`SPLIT_SUBSET_CAP`].
fn sound_comp_budget_pairs(
    cx: &Ctx,
    (muls, alus): (&[usize], &[usize]),
    (units, shared, costs, rem_tot): (&[usize], &[usize], &[SplitCost], i32),
) -> usize {
    let rem_u: Vec<RemUnit> = shared
        .iter()
        .zip(costs)
        .filter_map(|(&su, &c)| match c {
            SplitCost::Free => None,
            SplitCost::Unsplittable => Some((su, None)),
            SplitCost::Slot(_, _, t) => Some((su, Some(t.max(0) as usize))),
        })
        .collect();
    let cap = (rem_tot.max(0) as usize).min(MAX_BUDGET_DP);
    if rem_tot < 0 || rem_tot as usize > MAX_BUDGET_DP {
        let unspl: Vec<usize> = rem_u
            .iter()
            .filter_map(|&(su, c)| c.is_none().then_some(su))
            .collect();
        return exact_max_pairs_active(cx, (muls, alus), (units, &unspl));
    }
    let active: Vec<usize> = rem_u.iter().map(|&(su, _)| su).collect();
    let comps = active_components(cx, (muls, alus), (units, &active));
    let mut dp = vec![vec![usize::MAX; muls.len() + 1]; cap + 1];
    dp[0][0] = 0;
    for comp in &comps {
        let opts = comp_budget_pareto(cx, (muls, alus), (units, &rem_u, comp, cap));
        dp = dp_merge_budget(&dp, &opts, (cap, muls.len()));
    }
    dp.iter()
        .map(|row| best_pairs_from_dp(row, (muls.len(), alus.len())))
        .max()
        .unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-1013
/// Sound Pareto options `(spent_slots, lost_m, min_lost_a)` for one component `comp`.
fn comp_budget_pareto(
    cx: &Ctx,
    (muls, alus): (&[usize], &[usize]),
    (units, rem_u, comp, cap): (&[usize], &[RemUnit], &[usize], usize),
) -> Vec<(usize, usize, usize)> {
    if comp.len() > COMP_BUDGET_MAX {
        let unspl: Vec<usize> = comp
            .iter()
            .filter_map(|&i| rem_u[i].1.is_none().then_some(rem_u[i].0))
            .collect();
        if unspl.len() > EXACT_SHARED_MAX {
            return vec![(0, 0, 0)];
        }
        return comp_pareto_pairs(cx, (muls, alus), (units, &unspl))
            .into_iter()
            .map(|(lm, la)| (0, lm, la))
            .collect();
    }
    let c_units: Vec<usize> = comp.iter().map(|&i| rem_u[i].0).collect();
    let c_costs: Vec<Option<usize>> = comp.iter().map(|&i| rem_u[i].1).collect();
    let cm = ops_touching(cx, muls, (units, &c_units));
    let ca = ops_touching(cx, alus, (units, &c_units));
    let mb: Vec<u32> = cm
        .iter()
        .map(|&o| op_shared_unit_bits(cx, o, (units, &c_units)))
        .collect();
    let ab: Vec<u32> = ca
        .iter()
        .map(|&o| op_shared_unit_bits(cx, o, (units, &c_units)))
        .collect();
    let mut best = vec![vec![usize::MAX; cm.len() + 1]; cap + 1];
    enum_comp_states((&c_costs, &mb, &ab), (0, 0, 0, 0, cap), &mut best);
    flatten_budget_table(&best)
}

// TRLC-LINKS: REQ-TC-1013
/// Enumerate `(Mul-half, Alu-half, Split)` states for component units within slot budget `cap`.
fn enum_comp_states(
    (costs, mb, ab): (&[Option<usize>], &[u32], &[u32]),
    (idx, spent, m_mask, a_mask, cap): (usize, usize, u32, u32, usize),
    best: &mut [Vec<usize>],
) {
    if idx == costs.len() {
        let lm = mb.iter().filter(|&&b| b & m_mask != 0).count();
        let la = ab.iter().filter(|&&b| b & a_mask != 0).count();
        best[spent][lm] = best[spent][lm].min(la);
        return;
    }
    let bit = 1u32 << idx;
    enum_comp_states(
        (costs, mb, ab),
        (idx + 1, spent, m_mask, a_mask | bit, cap),
        best,
    );
    enum_comp_states(
        (costs, mb, ab),
        (idx + 1, spent, m_mask | bit, a_mask, cap),
        best,
    );
    if let Some(c) = costs[idx] {
        if spent + c <= cap {
            enum_comp_states(
                (costs, mb, ab),
                (idx + 1, spent + c, m_mask, a_mask, cap),
                best,
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-1013
/// Flatten `best[spent][lm] = min_la` into reachable `(spent, lm, la)` triples.
fn flatten_budget_table(best: &[Vec<usize>]) -> Vec<(usize, usize, usize)> {
    best.iter()
        .enumerate()
        .flat_map(|(t, row)| {
            row.iter()
                .enumerate()
                .filter(|&(_, &la)| la != usize::MAX)
                .map(move |(lm, &la)| (t, lm, la))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-1013
/// Merge component `(dt, dlm, dla)` options into 2D budget DP `dp[spent][lost_m] = min_lost_a`.
fn dp_merge_budget(
    dp: &[Vec<usize>],
    opts: &[(usize, usize, usize)],
    (cap, max_m): (usize, usize),
) -> Vec<Vec<usize>> {
    let mut next = vec![vec![usize::MAX; max_m + 1]; cap + 1];
    for (t0, row) in dp.iter().enumerate() {
        for (lm0, &la0) in row.iter().enumerate().filter(|&(_, &la)| la != usize::MAX) {
            merge_budget_cell(&mut next, (t0, lm0, la0), (opts, cap, max_m));
        }
    }
    next
}

// TRLC-LINKS: REQ-TC-1013
/// Relax `next` with every option `(dt, dlm, dla)` from reachable state `(t0, lm0, la0)`.
fn merge_budget_cell(
    next: &mut [Vec<usize>],
    (t0, lm0, la0): (usize, usize, usize),
    (opts, cap, max_m): (&[(usize, usize, usize)], usize, usize),
) {
    for &(dt, dlm, dla) in opts {
        if t0 + dt <= cap && lm0 + dlm <= max_m {
            let cell = &mut next[t0 + dt][lm0 + dlm];
            *cell = (*cell).min(la0 + dla);
        }
    }
}

// TRLC-LINKS: REQ-TC-973
/// Bitmask of `shared` register units read by op `o`.
fn op_shared_unit_bits(cx: &Ctx, o: usize, (units, shared): (&[usize], &[usize])) -> u32 {
    let mut bits = 0u32;
    for (i, &su) in shared.iter().enumerate() {
        if cx.g.ops[o].srcs.iter().any(|&v| units[v] == su) {
            bits |= 1 << i;
        }
    }
    bits
}

// TRLC-LINKS: REQ-TC-973
/// Sound static lower bound on `II` from minimum non-pinned register-cycles divided by `file_cap`:
/// every active value lives at least its shortest producer-to-reader latency (holding even under
/// arbitrary second loads or scratch spills). When no scratch spill fits (`total_bus_free < 2`),
/// also counts single-port reader serialization on computed values.
fn min_reg_ii(cx: &Ctx, ii: i32) -> i32 {
    let file_cap = (16 - cx.pinned.count_ones()) as usize;
    let p_dummy = Params {
        swing: true,
        ..Params::default()
    };
    let (units, _, _) = orient::init_tables(cx, &p_dummy);
    let no_spill_room = exact_free_mem_slots(cx, ii) < 2 && !cx.d.exit_guard();
    let mut unit_life = vec![0usize; units.len()];
    for (v, &u) in units.iter().enumerate() {
        let Some(min_l) = min_val_life(cx, v, no_spill_room) else {
            continue;
        };
        unit_life[u] = (unit_life[u] + min_l).min(ii.max(1) as usize);
    }
    let total: usize = unit_life.into_iter().sum();
    if total == 0 {
        return 1;
    }
    if file_cap == 0 {
        return i32::MAX;
    }
    total.div_ceil(file_cap) as i32
}

// TRLC-LINKS: REQ-TC-973
/// Minimum register-cycles required by non-pinned value `v` (`None` if pinned or unused).
fn min_val_life(cx: &Ctx, v: usize, no_spill_room: bool) -> Option<usize> {
    if cx.d.is_pinned(v) || cx.g.uses[v].is_empty() {
        return None;
    }
    let p = cx.g.prod[v]?;
    let is_load = matches!(cx.g.ops[p].kind, Kind::Load { via: false, .. });
    let base = if is_load {
        cx.m.load_lat().max(1) as usize
    } else {
        cx.m.result_lat().max(1) as usize
    };
    if is_load || !no_spill_room {
        return Some(base);
    }
    let (m_rd, a_rd) = count_same_unit_readers(cx, v);
    let spread = m_rd.max(a_rd).saturating_sub(1);
    Some(base + spread)
}

// TRLC-LINKS: REQ-TC-973
/// Count distinct `Mul` and distinct `Alu` reader ops of value `v`.
fn count_same_unit_readers(cx: &Ctx, v: usize) -> (usize, usize) {
    let (mut muls, mut alus) = (Vec::new(), Vec::new());
    for &(u, _) in &cx.g.uses[v] {
        match cx.unit(u) {
            Unit::Mul if !muls.contains(&u) => muls.push(u),
            Unit::Alu if !alus.contains(&u) => alus.push(u),
            _ => {}
        }
    }
    (muls.len(), alus.len())
}

// TRLC-LINKS: REQ-TC-973
/// Upper bound on total free `(DM + PM)` memory slots across `0..ii` (soundly `>=` true slack).
fn exact_free_mem_slots(cx: &Ctx, ii: i32) -> i32 {
    let mut used = 0i32;
    for (o, op) in cx.g.ops.iter().enumerate() {
        used += match op.kind {
            Kind::Store { lane: Some(_), .. } if cx.tf_lane(o) => 2,
            Kind::Store { lane: Some(_), .. } | Kind::Load { via: true, .. } => 4,
            Kind::Load { .. } | Kind::Store { .. } => 1,
            _ if matches!(
                cx.unit(o),
                Unit::Gather | Unit::Call | Unit::Sel | Unit::Move
            ) =>
            {
                2
            }
            _ => 0,
        };
    }
    (2 * ii - used).max(0)
}

// TRLC-LINKS: REQ-TC-973, REQ-TC-1010
/// Exact post-`split_loads` pre-color `(file_excess, grp_excess)` of a placed swing `carry`.
pub(crate) fn carry_excess(
    cx: &Ctx,
    (ii, p): (i32, &Params),
    carry: &Option<Carry>,
) -> Option<(usize, usize)> {
    let times = carry.as_ref()?.times();
    if times.len() != cx.g.ops.len() {
        return None;
    }
    let mut s = Ims::new(Rows::new(cx, p, ii), None)?;
    if !s.place(&times) {
        return None;
    }
    orient::refresh_hints(&mut s);
    s.split_loads();
    let rep = eval::evaluate(&s);
    Some((rep.file_excess, rep.grp_excess))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Model;
    use crate::spill::Spill;
    use sharc_isa::target::Cpu;

    // TRLC-LINKS: REQ-TC-973
    /// Kernel with 10 Muls + 10 Alus + 1 guard (`bound = 12`, bus bound `7`), where 3 shared
    /// loaded values (`x0..x2`) each feed 1 Mul and 1 Alu: without `R=R` copies or second loads,
    /// at most 8 pairs are half-consistent (`exact_compute_floor = 13 > 12` on 2146x); adding
    /// one second load for `x0` splits it across halves (`9` pairs) and drops the floor to `12`.
    fn shared_floor_ksd() -> String {
        String::from(
            "kernel floor_test\nlanes 1\n\
             region A stream step=4 bus=pm\nregion B stream step=4 bus=dm\n\
             region OUT stream step=2 bus=dm\nregion OUT2 stream step=2 bus=pm\n\
             pin k0 r4 1.0\npin k1 r5 1.0\npin k2 r12 1.0\npin k3 r13 1.0\n\
             x0 = load A@0\nx1 = load A@1\nx2 = load A@2\nx3 = load A@3\n\
             y0 = load B@0\ny1 = load B@1\ny2 = load B@2\ny3 = load B@3\n\
             m0 = fmul x0 y0\nm1 = fmul x1 y1\nm2 = fmul x2 y2\nm3 = fmul y3 k0\n\
             m4 = fmul m0 k0\nm5 = fmul m1 k1\nm6 = fmul m2 k0\nm7 = fmul m3 k1\n\
             m8 = fmul m4 m5\nm9 = fmul m6 m7\n\
             p0 = fadd x0 k2\np1 = fadd x1 k3\np2 = fadd x2 k2\np3 = fadd x3 k3\n\
             p4 = fadd p0 k2\np5 = fadd p1 k3\np6 = fadd p2 k2\np7 = fadd p3 k3\n\
             p8 = fadd p4 p5\np9 = fadd p6 p7\n\
             store OUT@0 m8\nstore OUT@1 m9\n\
             store OUT2@0 p8\nstore OUT2@1 p9\n\
             guard call _rare if le on p9 writes OUT2@1\n",
        )
    }

    // TRLC-LINKS: REQ-TC-973
    /// Swing parameters used by the exact-packing-floor unit tests.
    fn floor_test_params() -> Params {
        Params {
            gap: 6,
            stages: 3,
            swing: true,
            ..Params::default()
        }
    }

    // TRLC-LINKS: REQ-TC-973
    /// Add a second load for shared loaded value `x0`, keeping its first reader (`m0`) on the first load.
    fn add_second_load_x0(d: &Desc) -> Desc {
        let x0 = d.vals.iter().position(|n| n == "x0").expect("x0");
        let m0_stmt = d
            .stmts
            .iter()
            .position(|s| crate::spill::reads(s, x0))
            .expect("m0");
        let sp = Spill {
            val: x0,
            direct: vec![m0_stmt],
            remat: false,
            again: true,
            skip: false,
        };
        crate::spill::apply(d, &[sp])
    }

    // TRLC-LINKS: REQ-TC-973
    /// Bus-saturated variant of [`shared_floor_ksd`] where `PM` and `DM` buses have 0 free slots
    /// at `II = 13` (`12` DM + `12` PM + `1` alone guard = `13` bus bound), so no later round can
    /// add a second load or scratch spill at `II = 13` and `sound_compute_floor == 14` is exact.
    fn shared_floor_saturated_ksd() -> String {
        String::from(
            "kernel floor_sat_test\nlanes 1\n\
             region A stream step=4 bus=pm\nregion B stream step=4 bus=dm\n\
             region OUT stream step=2 bus=dm\nregion OUT2 stream step=2 bus=pm\n\
             region FD record bus=dm\nregion FP record bus=pm\n\
             obj FD.f0\nobj FD.f1\nobj FD.f2\nobj FD.f3\nobj FD.f4\nobj FD.f5\n\
             obj FP.f0\nobj FP.f1\nobj FP.f2\nobj FP.f3\nobj FP.f4\nobj FP.f5\n\
             pin k0 r4 1.0\npin k1 r5 1.0\npin k2 r12 1.0\npin k3 r13 1.0\n\
             x0 = load A@0\nx1 = load A@1\nx2 = load A@2\nx3 = load A@3\n\
             y0 = load B@0\ny1 = load B@1\ny2 = load B@2\ny3 = load B@3\n\
             m0 = fmul x0 y0\nm1 = fmul x1 y1\nm2 = fmul x2 y2\nm3 = fmul y3 k0\n\
             m4 = fmul m0 k0\nm5 = fmul m1 k1\nm6 = fmul m2 k0\nm7 = fmul m3 k1\n\
             m8 = fmul m4 m5\nm9 = fmul m6 m7\n\
             p0 = fadd x0 k2\np1 = fadd x1 k3\np2 = fadd x2 k2\np3 = fadd x3 k3\n\
             p4 = fadd p0 k2\np5 = fadd p1 k3\np6 = fadd p2 k2\np7 = fadd p3 k3\n\
             p8 = fadd p4 p5\np9 = fadd p6 p7\n\
             store OUT@0 m8\nstore OUT@1 m9\n\
             store FD.f0 k0\nstore FD.f1 k1\nstore FD.f2 k0\n\
             store FD.f3 k1\nstore FD.f4 k0\nstore FD.f5 k1\n\
             store OUT2@0 p8\nstore OUT2@1 p9\n\
             store FP.f0 k2\nstore FP.f1 k3\nstore FP.f2 k2\n\
             store FP.f3 k3\nstore FP.f4 k2\nstore FP.f5 k3\n\
             guard call _rare if le on p9 writes OUT2@1\n",
        )
    }

    // TRLC-LINKS: REQ-TC-1013
    /// Kernel with 18 shared loaded values `x_k`, each read by one `fmul` and one `fadd`
    /// (18 independent components, more than the old 16-unit exhaustive limit).
    fn many_shared_ksd() -> String {
        let mut t = String::from(
            "kernel many_shared\nlanes 1\nregion A stream step=18 bus=pm\n\
             region B stream step=18 bus=dm\nregion OUT stream step=36 bus=dm\n\
             pin k2 r12 1.0\n",
        );
        for k in 0..18 {
            t += &format!("x{k} = load A@{k}\ny{k} = load B@{k}\n");
            t += &format!("m{k} = fmul x{k} y{k}\np{k} = fadd x{k} k2\n");
            t += &format!("store OUT@{} m{k}\nstore OUT@{} p{k}\n", 2 * k, 2 * k + 1);
        }
        t
    }

    // TRLC-LINKS: REQ-TC-1013
    /// Brute-force `max min(pm, pa)` over all `2^k` half assignments of `shared` (test oracle).
    fn brute_pairs(cx: &Ctx, p: &Params) -> (usize, usize) {
        let (units, base_mask, apart) = orient::init_tables(cx, p);
        let (muls, alus, used_m, used_a) = collect_eligible_mf(cx, (&units, &base_mask, &apart));
        let shared: Vec<usize> = (0..units.len())
            .filter(|&u| used_m[u] && used_a[u])
            .collect();
        let bits = |ops: &[usize]| -> Vec<u32> {
            ops.iter()
                .map(|&o| op_shared_unit_bits(cx, o, (&units, &shared)))
                .collect()
        };
        let (mb, ab) = (bits(&muls), bits(&alus));
        let best = (0..(1u32 << shared.len()))
            .map(|mask| {
                let pm = mb.iter().filter(|&&b| b & mask == 0).count();
                let pa = ab.iter().filter(|&&b| b & !mask == 0).count();
                pm.min(pa)
            })
            .max()
            .unwrap_or(0);
        (best, shared.len())
    }

    // TRLC-LINKS: REQ-TC-1013
    /// With more than 16 shared units, the component DP gives the exact consistent-pair count
    /// (the brute-force oracle's), where the old code fell back to `min(muls, alus)`; the
    /// floor it implies is therefore exact, not the weaker bus/compute bound.
    #[test]
    fn component_pair_floor_exact_beyond_16_shared_units() {
        let d = crate::ksd::parse(&many_shared_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let p = floor_test_params();
        let (oracle, n_shared) = brute_pairs(&cx, &p);
        assert_eq!(n_shared, 18);
        assert_eq!(max_consistent_pairs(&cx, &p), oracle);
        assert_eq!(oracle, 9);
        assert_eq!(exact_compute_floor(&cx, &p), 36 - 9);
    }

    // TRLC-LINKS: REQ-TC-973
    /// Sound bus-budgeted pair floor does NOT prune II 13 on `shared_floor_ksd` (free PM slots
    /// allow splitting `x0` in a later round), while on the bus-saturated variant (`0` free slots
    /// at II 13) it soundly prunes II 13 with 0 rounds and validates II 14.
    #[test]
    fn exact_packing_floor_skips_infeasible_ii_with_zero_rounds() {
        let d = crate::ksd::parse(&shared_floor_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let p = floor_test_params();
        assert_eq!(crate::bound::Bounds::of(&cx, 3).top().ii, 12);
        assert_eq!(exact_compute_floor(&cx, &p), 14);
        assert_eq!(sound_compute_floor(&cx, 13, &p), 12);
        assert!(
            infeasible_reason(&cx, 13, &p).is_none(),
            "sound prune must not skip II 13 when free PM slots allow splitting x0"
        );

        let dsat = crate::ksd::parse(&shared_floor_saturated_ksd()).expect("parse sat");
        let cxs = Ctx::new(&dsat, Model::new(Cpu::Adsp2146x));
        assert_eq!(crate::bound::Bounds::of(&cxs, 3).top().ii, 13);
        assert_eq!(sound_compute_floor(&cxs, 13, &p), 14);
        assert!(infeasible_reason(&cxs, 13, &p).is_some());
        let start = crate::core::Start {
            params: p.clone(),
            log: false,
        };
        let (hit13, ran13) = crate::core::run_at_ii(&cxs, 13, &start).expect("no cap");
        assert!(
            hit13.is_none() && ran13 == 0,
            "saturated II 13 must skip with 0 rounds"
        );
        assert!(infeasible_reason(&cxs, 14, &p).is_none());
        let (hit14, ran14) = crate::core::run_at_ii(&cxs, 14, &start).expect("no cap");
        assert!(
            hit14.is_some() && ran14 >= 1,
            "II 14 at exact floor must not be skipped and must validate"
        );
    }

    // TRLC-LINKS: REQ-TC-973
    /// Splitting shared loaded value `x0` with a second load lowers `exact_compute_floor` from 14
    /// to 13 so II 13 is not pruned and validates.
    #[test]
    fn exact_packing_floor_tracks_second_loads() {
        let d = crate::ksd::parse(&shared_floor_ksd()).expect("parse");
        let d2 = add_second_load_x0(&d);
        let cx2 = Ctx::rewritten(&d2, &d, Model::new(Cpu::Adsp2146x));
        let p = floor_test_params();
        assert_eq!(exact_compute_floor(&cx2, &p), 13);
        assert!(infeasible_reason(&cx2, 13, &p).is_none());
        let start = crate::core::Start {
            params: p,
            log: false,
        };
        let (hit13, ran13) = crate::core::run_at_ii(&cx2, 13, &start).expect("no cap");
        assert!(
            hit13.is_some() && ran13 >= 1,
            "II lowered by a second load must not be skipped and must validate"
        );
    }

    // TRLC-LINKS: REQ-TC-973, REQ-TC-1010
    /// Heuristic `SwingGate` stops an II after `STALE_EXCESS_LIMIT` non-improving `file_excess > 0`
    /// rounds and resets on strict improvement.
    #[test]
    fn swing_gate_stops_stale_file_excess() {
        let d = crate::ksd::parse(&shared_floor_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let mut gate = SwingGate::new();
        for (ex, expect_stop) in [(4, false), (2, false), (2, false), (3, false), (3, true)] {
            assert_eq!(gate.check(&cx, (ex, 0)).is_some(), expect_stop);
        }
    }

    // TRLC-LINKS: REQ-TC-973, REQ-TC-1010
    /// Heuristic `SwingGate` never stops zero-excess rounds and resets `best_excess` on `0` so
    /// post-`Apart` convergence (`13 -> 4 -> 2 -> 0`) is never stopped early.
    #[test]
    fn swing_gate_preserves_zero_excess_and_apart_convergence() {
        let d = crate::ksd::parse(&shared_floor_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let mut gate = SwingGate::new();
        let seq = [1].into_iter().chain([0; 15]).chain([13, 4, 2, 0]);
        for ex in seq {
            assert!(gate.check(&cx, (ex, 0)).is_none());
        }
    }

    // TRLC-LINKS: REQ-TC-1010
    /// Heuristic `SwingGate` never stops an II while `file_excess` or `grp_excess` is still falling.
    #[test]
    fn swing_gate_never_stops_falling_excess() {
        let d = crate::ksd::parse(&shared_floor_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let mut gate = SwingGate::new();
        let falling = [
            (200, 50),
            (150, 40),
            (100, 30),
            (95, 25),
            (93, 20),
            (1, 2),
            (1, 1),
            (1, 0),
        ];
        for pair in falling {
            assert!(gate.check(&cx, pair).is_none());
        }
    }
}
