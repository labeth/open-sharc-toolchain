// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Pre-round sound II feasibility pruning and heuristic per-II register-excess early stop under
//! `KSYN_SWING` (REQ-TC-973): skips IIs below a sound lower bound (the exact consistent-pair
//! compute floor without `R=R` copies, accounting for second loads present in the description,
//! or the sound register-cycle lower bound), and heuristically stops an II early when repair
//! rounds stall on `file_excess > 0` (the stall stop is a heuristic early stop, not a sound bound).

use super::{eval, orient, reload_fix};
use crate::desc::Desc;
use crate::ims::{Carry, Ims};
use crate::ir::{Kind, Unit};
use crate::prep::Ctx;
use crate::rows::{Params, Rows};
use sharc_isa::machine::Hazard;

/// Maximum shared `Mul`/`Alu` register units enumerated exhaustively for the exact pair floor.
const EXACT_SHARED_MAX: usize = 16;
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
/// `Params::swing` (REQ-TC-973). This stall gate is a heuristic early stop, not a sound bound.
pub(crate) struct SwingGate {
    best_excess: usize,
    stale_rounds: usize,
    rounds_over: usize,
}

impl SwingGate {
    // TRLC-LINKS: REQ-TC-973
    /// Initialize a fresh progress gate at the start of an II.
    pub(crate) fn new() -> Self {
        Self {
            best_excess: usize::MAX,
            stale_rounds: 0,
            rounds_over: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-973
    /// Record one `Miss::Registers` round's pre-color `file_excess` and return `Some(reason)`
    /// for a heuristic early stop when `file_excess > 0` stalls. Never stops while `file_excess == 0`.
    pub(crate) fn check(
        &mut self,
        (cx, d, ii): (&Ctx, &Desc, i32),
        file_excess: usize,
    ) -> Option<String> {
        if file_excess == 0 {
            self.best_excess = usize::MAX;
            self.stale_rounds = 0;
            self.rounds_over = 0;
            return None;
        }
        self.rounds_over += 1;
        if file_excess < self.best_excess {
            return self.record_improvement((cx, d, ii), file_excess);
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

    // TRLC-LINKS: REQ-TC-973
    /// Update `best_excess` on strict improvement and stop if huge residual excess is
    /// unreachable even at the last observed drop across all remaining bus-budgeted reload rounds.
    fn record_improvement(
        &mut self,
        (cx, d, ii): (&Ctx, &Desc, i32),
        file_excess: usize,
    ) -> Option<String> {
        let prev = self.best_excess;
        self.best_excess = file_excess;
        self.stale_rounds = 0;
        if self.rounds_over < 3 || prev == usize::MAX {
            return None;
        }
        let file_cap = (16 - cx.pinned.count_ones()) as usize;
        if file_excess <= HUGE_EXCESS_MULT * file_cap {
            return None;
        }
        let drop = prev - file_excess;
        let (fdm, fpm) = reload_fix::bus_slack(cx, d, ii);
        let rem_rounds = ((fdm + fpm).max(0) as usize).div_ceil(2);
        if drop * rem_rounds.max(1) < file_excess {
            return Some(format!(
                "file_excess {file_excess} unreachable in {rem_rounds} reload rounds (last drop {drop})"
            ));
        }
        None
    }
}

// TRLC-LINKS: REQ-TC-973
/// Sound pre-round feasibility check for `Params::swing`: returns `Some(reason)` when `ii`
/// provably cannot yield a valid swing schedule on `cx` under `p` (without `R=R` copies,
/// accounting for all second loads already present in `cx`).
pub(crate) fn infeasible_reason(cx: &Ctx, ii: i32, p: &Params) -> Option<String> {
    let bound = crate::bound::Bounds::of(cx, p.stages);
    let top = bound.top();
    if top.ii > ii {
        return Some(format!("bound {} > II {ii} ({})", top.ii, top.why));
    }
    let floor = exact_compute_floor(cx, p);
    if floor > ii {
        return Some(format!(
            "exact consistent-pair compute floor {floor} > II {ii}"
        ));
    }
    let reg_ii = min_reg_ii(cx, ii);
    if reg_ii > ii {
        return Some(format!("register-cycle lower bound {reg_ii} > II {ii}"));
    }
    None
}

// TRLC-LINKS: REQ-TC-973
/// Exact sound compute-row floor under `Params::swing` without `R=R` copies: counts exact
/// `Rows::template` compute rows minus the exact maximum globally half-consistent `(Mul, Alu)`
/// pairs over `Select`-coalesced value units (accounting for `p.apart`, pins, and any second
/// loads present in `cx`).
pub(crate) fn exact_compute_floor(cx: &Ctx, p: &Params) -> i32 {
    let (base_rows, alu_rows) = compute_row_demands(cx);
    let max_pairs = max_consistent_pairs(cx, p);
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

// TRLC-LINKS: REQ-TC-973
/// Sound upper bound on simultaneously packable `(Mul, Alu)` pairs in `Rows` under `p`: exact
/// over all `2^k` shared-unit half assignments when `shared.len() <= EXACT_SHARED_MAX`, else
/// the trivial `min(|muls|, |alus|)` bound.
fn max_consistent_pairs(cx: &Ctx, p: &Params) -> usize {
    let (units, base_mask, apart) = orient::init_tables(cx, p);
    let (muls, alus, used_m, used_a) = collect_eligible_mf(cx, (&units, &base_mask, &apart));
    let shared: Vec<usize> = (0..units.len())
        .filter(|&u| used_m[u] && used_a[u])
        .collect();
    if shared.is_empty() || shared.len() > EXACT_SHARED_MAX {
        return muls.len().min(alus.len());
    }
    exact_max_pairs(cx, (&muls, &alus), (&units, &shared))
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

// TRLC-LINKS: REQ-TC-973
/// Exact maximum `min(pm, pa)` over all `2^k` half assignments of `shared` register units.
fn exact_max_pairs(
    cx: &Ctx,
    (muls, alus): (&[usize], &[usize]),
    (units, shared): (&[usize], &[usize]),
) -> usize {
    let bits = |ops: &[usize]| -> Vec<u32> {
        ops.iter()
            .map(|&o| op_shared_unit_bits(cx, o, (units, shared)))
            .collect()
    };
    let (mb, ab) = (bits(muls), bits(alus));
    let mut best = 0usize;
    for mask in 0..(1u32 << shared.len()) {
        let pm = mb.iter().filter(|&&b| b & mask == 0).count();
        let pa = ab.iter().filter(|&&b| b & !mask == 0).count();
        best = best.max(pm.min(pa));
    }
    best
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
    let no_spill_room = exact_free_mem_slots(cx, ii) < 2;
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

// TRLC-LINKS: REQ-TC-973
/// Exact post-`split_loads` pre-color `file_excess` of a placed swing `carry` (`None` if missing).
pub(crate) fn carry_file_excess(
    cx: &Ctx,
    (ii, p): (i32, &Params),
    carry: &Option<Carry>,
) -> Option<usize> {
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
    Some(eval::evaluate(&s).file_excess)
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
    /// Exact consistent-pair compute floor prunes II 12..=13 (below floor 14) with 0 rounds and
    /// accepts II 14, which validates through `core::run_at_ii`.
    #[test]
    fn exact_packing_floor_skips_infeasible_ii_with_zero_rounds() {
        let d = crate::ksd::parse(&shared_floor_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let p = floor_test_params();
        assert_eq!(crate::bound::Bounds::of(&cx, 3).top().ii, 12);
        assert_eq!(exact_compute_floor(&cx, &p), 14);
        let start = crate::core::Start {
            params: p.clone(),
            log: false,
        };
        for ii in [12, 13] {
            assert!(infeasible_reason(&cx, ii, &p).is_some());
            let (hit, ran) = crate::core::run_at_ii(&cx, ii, &start).expect("no cap");
            assert!(hit.is_none() && ran == 0, "II {ii} must skip with 0 rounds");
        }
        assert!(infeasible_reason(&cx, 14, &p).is_none());
        let (hit14, ran14) = crate::core::run_at_ii(&cx, 14, &start).expect("no cap");
        assert!(
            hit14.is_some() && ran14 >= 1,
            "II at exact floor must not be skipped and must validate"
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

    // TRLC-LINKS: REQ-TC-973
    /// Heuristic `SwingGate` stops an II after `STALE_EXCESS_LIMIT` non-improving `file_excess > 0`
    /// rounds and resets on strict improvement.
    #[test]
    fn swing_gate_stops_stale_file_excess() {
        let d = crate::ksd::parse(&shared_floor_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let mut gate = SwingGate::new();
        for (ex, expect_stop) in [(4, false), (2, false), (2, false), (3, false), (3, true)] {
            assert_eq!(gate.check((&cx, &d, 10), ex).is_some(), expect_stop);
        }
    }

    // TRLC-LINKS: REQ-TC-973
    /// Heuristic `SwingGate` never stops zero-excess rounds and resets `best_excess` on `0` so
    /// post-`Apart` convergence (`13 -> 4 -> 2 -> 0`) is never stopped early.
    #[test]
    fn swing_gate_preserves_zero_excess_and_apart_convergence() {
        let d = crate::ksd::parse(&shared_floor_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let mut gate = SwingGate::new();
        let seq = [1].into_iter().chain([0; 15]).chain([13, 4, 2, 0]);
        for ex in seq {
            assert!(gate.check((&cx, &d, 10), ex).is_none());
        }
    }
}
