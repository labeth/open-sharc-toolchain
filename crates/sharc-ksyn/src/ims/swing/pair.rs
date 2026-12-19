// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Pre-matched composite `(Mul, Alu)` pair-unit placement under `KSYN_SWING`
//! (REQ-TC-911, REQ-TC-970, REQ-TC-971, REQ-TC-972): matches compatible `optMF` ops
//! cone-locally via [`super::pair_match`], places contracted supernodes in min-live order
//! with incremental MaxLive row scoring via [`super::pair_live`], resolves leftovers with
//! composite IMS eviction, tightens load waits, and unpacks conflicting pairs deterministically.

use std::collections::BTreeSet;

use super::order::OrderKind;
use super::orient;
use super::pair_live::{
    build_super_dag, is_any_load, place_loads_tight, supernode_bwd_order, tighten_load_waits,
    LiveTracker, PartnerMap, SuperDag,
};
use super::pair_match::{compute_pair_bounds, edge_lat_eff, match_units, PairUnit};
use super::wave;
use crate::desc::Opc;
use crate::ims::{Ims, GUARD_COST, HAZARD_COST, NARROW_COST, REVISIT_COST};
use crate::ir::{fixed_operand, Kind, Unit};
use crate::rows::Rows;
use sharc_isa::machine::Hazard;

/// Composite IMS eviction budget multiplier per op (bounded deterministic effort).
const PAIR_BUDGET: usize = 15;

/// Placement strategy for pre-matched composite pair units (`REQ-TC-970`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PlaceMode {
    /// Forward min-live supernode order with pure-leaf deferral and immediate stores.
    FwdCone,
    /// Backward min-live supernode order from guard/sinks, followed by tight stores/loads.
    BwdCone,
    /// Forward ascending-`lst` compute wave with high-slack pair matching for tight targets.
    LstWave,
}

/// Composite unit scheduler wrapping `Ims` with atomic `(Mul, Alu)` pair bindings and
/// live-register-pressure feedback (`REQ-TC-971`).
struct PairSched<'i, 'c, 'a> {
    s: &'i mut Ims<'c, 'a>,
    partner: Vec<Option<(usize, i32)>>,
    leader: Vec<bool>,
    est: Vec<i32>,
    lst: Vec<i32>,
    evicted: Vec<u32>,
    rank: Vec<usize>,
    live: LiveTracker,
    budget: usize,
    stuck: Option<usize>,
    /// Per edge, its effective latency less its distance in instructions (`edge_lat_eff(e) -
    /// e.dist * ii`), when the `MulOperandsFresh` clear distance raises some (else empty).
    eff_w: Vec<i32>,
}

/// Outcome of one composite pair-unit scheduling attempt.
enum AttemptRes {
    Placed,
    Retry(Option<usize>),
    Abort,
}

/// Incremental live-pressure key for choosing a supernode's row.
type LiveRowKey = (u32, u32, i32, i32, i32);

/// The pair matchings of one portfolio by order, anchor and slack mode (REQ-TC-1064): the
/// matching depends on the fresh schedule of the anchor, the order and the slack mode, not on
/// the placement mode, so candidates that differ only in it share one.
pub(crate) type Matched = Vec<((OrderKind, Option<i32>, bool), Vec<PairUnit>)>;

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-970, REQ-TC-1064
/// Schedule `s` (fresh at `anchor`, ordered by `kind`) using cone-local composite `(Mul, Alu)`
/// pair units derived from `opt_pref` (matched once per `memo` entry), with MaxLive-guided
/// placement and bounded deterministic pair-unpack repair.
pub(crate) fn run(
    s: &mut Ims,
    (opt_pref, mode, high_slack): (&[u16], PlaceMode, bool),
    (cone_order, (kind, anchor), memo): (&[usize], (OrderKind, Option<i32>), &mut Matched),
) -> bool {
    let cone_rank = wave::build_cone_rank(&s.rows, cone_order);
    let mut pairs = matched(
        s,
        (opt_pref, &cone_rank, high_slack),
        ((kind, anchor, high_slack), memo),
    );
    if pairs.is_empty() {
        return false;
    }
    let max_unpack = if mode == PlaceMode::BwdCone {
        0
    } else {
        unpack_limit(s, opt_pref)
    };
    for attempt in 0..=max_unpack {
        match run_pair_attempt(s, &pairs, (&cone_rank, mode)) {
            AttemptRes::Placed => {
                tighten_load_waits(s);
                return wave::finish_schedule(s);
            }
            AttemptRes::Retry(victim) if attempt < max_unpack && unpack_one(&mut pairs, victim) => {
            }
            _ => return false,
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-1064
/// The pair matching of `s` (fresh at the key's anchor, ordered by its order) from `memo`, or
/// matched now and kept there.
fn matched(
    s: &Ims,
    (opt_pref, cone_rank, high_slack): (&[u16], &[usize], bool),
    (key, memo): ((OrderKind, Option<i32>, bool), &mut Matched),
) -> Vec<PairUnit> {
    if let Some(e) = memo.iter().find(|e| e.0 == key) {
        return e.1.clone();
    }
    let got = match_units(s, (opt_pref, cone_rank, high_slack));
    memo.push((key, got.clone()));
    got
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-970
/// Clear rows, place anchor, tighten pair bounds, and run one composite placement attempt.
fn run_pair_attempt(
    s: &mut Ims,
    pairs: &[PairUnit],
    (cone_rank, mode): (&[usize], PlaceMode),
) -> AttemptRes {
    clear_rows(&mut s.rows);
    if !wave::place_anchor(s) {
        return AttemptRes::Abort;
    }
    let Some((est, lst)) = compute_pair_bounds(s, pairs) else {
        return AttemptRes::Abort;
    };
    let (ok, victim) = run_one_attempt(s, (pairs, &est, &lst), (cone_rank, mode));
    if ok {
        AttemptRes::Placed
    } else {
        AttemptRes::Retry(victim)
    }
}

// TRLC-LINKS: REQ-TC-970
/// Deterministic upper bound on pair-unpack retries scaled by compute slack.
fn unpack_limit(s: &Ims, opt_pref: &[u16]) -> usize {
    let slack = orient::pack_slack(s.rows.cx, s.rows.ii, opt_pref).max(0) as usize;
    slack.clamp(1, 2)
}

// TRLC-LINKS: REQ-TC-911
/// Clear all placed nodes from `r` before a retry attempt.
fn clear_rows(r: &mut Rows) {
    for o in 0..r.cx.g.ops.len() {
        if r.t[o].is_some() {
            r.take(o);
        }
    }
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-970, REQ-TC-971
/// Execute one lifetime-aware supernode placement + composite IMS eviction attempt; returns
/// `(ok, victim)` where `victim` is a deterministic pair index to unpack on failure.
fn run_one_attempt(
    s: &mut Ims,
    (pairs, est, lst): (&[PairUnit], &[i32], &[i32]),
    (cone_rank, mode): (&[usize], PlaceMode),
) -> (bool, Option<usize>) {
    let mut ps = PairSched::new(s, pairs, (est.to_vec(), lst.to_vec()));
    ps.place_initial(cone_rank, mode);
    let ok = ps.iterate();
    if ok && ps.all_placed() && ps.s.edges_hold() {
        return (true, None);
    }
    let victim = ps.pick_unpack(pairs);
    (false, victim)
}

// TRLC-LINKS: REQ-TC-911
/// Remove pair index `victim` from `pairs` if present.
fn unpack_one(pairs: &mut Vec<PairUnit>, victim: Option<usize>) -> bool {
    let Some(idx) = victim.filter(|&i| i < pairs.len()) else {
        return false;
    };
    pairs.swap_remove(idx);
    true
}

impl<'i, 'c, 'a> PairSched<'i, 'c, 'a> {
    // TRLC-LINKS: REQ-TC-911, REQ-TC-971
    /// Build a composite unit scheduler over `s` with active `pairs`, tight `(est, lst)`,
    /// and an incremental cyclic [`LiveTracker`].
    fn new(s: &'i mut Ims<'c, 'a>, pairs: &[PairUnit], (est, lst): (Vec<i32>, Vec<i32>)) -> Self {
        let n = s.rows.cx.g.ops.len();
        let mut partner = vec![None; n];
        let mut leader: Vec<bool> = (0..n).map(|o| s.rows.is_node(o)).collect();
        for p in pairs {
            partner[p.mul] = Some((p.alu, p.offset));
            partner[p.alu] = Some((p.mul, -p.offset));
            leader[p.alu] = false;
        }
        let rank = build_unit_ranks(s, (&leader, &partner), (&est, &lst));
        let live = LiveTracker::new(s);
        let fresh = s.rows.cx.m.clear_dist(Hazard::MulOperandsFresh) > s.rows.cx.m.result_lat();
        let eff_w = if fresh {
            (0..s.edges.len())
                .map(|ei| edge_lat_eff(s, ei) - s.edges[ei].dist as i32 * s.rows.ii)
                .collect()
        } else {
            Vec::new()
        };
        Self {
            s,
            partner,
            leader,
            est,
            lst,
            evicted: vec![0; n],
            rank,
            live,
            budget: 0,
            stuck: None,
            eff_w,
        }
    }

    // TRLC-LINKS: REQ-TC-911
    /// Canonical leader unit index for any op `o` (flag folded into guard, follower into Mul).
    fn leader_of(&self, o: usize) -> usize {
        let node = self.s.rows.node_of(o).0;
        if self.leader[node] {
            return node;
        }
        self.partner[node].map_or(node, |p| p.0)
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-970
    /// Tight dynamic `[lo, hi]` window for leader unit `u` across both ops if paired,
    /// incorporating SHARC+ `MulOperandsFresh` squaring clear distance.
    fn unit_window(&self, u: usize) -> (i32, i32) {
        let (lo, hi) = self.op_window_eff(u);
        let (mut lo, mut hi) = (lo.max(self.est[u]), hi.min(self.lst[u]));
        if let Some((a, off)) = self.partner[u] {
            let (la, ha) = self.op_window_eff(a);
            lo = lo.max(la - off).max(self.est[a] - off);
            hi = hi.min(ha - off).min(self.lst[a] - off);
        }
        (lo, hi)
    }

    // TRLC-LINKS: REQ-TC-970, REQ-TC-1302
    /// Dynamic `[lo, hi]` window of node `o` using `edge_lat_eff` (`MulOperandsFresh` safe):
    /// [`Ims::window`] with each edge's effective latency, which is never below its latency,
    /// read once per scheduler (`eff_w`).
    fn op_window_eff(&self, o: usize) -> (i32, i32) {
        if self.eff_w.is_empty() {
            return self.s.window(o);
        }
        let (s, t) = (&*self.s, &self.s.rows.t);
        let lo = s.ins[o]
            .iter()
            .filter_map(|&ei| Some(t[s.edges[ei].from]? + self.eff_w[ei]))
            .fold(s.est[o], i32::max);
        let hi = s.outs[o]
            .iter()
            .filter_map(|&ei| Some(t[s.edges[ei].to]? - self.eff_w[ei]))
            .fold(s.lst[o], i32::min);
        (lo, hi)
    }

    // TRLC-LINKS: REQ-TC-911
    /// Whether leader unit `u` fits atomically at `t` (fast O(1) compute-empty check first;
    /// global pair consistency was already verified during `match_units`).
    fn unit_fits(&self, u: usize, t: i32) -> bool {
        let Some((a, off)) = self.partner[u] else {
            return self.s.rows.fits(u, t);
        };
        self.paired_slot_fits((u, a, off), t)
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-970
    /// Whether paired `(u, a)` at `(t, t + off)` fits on row `t` without hazards.
    fn paired_slot_fits(&self, (u, a, off): (usize, usize, i32), t: i32) -> bool {
        let ta = t + off;
        if ta < 0 || ta > self.s.limit() {
            return false;
        }
        let r = &self.s.rows;
        if !pair_row_open(r, t) || !r.fits(u, t) || !r.fits(a, ta) {
            return false;
        }
        off != 0 || pair_fresh_ok(r, (u, a), t)
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-971
    /// Atomically place leader unit `u` at `t` and sync [`LiveTracker`].
    fn unit_put(&mut self, u: usize, t: i32) -> bool {
        let partner = self.partner[u];
        let ok = match partner {
            None => self.s.rows.put(u, t),
            Some((a, off)) => self.put_paired(u, (a, t, t + off)),
        };
        if ok {
            self.live.sync_unit(self.s, u, partner);
        }
        ok
    }

    // TRLC-LINKS: REQ-TC-911
    /// Atomically place paired `(u, a)` at `(t, ta)`, rolling back `u` if `a` fails.
    fn put_paired(&mut self, u: usize, (a, t, ta): (usize, i32, i32)) -> bool {
        if ta < 0 || ta > self.s.limit() || !self.s.rows.put(u, t) {
            return false;
        }
        if self.s.rows.put(a, ta) {
            return true;
        }
        self.s.rows.take(u);
        false
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-971
    /// Atomically remove leader unit `u` (and paired follower) from `Rows` and sync live counts.
    fn unit_take(&mut self, u: usize) {
        let partner = self.partner[u];
        self.s.rows.take(u);
        if let Some((a, _)) = partner {
            self.s.rows.take(a);
        }
        self.live.sync_unit(self.s, u, partner);
    }

    // TRLC-LINKS: REQ-TC-970
    /// Starting row for forward cone placement: aligned with guarded window when anchored,
    /// backing up if any compute op's `lst` would otherwise be missed on 2-cycle targets.
    fn wave_start(&self) -> i32 {
        let ii = self.s.rows.ii;
        let base = match self.s.anchor {
            Some(tg) => (tg - ii + 1).max(0),
            None => ii / 2,
        };
        let (min_est, min_lst) = self.compute_bound_extremes();
        base.min(min_lst - 8).max(min_est).max(0)
    }

    // TRLC-LINKS: REQ-TC-970
    /// Minimum `(est, lst)` across all compute leader units (defaults to `(0, limit)`).
    fn compute_bound_extremes(&self) -> (i32, i32) {
        let mut min_est = i32::MAX;
        let mut min_lst = i32::MAX;
        for u in 0..self.leader.len() {
            if self.leader[u] && self.is_compute_unit(u) {
                min_est = min_est.min(self.est[u]);
                min_lst = min_lst.min(self.lst[u]);
            }
        }
        if min_est > min_lst {
            (0, self.s.limit())
        } else {
            (min_est, min_lst)
        }
    }

    // TRLC-LINKS: REQ-TC-970, REQ-TC-971
    /// Lifetime-aware initial placement in forward or backward contracted supernode order,
    /// followed by tight just-in-time load placement.
    fn place_initial(&mut self, cone_rank: &[usize], mode: PlaceMode) {
        let dag = build_super_dag(self.s, (&self.leader, &self.partner));
        match mode {
            PlaceMode::FwdCone => self.place_cycle_wave(&dag, (cone_rank, true)),
            PlaceMode::BwdCone => self.place_super_bwd(&dag, cone_rank),
            PlaceMode::LstWave => self.place_cycle_wave(&dag, (cone_rank, false)),
        }
        place_loads_tight(self.s, (&self.est, &self.lst), &mut self.live);
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-970
    /// Dense cycle-by-cycle compute-first wave (zero inter-compute gaps): places one ready
    /// compute supernode per cycle (`live_mode = true` minimizes live pressure + defers pure
    /// leaves; `false` orders by ascending `lst`), then drains stores and unanchored guard.
    fn place_cycle_wave(&mut self, dag: &SuperDag, (cone_rank, live_mode): (&[usize], bool)) {
        self.place_compute_cycles(dag, (cone_rank, live_mode));
        self.place_stores_and_guard(dag);
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-970
    /// Phase 1: sweep `t = wave_start..=limit` placing ready compute supernodes densely.
    fn place_compute_cycles(&mut self, dag: &SuperDag, (cone_rank, live_mode): (&[usize], bool)) {
        let mut left: Vec<usize> = dag
            .nodes
            .iter()
            .copied()
            .filter(|&u| self.is_compute_unit(u) && self.s.rows.t[u].is_none())
            .collect();
        for t in self.wave_start()..=self.s.limit() {
            if left.is_empty() {
                break;
            }
            let ready = self.ready_compute_at(dag, &left, (t, cone_rank, live_mode));
            self.place_ready_at(t, &ready, &mut left);
        }
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-970
    /// Whether leader unit `u` is a compute/select/gather op (neither load, via-load, store, nor guard).
    fn is_compute_unit(&self, u: usize) -> bool {
        let r = &self.s.rows;
        !is_any_load(r, u)
            && !matches!(r.cx.g.ops[u].kind, Kind::Store { .. })
            && r.cx.unit(u) != Unit::Call
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-970
    /// Ready compute leader units eligible at cycle `t`, sorted by live delta or `lst`.
    fn ready_compute_at(
        &self,
        dag: &SuperDag,
        left: &[usize],
        (t, cone_rank, live_mode): (i32, &[usize], bool),
    ) -> Vec<usize> {
        let mut ready: Vec<(bool, i32, usize, i32, usize)> = left
            .iter()
            .copied()
            .filter(|&u| {
                dag.preds[u]
                    .iter()
                    .all(|&p| !self.is_compute_unit(p) || self.s.rows.t[p].is_some())
            })
            .filter_map(|u| self.cycle_ready_key(dag, u, (t, cone_rank, live_mode)))
            .collect();
        ready.sort_unstable();
        ready.into_iter().map(|x| x.4).collect()
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-970
    /// Sort key for a ready compute leader `u` at cycle `t`: in `live_mode`, protects urgent
    /// slack first, then follows cone-local min-live rank (`max` partner rank) while deferring
    /// pure compute leaves (`preds.is_empty()`).
    fn cycle_ready_key(
        &self,
        dag: &SuperDag,
        u: usize,
        (t, cone_rank, live_mode): (i32, &[usize], bool),
    ) -> Option<(bool, i32, usize, i32, usize)> {
        let (lo, hi) = self.unit_window(u);
        if t < lo || t > hi {
            return None;
        }
        if !live_mode {
            return Some((false, hi, 0, self.lst[u], u));
        }
        let margin = if self.s.rows.cx.m.result_lat() > 1 {
            10
        } else {
            4
        };
        let urgent = hi - t <= margin;
        let cr = self.partner[u].map_or(cone_rank[u], |(a, _)| cone_rank[u].max(cone_rank[a]));
        let is_leaf = dag.preds[u].is_empty();
        if urgent {
            return Some((false, hi - t - 10_000, cr, self.lst[u], u));
        }
        Some((is_leaf, cr as i32, 0, self.lst[u], u))
    }

    // TRLC-LINKS: REQ-TC-911
    /// Place all fitting leaders in `ready` on cycle `t` and remove placed entries from `left`.
    fn place_ready_at(&mut self, t: i32, ready: &[usize], left: &mut Vec<usize>) {
        let mut took = Vec::new();
        for &u in ready {
            if self.unit_put(u, t) {
                took.push(u);
            }
        }
        if !took.is_empty() {
            left.retain(|x| !took.contains(x));
        }
    }

    // TRLC-LINKS: REQ-TC-911
    /// Phase 2: place remaining stores and unanchored guard forward as soon as compute finishes.
    fn place_stores_and_guard(&mut self, dag: &SuperDag) {
        let mut left: Vec<usize> = dag
            .nodes
            .iter()
            .copied()
            .filter(|&u| self.s.rows.t[u].is_none())
            .collect();
        for t in self.wave_start()..=self.s.limit() {
            if left.is_empty() {
                break;
            }
            let mut ready: Vec<(u8, i32, usize)> = left
                .iter()
                .copied()
                .filter(|&u| dag.preds[u].iter().all(|&p| self.s.rows.t[p].is_some()))
                .filter_map(|u| {
                    let (lo, hi) = self.unit_window(u);
                    let is_call = u8::from(self.s.rows.cx.unit(u) == Unit::Call);
                    (t >= lo && t <= hi).then_some((is_call, self.lst[u], u))
                })
                .collect();
            ready.sort_unstable();
            let ops: Vec<usize> = ready.into_iter().map(|x| x.2).collect();
            self.place_ready_at(t, &ops, &mut left);
        }
    }

    // TRLC-LINKS: REQ-TC-970, REQ-TC-971
    /// Place compute supernodes in backward min-live cone order, then hoist stores tightly.
    fn place_super_bwd(&mut self, dag: &SuperDag, cone_rank: &[usize]) {
        let ord = supernode_bwd_order(self.s, dag, cone_rank);
        let mut cursor = self.s.anchor.unwrap_or_else(|| self.s.limit() - 2);
        for u in ord {
            if self.s.rows.t[u].is_some() {
                continue;
            }
            if let Some(t) = self.place_one_supernode(u, dag, (cursor, true)) {
                cursor = t;
            }
        }
        self.place_stores_tight(dag);
    }

    // TRLC-LINKS: REQ-TC-970
    /// Place unplaced stores immediately after their producers (earliest fitting row in `[lo, hi]`).
    fn place_stores_tight(&mut self, dag: &SuperDag) {
        let mut stores: Vec<usize> = dag
            .nodes
            .iter()
            .copied()
            .filter(|&u| {
                self.s.rows.t[u].is_none()
                    && matches!(self.s.rows.cx.g.ops[u].kind, Kind::Store { .. })
            })
            .collect();
        stores.sort_by_key(|&u| (self.unit_window(u).0, u));
        for u in stores {
            self.try_place_store_tight(u);
        }
    }

    // TRLC-LINKS: REQ-TC-970
    /// Place single unplaced store `u` at its earliest live-minimal fitting row.
    fn try_place_store_tight(&mut self, u: usize) {
        let (lo, hi) = self.unit_window(u);
        if let Some(t) = (lo <= hi)
            .then(|| self.pick_best_live_row(u, (lo, hi), (lo, false)))
            .flatten()
        {
            self.unit_put(u, t);
        }
    }

    // TRLC-LINKS: REQ-TC-970, REQ-TC-971
    /// Place supernode `u` on the fitting row in `[lo, hi]` minimizing `(over_cap, at_cap,
    /// added_live_cycles, dist_from_anchor)`, anchored to placed preds/succs or siblings.
    fn place_one_supernode(
        &mut self,
        u: usize,
        dag: &SuperDag,
        (cursor, prefer_late): (i32, bool),
    ) -> Option<i32> {
        let (lo, hi) = self.unit_window(u);
        if lo > hi {
            return None;
        }
        let anchor_t = self.supernode_anchor(u, dag, (lo, hi, cursor, prefer_late));
        let t = self.pick_best_live_row(u, (lo, hi), (anchor_t, prefer_late))?;
        self.unit_put(u, t).then_some(t)
    }

    // TRLC-LINKS: REQ-TC-970
    /// Ideal anchor cycle for supernode `u`: `lo` when only preds placed, `hi` when only succs
    /// placed, or nearest placed sibling/cursor when seeding a cone or leaf op.
    fn supernode_anchor(
        &self,
        u: usize,
        dag: &SuperDag,
        (lo, hi, cursor, prefer_late): (i32, i32, i32, bool),
    ) -> i32 {
        let has_pred = dag.preds[u].iter().any(|&p| self.s.rows.t[p].is_some());
        let has_succ = dag.succs[u].iter().any(|&w| self.s.rows.t[w].is_some());
        match (has_pred, has_succ) {
            (true, false) => lo,
            (false, true) => hi,
            (true, true) => {
                if prefer_late {
                    hi
                } else {
                    lo
                }
            }
            (false, false) => self
                .sibling_anchor(u, dag)
                .unwrap_or_else(|| cursor.min(hi - ((hi - lo) / 4).min(8)))
                .clamp(lo, hi),
        }
    }

    // TRLC-LINKS: REQ-TC-970
    /// Time of an already-placed sibling (another pred of `u`'s consumer, or another reader of
    /// `u`'s loaded operands) so pure leaves land adjacent to their consumer's cone.
    fn sibling_anchor(&self, u: usize, dag: &SuperDag) -> Option<i32> {
        self.sibling_pred_anchor(u, dag)
            .or_else(|| self.sibling_use_anchor(u, dag))
    }

    // TRLC-LINKS: REQ-TC-970
    /// Latest placed time among co-predecessors of `u`'s consumers in `dag`.
    fn sibling_pred_anchor(&self, u: usize, dag: &SuperDag) -> Option<i32> {
        dag.succs[u]
            .iter()
            .flat_map(|&w| dag.preds[w].iter().copied())
            .filter(|&p| p != u)
            .filter_map(|p| self.s.rows.t[p])
            .max()
    }

    // TRLC-LINKS: REQ-TC-970
    /// Latest placed time among peer leaders reading any source operand of `u`.
    fn sibling_use_anchor(&self, u: usize, dag: &SuperDag) -> Option<i32> {
        let cx = self.s.rows.cx;
        dag.srcs[u]
            .iter()
            .flat_map(|&v| cx.g.uses[v].iter().map(|&(r, _)| self.leader_of(r)))
            .filter(|&l| l != u)
            .filter_map(|l| self.s.rows.t[l])
            .max()
    }

    // TRLC-LINKS: REQ-TC-971
    /// Best fitting row for `u` in `lo..=hi` minimizing incremental `(over_cap, at_cap,
    /// added_live_cycles, dist_from_anchor)` over up to `ii` rows nearest `anchor_t`.
    fn pick_best_live_row(
        &self,
        u: usize,
        (lo, hi): (i32, i32),
        (anchor_t, prefer_late): (i32, bool),
    ) -> Option<i32> {
        let rows = scan_rows_around((lo, hi), anchor_t, (self.s.rows.ii as usize).min(16));
        let mut best: Option<(LiveRowKey, i32)> = None;
        for t in rows {
            let Some(key) = self.live_row_key(u, t, (anchor_t, prefer_late)) else {
                continue;
            };
            if best.is_none_or(|(bk, _)| key < bk) {
                best = Some((key, t));
            }
            if is_ideal_live_row(key) {
                break;
            }
        }
        best.map(|(_, t)| t)
    }

    // TRLC-LINKS: REQ-TC-971
    /// Incremental live-pressure key for leader `u` at fitting row `t` (`None` if not fitting).
    fn live_row_key(
        &self,
        u: usize,
        t: i32,
        (anchor_t, prefer_late): (i32, bool),
    ) -> Option<(u32, u32, i32, i32, i32)> {
        if !self.unit_fits(u, t) {
            return None;
        }
        let (over, tight, added) = self.live.score_unit(self.s, (u, self.partner[u], t));
        let tie = if prefer_late { -t } else { t };
        Some((over, tight, added, (t - anchor_t).abs(), tie))
    }

    // TRLC-LINKS: REQ-TC-911
    /// Composite IMS eviction over all leader units left unplaced by initial placement.
    fn iterate(&mut self) -> bool {
        let n = self.s.rows.cx.g.ops.len();
        let mut queue: BTreeSet<(usize, usize)> = (0..n)
            .filter(|&u| self.leader[u] && self.s.rows.t[u].is_none())
            .map(|u| (self.rank[u], u))
            .collect();
        self.budget = PAIR_BUDGET * n + 200;
        while let Some((_, u)) = queue.pop_first() {
            self.budget -= 1;
            if !self.step(u, &mut queue) {
                self.stuck = Some(u);
                return false;
            }
        }
        self.s.edges_hold()
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-971
    /// Place one unplaced leader unit `u`, choosing a register-pressure-minimal free row or
    /// evicting blockers atomically as leader units.
    fn step(&mut self, u: usize, queue: &mut BTreeSet<(usize, usize)>) -> bool {
        let (lo, hi) = self.unit_window(u);
        let top = self.lst[u].min(lo + self.s.rows.ii - 1);
        let hi = hi.min(top);
        let back = self.partner[u].is_none() && self.s.read_placed(u);
        let free = self.unit_free_row(u, (lo, hi, top), back);
        let force_lo = self.forced_lower(u, (lo, top));
        let t = free.unwrap_or_else(|| self.unit_forced(u, (force_lo, lo, top)));
        if free.is_none() && self.try_delay_fallback((u, t, back), (lo, hi), queue) {
            return true;
        }
        if self.budget == 0 || t > self.lst[u] {
            self.give_up(u, t, queue);
            return false;
        }
        self.commit_step(u, (t, free.is_some()), queue);
        true
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-971
    /// Lower bound of forced eviction search: opens backward only when the window is empty,
    /// every row hits an immovable guard, or `u` is caught in a narrow revisit ping-pong.
    fn forced_lower(&self, u: usize, (lo, top): (i32, i32)) -> i32 {
        let empty = lo > top;
        let revisit = self.evicted[u] >= 2 && top - lo < 2;
        let guard_wall = !empty && (lo..=top).all(|t| self.unit_cost(u, t) >= GUARD_COST);
        if !(empty || revisit || guard_wall) {
            return lo;
        }
        let span = if self.evicted[u] < 4 {
            12.min(self.s.rows.ii - 1)
        } else {
            self.s.rows.ii - 1
        };
        let back_lim = top.min(lo) - span;
        self.est[u].max(back_lim).min(top)
    }

    // TRLC-LINKS: REQ-TC-911
    /// Delay a load's readers only when forced eviction hits a hazard/guard ceiling.
    fn try_delay_fallback(
        &mut self,
        (u, t, back): (usize, i32, bool),
        (lo, hi): (i32, i32),
        queue: &mut BTreeSet<(usize, usize)>,
    ) -> bool {
        back && self.unit_cost(u, t) >= HAZARD_COST && self.delayed(u, (lo, hi), queue)
    }

    // TRLC-LINKS: REQ-TC-911
    /// Clear blockers (if forced or dynamic check failed), place leader `u` at `t`, and re-queue
    /// any broken neighbors.
    fn commit_step(
        &mut self,
        u: usize,
        (t, is_free): (i32, bool),
        queue: &mut BTreeSet<(usize, usize)>,
    ) {
        if is_free && self.unit_put(u, t) {
            self.unit_evict_late(u, queue);
            return;
        }
        if self.unit_clear(u, t, queue) && self.unit_put(u, t) {
            self.unit_evict_late(u, queue);
            return;
        }
        queue.insert((self.rank[u], u));
    }

    // TRLC-LINKS: REQ-TC-911
    /// Bounded load reader delay without pumping on inverted (`lo > hi`) or reach-capped windows.
    fn delayed(
        &mut self,
        o: usize,
        (lo, hi): (i32, i32),
        queue: &mut BTreeSet<(usize, usize)>,
    ) -> bool {
        if lo > hi || (lo..=hi).any(|t| self.s.rows.fits(o, t)) {
            return false;
        }
        let moved = self.delay_unit_readers(o, queue);
        if moved {
            queue.insert((self.rank[o], o));
        }
        moved
    }

    // TRLC-LINKS: REQ-TC-911
    /// Delay placed leader readers of load `o` by 1 cycle while within their reach-safe cap.
    fn delay_unit_readers(&mut self, o: usize, queue: &mut BTreeSet<(usize, usize)>) -> bool {
        let g = &self.s.rows.cx.g;
        let leaders: Vec<usize> = g.uses[g.ops[o].dsts[0]]
            .iter()
            .map(|u| self.leader_of(u.0))
            .collect();
        let mut any = false;
        for u in leaders {
            let cap = self.unit_delay_cap(u);
            if let Some(t) = self.s.rows.t[u].filter(|&t| t < cap) {
                self.unit_take(u);
                self.est[u] = self.est[u].max(t + 1);
                queue.insert((self.rank[u], u));
                any = true;
            }
        }
        any
    }

    // TRLC-LINKS: REQ-TC-911
    /// Reach-safe delay ceiling for leader `u` (never pushes past any placed producer's reach edge).
    fn unit_delay_cap(&self, u: usize) -> i32 {
        let mut cap = self.lst[u].min(self.s.delay_cap(u));
        if let Some((a, off)) = self.partner[u] {
            cap = cap.min(self.s.delay_cap(a) - off);
        }
        cap
    }

    // TRLC-LINKS: REQ-TC-911
    /// Earliest (or latest for loads) fitting row for leader `u` in `lo..=hi` (or `lo..=top`).
    fn unit_free_row(&self, u: usize, (lo, hi, top): (i32, i32, i32), back: bool) -> Option<i32> {
        if self.partner[u].is_none() && !back {
            if let Some(t) = wave::partner_fit(&self.s.rows, u, (lo, hi, top)) {
                return Some(t);
            }
        }
        if back {
            return (lo..=hi).rev().find(|&t| self.unit_fits(u, t));
        }
        (lo..=top).find(|&t| self.unit_fits(u, t))
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-971
    /// Lowest eviction-cost row in `force_lo..=top` for leader `u`, breaking backward ties
    /// closest to `lo` so predecessor nudges stay local instead of jumping across stages.
    fn unit_forced(&self, u: usize, (force_lo, lo, top): (i32, i32, i32)) -> i32 {
        (force_lo..=top.max(force_lo))
            .min_by_key(|&t| (self.unit_cost(u, t), (lo - t).max(0), t))
            .unwrap_or(force_lo)
    }

    // TRLC-LINKS: REQ-TC-911
    /// Total eviction cost of placing leader unit `u` at `t` (blockers + broken edges).
    fn unit_cost(&self, u: usize, t: i32) -> u32 {
        let bs = self.unit_blockers(u, t);
        let rows = if !bs.is_empty() {
            bs.iter().map(|&x| self.unit_evict_cost(x)).sum()
        } else if self.unit_fits(u, t) {
            0
        } else {
            HAZARD_COST
        };
        let edges: u32 = self
            .unit_broken_at(u, t)
            .iter()
            .map(|&x| self.unit_evict_cost(x))
            .sum();
        rows + edges
    }

    // TRLC-LINKS: REQ-TC-911
    /// Deduplicated leader units blocking `u` at `t` (fast slot lookup for paired units).
    fn unit_blockers(&self, u: usize, t: i32) -> Vec<usize> {
        let mut out: Vec<usize> = if self.partner[u].is_some() {
            let sl = self.s.rows.mrt.at(t);
            let quiet = (sl.no_alu || sl.no_comp)
                .then(|| self.s.rows.flag.map(|f| f.1))
                .flatten();
            [sl.mul, sl.alu, sl.call, sl.cond, quiet]
                .into_iter()
                .flatten()
                .map(|x| self.leader_of(x))
                .collect()
        } else {
            self.s
                .rows
                .blockers(u, t)
                .into_iter()
                .map(|x| self.leader_of(x))
                .collect()
        };
        out.sort_unstable();
        out.dedup();
        out.retain(|&x| x != u);
        if out.is_empty() && !self.unit_fits(u, t) {
            self.push_hazard_blockers(u, t, &mut out);
        }
        out
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-970
    /// Append neighboring compute leaders causing an `FmulToFixed` or `MulOperandsFresh` stall.
    fn push_hazard_blockers(&self, u: usize, t: i32, out: &mut Vec<usize>) {
        self.push_fmul_fixed_unit(u, t, out);
        self.push_fresh_unit(u, t, out);
        out.sort_unstable();
        out.dedup();
        out.retain(|&x| x != u);
    }

    // TRLC-LINKS: REQ-TC-970
    /// Append `FmulToFixed` conflict leaders for leader `u` and its optional partner.
    fn push_fmul_fixed_unit(&self, u: usize, t: i32, out: &mut Vec<usize>) {
        let fd = self.s.rows.cx.m.clear_dist(Hazard::FmulToFixed);
        if fd <= 1 {
            return;
        }
        self.push_fmul_fixed_near(u, (t, fd), out);
        if let Some((a, off)) = self.partner[u] {
            self.push_fmul_fixed_near(a, (t + off, fd), out);
        }
    }

    // TRLC-LINKS: REQ-TC-970
    /// Append `MulOperandsFresh` conflict leaders for leader `u` and its optional partner.
    fn push_fresh_unit(&self, u: usize, t: i32, out: &mut Vec<usize>) {
        let m = self.s.rows.cx.m;
        let cd = m.clear_dist(Hazard::MulOperandsFresh);
        if cd <= m.result_lat() {
            return;
        }
        self.push_fresh_blockers(u, (t, cd), out);
        if let Some((a, off)) = self.partner[u] {
            self.push_fresh_blockers(a, (t + off, cd), out);
        }
    }

    // TRLC-LINKS: REQ-TC-970
    /// Append placed leaders whose `MulOperandsFresh` distance with `o` at `t` is `< cd`.
    fn push_fresh_blockers(&self, o: usize, (t, cd): (i32, i32), out: &mut Vec<usize>) {
        self.push_fresh_preds(o, (t, cd), out);
        self.push_fresh_uses(o, (t, cd), out);
    }

    // TRLC-LINKS: REQ-TC-970
    /// Append placed compute producers too close to `FMul` op `o` at `t`.
    fn push_fresh_preds(&self, o: usize, (t, cd): (i32, i32), out: &mut Vec<usize>) {
        let r = &self.s.rows;
        if r.cx.g.ops[o].kind != Kind::Compute(Opc::FMul) {
            return;
        }
        for p in r.cx.g.ops[o]
            .srcs
            .iter()
            .filter_map(|&v| r.cx.g.prod[v].filter(|&p| !r.is_load(p)))
        {
            if r.t[p].is_some_and(|tp| t - tp < cd) {
                out.push(self.leader_of(p));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-970
    /// Append placed `FMul` consumers of `o`'s outputs that sit `< cd` cycles after `t`.
    fn push_fresh_uses(&self, o: usize, (t, cd): (i32, i32), out: &mut Vec<usize>) {
        let r = &self.s.rows;
        for m in r.cx.g.ops[o]
            .dsts
            .iter()
            .flat_map(|&v| r.cx.g.uses[v].iter().map(|&(m, _)| m))
        {
            if r.cx.g.ops[m].kind == Kind::Compute(Opc::FMul)
                && r.t[m].is_some_and(|tm| tm - t < cd)
            {
                out.push(self.leader_of(m));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-970
    /// Append leaders at `tc ± (1..fd)` that conflict with compute op `o` via `FmulToFixed`.
    fn push_fmul_fixed_near(&self, o: usize, (t, fd): (i32, i32), out: &mut Vec<usize>) {
        let r = &self.s.rows;
        let Some((c, tc)) = r.compute_of(o, t) else {
            return;
        };
        let Some(dir) = fmul_fixed_dir(&r.cx.g.ops[c].kind) else {
            return;
        };
        for d in 1..fd {
            self.push_fmul_row_conflicts(tc + dir * d, dir > 0, out);
        }
    }

    // TRLC-LINKS: REQ-TC-970
    /// Append leaders on modulo row `row` conflicting with `FmulToFixed` in direction `want_fixed`.
    fn push_fmul_row_conflicts(&self, row: i32, want_fixed: bool, out: &mut Vec<usize>) {
        let r = &self.s.rows;
        let sl = r.mrt.at(row);
        for p in [sl.mul, sl.alu].into_iter().flatten() {
            let pk = &r.cx.g.ops[p].kind;
            let conflict = if want_fixed {
                fixed_operand(pk)
            } else {
                *pk == Kind::Compute(Opc::FMul)
            };
            if conflict {
                out.push(self.leader_of(p));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-911
    /// Deduplicated placed leader neighbors whose edge with `u` would break at `t`.
    fn unit_broken_at(&self, u: usize, t: i32) -> Vec<usize> {
        let mut out: Vec<usize> = self
            .s
            .broken_at(u, t)
            .into_iter()
            .map(|x| self.leader_of(x))
            .collect();
        if let Some((a, off)) = self.partner[u] {
            out.extend(
                self.s
                    .broken_at(a, t + off)
                    .into_iter()
                    .map(|x| self.leader_of(x)),
            );
        }
        out.sort_unstable();
        out.dedup();
        out.retain(|&x| x != u);
        out
    }

    // TRLC-LINKS: REQ-TC-911
    /// Eviction cost of leader unit `x` (anchored guard never evicted; packed compute units
    /// protected over memory-bus ops so load/store conflicts resolve on the bus first).
    fn unit_evict_cost(&self, x: usize) -> u32 {
        if self.s.anchor.is_some() && self.s.rows.cx.unit(x) == Unit::Call {
            return GUARD_COST;
        }
        let (lo, hi) = self.unit_window(x);
        let narrow = if hi - lo < 2 { NARROW_COST } else { 0 };
        let comp = if self.partner[x].is_some() {
            16
        } else if matches!(self.s.rows.cx.unit(x), Unit::Mul | Unit::Alu) {
            6
        } else {
            0
        };
        1 + comp + REVISIT_COST * self.evicted[x] + narrow
    }

    // TRLC-LINKS: REQ-TC-911
    /// Evict blockers (and hazard neighbors) of leader unit `u` at `t` until `unit_fits`.
    fn unit_clear(&mut self, u: usize, t: i32, queue: &mut BTreeSet<(usize, usize)>) -> bool {
        let near = self.clear_candidates(u, t);
        for x in near {
            if self.unit_fits(u, t) {
                return true;
            }
            if self.unit_evict_cost(x) >= GUARD_COST && self.s.rows.cx.unit(u) != Unit::Call {
                return false;
            }
            self.evict_unit(x, queue);
        }
        self.unit_fits(u, t)
    }

    // TRLC-LINKS: REQ-TC-911
    /// Ordered leader units to evict for `u` at `t`: direct blockers then nearby owners.
    fn clear_candidates(&self, u: usize, t: i32) -> Vec<usize> {
        let mut out = self.unit_blockers(u, t);
        let lead = self.s.rows.lead(u);
        for x in self.s.rows.owners(t - lead - 2, t + 2) {
            out.push(self.leader_of(x));
        }
        if let Some((_, off)) = self.partner[u] {
            for x in self.s.rows.owners(t + off - 2, t + off + 2) {
                out.push(self.leader_of(x));
            }
        }
        out.retain(|&x| x != u);
        out
    }

    // TRLC-LINKS: REQ-TC-911
    /// Take leader unit `x` out atomically and re-enqueue it.
    fn evict_unit(&mut self, x: usize, queue: &mut BTreeSet<(usize, usize)>) {
        if self.s.rows.t[x].is_none() {
            return;
        }
        self.unit_take(x);
        self.evicted[x] += 1;
        queue.insert((self.rank[x], x));
    }

    // TRLC-LINKS: REQ-TC-911
    /// Evict placed leader neighbors whose edge with newly placed leader `u` is broken.
    fn unit_evict_late(&mut self, u: usize, queue: &mut BTreeSet<(usize, usize)>) {
        let Some(t) = self.s.rows.t[u] else {
            return;
        };
        for x in self.unit_broken_at(u, t) {
            let fixed = self.s.anchor.is_some() && self.s.rows.cx.unit(x) == Unit::Call;
            if self.s.rows.t[x].is_some() && !fixed {
                self.evict_unit(x, queue);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-911
    /// Whether every node in `s.rows` is currently placed.
    fn all_placed(&self) -> bool {
        (0..self.s.rows.cx.g.ops.len())
            .all(|o| !self.s.rows.is_node(o) || self.s.rows.t[o].is_some())
    }

    // TRLC-LINKS: REQ-TC-911
    /// Record diagnostic note on composite IMS failure.
    fn give_up(&mut self, u: usize, t: i32, queue: &BTreeSet<(usize, usize)>) {
        let left: Vec<usize> = queue.iter().map(|x| x.1).collect();
        let kind = &self.s.rows.cx.g.ops[u].kind;
        let (lo, hi) = self.unit_window(u);
        self.s.note = format!(
            "pair-op {u} {kind:?} at {t} (window {lo}..={hi}, budget left {}, queued {left:?})",
            self.budget
        );
    }

    // TRLC-LINKS: REQ-TC-911
    /// Deterministically pick one pair index to unpack: stuck pair itself, else cross-stage
    /// or highest-evicted pair with narrowest window.
    fn pick_unpack(&self, pairs: &[PairUnit]) -> Option<usize> {
        if let Some(u) = self.stuck {
            if let Some(i) = pairs.iter().position(|p| p.mul == u) {
                return Some(i);
            }
        }
        (0..pairs.len()).max_by_key(|&i| {
            let p = pairs[i];
            let slack = self.lst[p.mul] - self.est[p.mul];
            (
                self.evicted[p.mul],
                p.offset != 0,
                std::cmp::Reverse(slack),
                std::cmp::Reverse(i),
            )
        })
    }
}

// TRLC-LINKS: REQ-TC-970
/// Up to `cap` rows inside `lo..=hi` ordered outward by distance from `anchor_t`.
fn scan_rows_around((lo, hi): (i32, i32), anchor_t: i32, cap: usize) -> Vec<i32> {
    let mut rows: Vec<i32> = (lo..=hi).collect();
    rows.sort_by_key(|&t| ((t - anchor_t).abs(), t));
    rows.truncate(cap);
    rows
}

// TRLC-LINKS: REQ-TC-911
/// Deterministic urgency ranks for composite leader units: guard first, then ascending `lst`
/// (loads immediately after their earliest reader leader), `est`, and op index.
fn build_unit_ranks(
    s: &Ims,
    (leader, partner): PartnerMap<'_>,
    (est, lst): (&[i32], &[i32]),
) -> Vec<usize> {
    let r = &s.rows;
    let n = r.cx.g.ops.len();
    let lead_of = |o: usize| {
        let nd = r.node_of(o).0;
        if leader[nd] {
            nd
        } else {
            partner[nd].map_or(nd, |p| p.0)
        }
    };
    let mut order: Vec<usize> = (0..n).filter(|&u| leader[u]).collect();
    order.sort_by_key(|&u| {
        let guard = r.cx.unit(u) == Unit::Call;
        let key = if r.is_load(u) {
            let first = r.cx.g.uses[r.cx.g.ops[u].dsts[0]]
                .iter()
                .map(|x| lst[lead_of(x.0)])
                .min()
                .unwrap_or(lst[u]);
            (first, 1u8)
        } else {
            (lst[u], 0u8)
        };
        (!guard, key, est[u], u)
    });
    let mut rank = vec![usize::MAX; n];
    order.iter().enumerate().for_each(|(k, &u)| rank[u] = k);
    rank
}

// TRLC-LINKS: REQ-TC-911
/// Whether modulo row `t` has both compute slots open for an atomic `(Mul, Alu)` pair.
fn pair_row_open(r: &Rows, t: i32) -> bool {
    let sl = r.mrt.at(t);
    sl.mul.is_none() && sl.alu_open() && sl.compute_free()
}

// TRLC-LINKS: REQ-TC-971
/// Whether live-pressure row key is ideal (zero overflow, zero tight hits, added <= 2, at anchor).
fn is_ideal_live_row((over, tight, added, dist, _): (u32, u32, i32, i32, i32)) -> bool {
    let clear = over == 0 && tight == 0;
    clear && added <= 2 && dist == 0
}

// TRLC-LINKS: REQ-TC-970
/// Search direction (`+1` after `FMul`, `-1` before fixed-operand op) for `FmulToFixed`.
fn fmul_fixed_dir(k: &Kind) -> Option<i32> {
    if *k == Kind::Compute(Opc::FMul) {
        Some(1)
    } else if fixed_operand(k) {
        Some(-1)
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-970
/// Whether placing `(u, a)` on the same cycle `t` respects `MulOperandsFresh` with every
/// already-placed `FMul` consumer reading both `u` and `a`.
fn pair_fresh_ok(r: &Rows, (u, a): (usize, usize), t: i32) -> bool {
    let cd = r.cx.m.clear_dist(Hazard::MulOperandsFresh);
    if cd <= r.cx.m.result_lat() {
        return true;
    }
    r.cx.g.ops[u]
        .dsts
        .iter()
        .all(|&vu| val_fresh_ok_with(r, (vu, a), (t, cd)))
}

// TRLC-LINKS: REQ-TC-970
/// Whether every placed `FMul` consumer reading both `vu` and an output of `a` sits `>= cd` after `t`.
fn val_fresh_ok_with(r: &Rows, (vu, a): (usize, usize), (t, cd): (i32, i32)) -> bool {
    let g = &r.cx.g;
    for &(m, _) in &g.uses[vu] {
        let shared = g.ops[m].kind == Kind::Compute(Opc::FMul)
            && g.ops[a].dsts.iter().any(|va| g.ops[m].srcs.contains(va));
        if shared && r.t[m].is_some_and(|tm| tm - t < cd) {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ims::swing::{eval, order, orient};
    use crate::model::Model;
    use crate::prep::Ctx;
    use crate::rows::Params;
    use sharc_isa::target::Cpu;
    use std::collections::BTreeSet;

    // TRLC-LINKS: REQ-TC-970
    /// 8-channel guarded tight-compute kernel (`16 Muls + 16 Alus + guard`, `II = 22`, `file_cap = 14`,
    /// declared layer-by-layer): every `(Mul, Alu)` must pair (`16` pairs in `18` rows). Breadth-first
    /// `LstWave` opens all 7 unguarded channels (`Pair1_0..6`) before any `Pair2_c` (`28 > 14` live),
    /// while cone-local matching + `FwdCone` (`REQ-TC-970`) finishes each channel in `<= 6` regs.
    fn tight_multichannel_ksd() -> String {
        let mut t = String::from(
            "kernel pair_mchan\nlanes 1\nregion A stream step=8 bus=pm\n\
             region B stream step=8 bus=dm\nregion OUT stream step=8 bus=dm\n\
             region OUT2 stream step=8 bus=pm\n\
             pin k0 r4 1.0\npin k1 r12 1.0\n",
        );
        for c in 0..8 {
            t += &format!("a{c} = load A@{c}\nb{c} = load B@{c}\n");
        }
        for c in 0..8 {
            t += &format!("m{c} = fmul a{c} k0\np{c} = fadd b{c} k1\n");
        }
        for c in 0..8 {
            t += &format!("n{c} = fmul a{c} m{c}\nq{c} = fadd b{c} p{c}\n");
        }
        for c in 0..8 {
            t += &format!("store OUT@{c} n{c}\nstore OUT2@{c} q{c}\n");
        }
        t += "guard call _rare if le on q7 writes OUT2@7\n";
        t
    }

    // TRLC-LINKS: REQ-TC-970
    /// Cone-local matching (`high_slack = false`) and `FwdCone` placement keep the 8-channel
    /// tight-II kernel inside `file_cap = 14` and validate without spills.
    #[test]
    fn cone_local_pair_placement_keeps_multichannel_under_cap() {
        let d = crate::ksd::parse(&tight_multichannel_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let ii = 22;
        let p = Params {
            gap: 60,
            stages: 1,
            swing: true,
            ..Params::default()
        };
        let opt = orient::opt_mul_alu_pref(&cx, &BTreeSet::new());
        let mut rows = Rows::new(&cx, &p, ii);
        rows.set_opt_pref(opt.clone());
        let anchor = Some(ii - cx.m.call_tail() - 1);
        let mut s = Ims::new(rows, anchor).expect("ims");
        let ord = order::compute(&s, OrderKind::LoadGrouped);
        let mut memo = Matched::new();
        let unit = (opt.as_slice(), PlaceMode::FwdCone, false);
        let at = (OrderKind::LoadGrouped, anchor);
        assert!(run(&mut s, unit, (&ord, at, &mut memo)));
        orient::refresh_hints(&mut s);
        let rep = eval::evaluate(&s);
        assert_eq!(rep.file_excess, 0, "cone-local placement must fit file_cap");
        s.split_loads();
        let sched = crate::color::color(&s).expect("color cone-local pair schedule");
        let k = crate::emit::emit(&cx, &sched).expect("emit");
        crate::validate::validate(&cx, &sched, &k).expect("validate");
    }
}
