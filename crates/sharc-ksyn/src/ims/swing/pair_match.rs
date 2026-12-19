// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Lifetime-aware cone-local `(Mul, Alu)` pair matching under `KSYN_SWING`
//! (REQ-TC-911, REQ-TC-912, REQ-TC-970): binds compatible `optMF` ops into atomic composite
//! pair units minimizing cone-rank distance while preserving scheduling slack (preventing
//! rigid zero-slack trusses on 2-cycle latency SHARC+ targets) and verifying cycle-freedom
//! via incremental SPFA.

use std::collections::{BTreeSet, VecDeque};
use std::rc::Rc;

use super::orient::{fits_pref, half_ops_consistent, ops_share_unit, pair_self_ok};
use crate::desc::Opc;
use crate::ims::Ims;
use crate::ir::{Kind, Unit};
use crate::prep::Ctx;
use crate::rows::Rows;
use sharc_isa::machine::Hazard;

/// One pre-matched composite `(Mul, Alu)` pair unit: `t[alu] == t[mul] + offset`, where
/// `offset` is `0`, `+ii`, or `-ii` so both ops share one modulo row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PairUnit {
    pub mul: usize,
    pub alu: usize,
    pub offset: i32,
}

/// Incremental constraint graph `(est, lst, pair_out, pair_in)` used during pair matching,
/// with the facts of one matching that do not change while it runs.
struct MatchBounds {
    est: Vec<i32>,
    lst: Vec<i32>,
    pair_out: Vec<Vec<(usize, i32)>>,
    pair_in: Vec<Vec<(usize, i32)>>,
    fixed: Rc<Fixed>,
}

/// What one matching asks again and again of a schedule it does not change (REQ-TC-1064):
/// each edge's weight at the II, and the static part of [`prefilter_pair`] for each packable
/// `(Mul, Alu)` pair. Read once, the same answers as asked each time.
struct Fixed {
    /// `edge_lat_eff(e) - e.dist * ii` of each edge.
    w: Vec<i32>,
    /// The index of each op among the packable multiplies and ALU ops of the matching.
    mi: Vec<Option<usize>>,
    ai: Vec<Option<usize>>,
    /// Per `(mul index, alu index)`: [`pair_self_ok`], and the static checks at offset 0
    /// (no ancestry either way, no exit-guard crossing, no fresh-operand hazard, self-ok).
    self_ok: Vec<bool>,
    same0: Vec<bool>,
    alus: usize,
    /// The edges out of each op as `(head, weight)`, in `Ims::outs` order, flat: op `u`'s are
    /// `outs[out_at[u]..out_at[u + 1]]` (REQ-TC-1301); the edges into each op the same way.
    outs: Vec<(usize, i32)>,
    out_at: Vec<usize>,
    ins: Vec<(usize, i32)>,
    in_at: Vec<usize>,
    /// Per op, the compute halves [`edf_feasible`] counts it in (bit 0: Mul, bit 1: Alu).
    edf_halves: Vec<u8>,
}

// TRLC-LINKS: REQ-TC-1301
/// The edge lists `lists` (edge numbers per op) flat, each edge as `arc(edge)`, with each op's
/// start: op `u`'s arcs are `arcs[at[u]..at[u + 1]]`, in its list's order.
fn flat_arcs(
    lists: &[Vec<usize>],
    arc: &dyn Fn(usize) -> (usize, i32),
) -> (Vec<(usize, i32)>, Vec<usize>) {
    let mut at = Vec::with_capacity(lists.len() + 1);
    let mut arcs = Vec::with_capacity(lists.iter().map(Vec::len).sum());
    for list in lists {
        at.push(arcs.len());
        arcs.extend(list.iter().map(|&ei| arc(ei)));
    }
    at.push(arcs.len());
    (arcs, at)
}

impl Fixed {
    // TRLC-LINKS: REQ-TC-1064
    /// The facts of `s` for a matching of `muls` with `alus`.
    fn new(s: &Ims, (muls, alus): (&[usize], &[usize])) -> Fixed {
        let n = s.rows.cx.g.ops.len();
        let ii = s.rows.ii;
        let w: Vec<i32> = (0..s.edges.len())
            .map(|ei| edge_lat_eff(s, ei) - s.edges[ei].dist as i32 * ii)
            .collect();
        let (outs, out_at) = flat_arcs(&s.outs, &|ei| (s.edges[ei].to, w[ei]));
        let (ins, in_at) = flat_arcs(&s.ins, &|ei| (s.edges[ei].from, w[ei]));
        let edf_halves = (0..n).map(|o| edf_halves(&s.rows, o)).collect();
        let (mut mi, mut ai) = (vec![None; n], vec![None; n]);
        muls.iter().enumerate().for_each(|(k, &m)| mi[m] = Some(k));
        alus.iter().enumerate().for_each(|(k, &a)| ai[a] = Some(k));
        let cx = s.rows.cx;
        let (mut self_ok, mut same0) = (Vec::new(), Vec::new());
        for &m in muls {
            for &a in alus {
                let ok = pair_self_ok(&s.rows, (m, a));
                let still = !pair_has_bad_anc(cx, (m, a, 0))
                    && !crosses_exit_guard(cx, m, a)
                    && !fresh_hazard_pair(cx, (m, a));
                self_ok.push(ok);
                same0.push(still && ok);
            }
        }
        Fixed {
            w,
            mi,
            ai,
            self_ok,
            same0,
            alus: alus.len(),
            outs,
            out_at,
            ins,
            in_at,
            edf_halves,
        }
    }

    // TRLC-LINKS: REQ-TC-1301
    /// The edges out of op `u`, `(head, weight)`.
    #[inline]
    fn outs(&self, u: usize) -> &[(usize, i32)] {
        &self.outs[self.out_at[u]..self.out_at[u + 1]]
    }

    // TRLC-LINKS: REQ-TC-1301
    /// The edges into op `v`, `(tail, weight)`.
    #[inline]
    fn ins(&self, v: usize) -> &[(usize, i32)] {
        &self.ins[self.in_at[v]..self.in_at[v + 1]]
    }

    // TRLC-LINKS: REQ-TC-1064
    /// The place of pair `(m, a)` in the tables, when both are of the matching.
    fn at(&self, (m, a): (usize, usize)) -> Option<usize> {
        Some(self.mi.get(m).copied()?? * self.alus + self.ai.get(a).copied()??)
    }
}

/// Mutable state of pair matching: chosen pairs, half op lists, initial slacks, and used ALUs.
struct MatchState {
    pairs: Vec<PairUnit>,
    chosen_m: Vec<usize>,
    chosen_a: Vec<usize>,
    used_a: Vec<bool>,
    orig_slack: Vec<i32>,
    bounds: MatchBounds,
}

/// Matching workspace over packable `(muls, alus)` at `offset = 0`.
struct MatchWork<'a> {
    muls: &'a [usize],
    alus: &'a [usize],
    used_m: Vec<bool>,
    used_a: Vec<bool>,
    dead_m: Vec<bool>,
    dead_a: Vec<bool>,
    rej: Vec<Vec<bool>>,
}

/// Scarcity degree threshold below which an op claims a partner ahead of cone order.
const SCARCE_DEG: usize = 4;
/// Maximum BFS depth for cone-local augmenting paths.
const AUGMENT_MAX_DEPTH: usize = 8;
/// Maximum candidate free-ALU path commits tested per augmenting BFS.
const AUGMENT_TRY_CAP: usize = 24;

/// Weight of local slack loss relative to cone-rank distance in partner scoring.
const LOSS_WEIGHT: usize = 4;
/// Soft threshold on single-pair local slack loss before preferring a depth-aligned partner.
const SOFT_LOSS_CAP: i32 = 2;

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-970, REQ-TC-973
/// Pre-match compatible `(Mul, Alu)` pair units under `opt_pref` minimizing cone-rank
/// distance and local slack loss: when `high_slack` is true starts with height-aligned
/// min-degree matching (`mode 2`) for maximum scheduling freedom, else tries cone-local
/// slack-preserving matching (`mode 0..=2`) + BFS augmenting paths.
pub(super) fn match_units(s: &Ims, prefs: (&[u16], &[usize], bool)) -> Vec<PairUnit> {
    crate::phase::time(crate::phase::Phase::PairMatch, || matched_units(s, prefs))
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-970, REQ-TC-973
/// [`match_units`] uncounted.
fn matched_units(
    s: &Ims,
    (opt_pref, cone_rank, high_slack): (&[u16], &[usize], bool),
) -> Vec<PairUnit> {
    let (muls, alus) = collect_packable(&s.rows, opt_pref);
    let target = muls.len().min(alus.len());
    if target == 0 {
        return Vec::new();
    }
    let slack = super::orient::pack_slack(s.rows.cx, s.rows.ii, opt_pref).max(0) as usize;
    let needed = target.saturating_sub(slack).max(1);
    let modes: &[u8] = if high_slack { &[2, 1, 0] } else { &[0, 1, 2] };
    let fixed = Rc::new(Fixed::new(s, (&muls, &alus)));
    let ops = (&muls[..], &alus[..], cone_rank);
    let best = pick_best_mode((s, &fixed), ops, (modes, target, needed));
    if best.len() >= needed {
        return best;
    }
    let fallback = run_match_strategy((s, &fixed), ops, (3, target, needed));
    if fallback.len() > best.len() {
        fallback
    } else {
        best
    }
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-973
/// Run candidate matching `modes` in order (each matching up to `cap`), stopping at `goal`.
fn pick_best_mode(
    (s, fixed): (&Ims, &Rc<Fixed>),
    ops: (&[usize], &[usize], &[usize]),
    (modes, cap, goal): (&[u8], usize, usize),
) -> Vec<PairUnit> {
    let mut best = Vec::new();
    for &mode in modes {
        let cand = run_match_strategy((s, fixed), ops, (mode, cap, goal));
        if cand.len() > best.len() {
            best = cand;
        }
        if best.len() >= goal {
            break;
        }
    }
    best
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-973
/// Run one full matching pipeline up to `cap` greedy pairs and `aug_cap` augmented pairs
/// (`mode 0`: cone-local + high slack; `mode 1`: min-degree cone-local; `mode 2`: depth-aligned).
fn run_match_strategy(
    (s, fixed): (&Ims, &Rc<Fixed>),
    (muls, alus, cone_rank): (&[usize], &[usize], &[usize]),
    (mode, cap, aug_cap): (u8, usize, usize),
) -> Vec<PairUnit> {
    let mut st = MatchState::new(s, Rc::clone(fixed));
    run_same_stage_passes(s, ((muls, alus, cone_rank), (mode, cap)), &mut st);
    if st.pairs.len() < aug_cap {
        augment_same_stage(s, (muls, alus, cone_rank, aug_cap), &mut st);
    }
    if st.pairs.len() < aug_cap && s.rows.p.stages >= 2 {
        match_cross_stage(s, (muls, alus, cone_rank, aug_cap), &mut st);
    }
    st.pairs
}

/// Read-only `(muls, alus, cone_rank)` slices for pair matching.
type MatchOps<'a> = (&'a [usize], &'a [usize], &'a [usize]);
/// BFS queue entries `(mul, via_alu, depth)` for augmenting-path matching.
type BfsQueue = VecDeque<(usize, Option<usize>, usize)>;
/// An op's bounds `(op, est, lst)` before a candidate pair changed them.
type Saved = (usize, i32, i32);

// TRLC-LINKS: REQ-TC-970
/// Run graduated same-stage matching passes for strategy `mode` up to `cap` pairs.
fn run_same_stage_passes(
    s: &Ims,
    ((muls, alus, cone_rank), (mode, cap)): (MatchOps<'_>, (u8, usize)),
    st: &mut MatchState,
) {
    let mut w = MatchWork::new(muls, alus);
    let ii = s.rows.ii;
    let floors: &[i32] = match mode {
        0 => &[(ii / 3).clamp(8, 22), (ii / 5).clamp(6, 14), 6, 3],
        1 => &[8, 4, 2],
        2 => &[8, 4, 2, 0],
        _ => &[-1],
    };
    for &floor in floors {
        if st.pairs.len() >= cap {
            break;
        }
        w.reset_rejects();
        match_same_stage(s, ((&mut w, cone_rank), (floor, mode, cap)), st);
    }
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912
/// Collect packable `Mul` and `Alu` nodes matching `opt_pref` without `apart` operands.
fn collect_packable(r: &Rows, opt_pref: &[u16]) -> (Vec<usize>, Vec<usize>) {
    let (mut muls, mut alus) = (Vec::new(), Vec::new());
    for o in 0..r.cx.g.ops.len() {
        if !r.is_node(o) || !fits_pref(r.cx, o, opt_pref) {
            continue;
        }
        match r.cx.unit(o) {
            Unit::Mul => muls.push(o),
            Unit::Alu => alus.push(o),
            _ => {}
        }
    }
    (muls, alus)
}

// TRLC-LINKS: REQ-TC-970
/// Cone-local same-stage matching (`offset = 0`) under strategy `mode` up to `cap` pairs.
fn match_same_stage(
    s: &Ims,
    ((w, cone_rank), (slack_floor, mode, cap)): ((&mut MatchWork<'_>, &[usize]), (i32, u8, usize)),
    st: &mut MatchState,
) {
    while st.pairs.len() < cap {
        let Some((is_mul, idx)) = w.pick_next(s, (&st.bounds, cone_rank, mode)) else {
            break;
        };
        if is_mul {
            w.match_mul_idx(s, (idx, cone_rank, slack_floor, mode), st);
        } else {
            w.match_alu_idx(s, (idx, cone_rank, slack_floor, mode), st);
        }
    }
}

impl<'a> MatchWork<'a> {
    // TRLC-LINKS: REQ-TC-970
    /// Allocate cone-local matching tracking arrays for `(muls, alus)`.
    fn new(muls: &'a [usize], alus: &'a [usize]) -> Self {
        Self {
            muls,
            alus,
            used_m: vec![false; muls.len()],
            used_a: vec![false; alus.len()],
            dead_m: vec![false; muls.len()],
            dead_a: vec![false; alus.len()],
            rej: vec![vec![false; alus.len()]; muls.len()],
        }
    }

    // TRLC-LINKS: REQ-TC-970
    /// Clear soft slack-floor rejections before a relaxed retry pass.
    fn reset_rejects(&mut self) {
        self.dead_m.fill(false);
        self.dead_a.fill(false);
        for row in &mut self.rej {
            row.fill(false);
        }
    }

    // TRLC-LINKS: REQ-TC-970
    /// Whether `(muls[mi], alus[ai])` is available and passes O(1) `offset = 0` prefilter.
    fn edge_open(&self, s: &Ims, b: &MatchBounds, (mi, ai): (usize, usize)) -> bool {
        let free = !self.used_m[mi] && !self.used_a[ai] && !self.rej[mi][ai];
        free && prefilter_pair(s, (self.muls[mi], self.alus[ai], 0), b)
    }

    // TRLC-LINKS: REQ-TC-970
    /// Count currently open partners of Mul index `mi`.
    fn mul_deg(&self, s: &Ims, b: &MatchBounds, mi: usize) -> usize {
        (0..self.alus.len())
            .filter(|&ai| self.edge_open(s, b, (mi, ai)))
            .count()
    }

    // TRLC-LINKS: REQ-TC-970
    /// Count currently open partners of Alu index `ai`.
    fn alu_deg(&self, s: &Ims, b: &MatchBounds, ai: usize) -> usize {
        (0..self.muls.len())
            .filter(|&mi| self.edge_open(s, b, (mi, ai)))
            .count()
    }

    // TRLC-LINKS: REQ-TC-970
    /// Pick next unmatched Mul or Alu according to strategy `mode`.
    fn pick_next(
        &mut self,
        s: &Ims,
        (b, cone_rank, mode): (&MatchBounds, &[usize], u8),
    ) -> Option<(bool, usize)> {
        let m = self.pick_best_mul(s, (b, cone_rank, mode));
        let a = self.pick_best_alu(s, (b, cone_rank, mode));
        match (m, a) {
            (Some((km, _)), Some((ka, ai))) if ka < km => Some((false, ai)),
            (Some((_, mi)), _) => Some((true, mi)),
            (None, Some((_, ai))) => Some((false, ai)),
            (None, None) => None,
        }
    }

    // TRLC-LINKS: REQ-TC-970
    /// Best unmatched Mul key for strategy `mode`.
    fn pick_best_mul(
        &mut self,
        s: &Ims,
        (b, cone_rank, mode): (&MatchBounds, &[usize], u8),
    ) -> Option<((bool, i32, usize, usize), usize)> {
        let mut best = None;
        for mi in 0..self.muls.len() {
            if self.used_m[mi] || self.dead_m[mi] {
                continue;
            }
            let deg = self.mul_deg(s, b, mi);
            if deg == 0 {
                self.dead_m[mi] = true;
                continue;
            }
            let key = pick_node_key(self.muls[mi], deg, (cone_rank, mode));
            if best.is_none_or(|(bk, _)| key < bk) {
                best = Some((key, mi));
            }
        }
        best
    }

    // TRLC-LINKS: REQ-TC-970
    /// Best unmatched Alu key for strategy `mode`.
    fn pick_best_alu(
        &mut self,
        s: &Ims,
        (b, cone_rank, mode): (&MatchBounds, &[usize], u8),
    ) -> Option<((bool, i32, usize, usize), usize)> {
        let mut best = None;
        for ai in 0..self.alus.len() {
            if self.used_a[ai] || self.dead_a[ai] {
                continue;
            }
            let deg = self.alu_deg(s, b, ai);
            if deg == 0 {
                self.dead_a[ai] = true;
                continue;
            }
            let key = pick_node_key(self.alus[ai], deg, (cone_rank, mode));
            if best.is_none_or(|(bk, _)| key < bk) {
                best = Some((key, ai));
            }
        }
        best
    }

    // TRLC-LINKS: REQ-TC-970
    /// Match Mul `muls[mi]` with its best compatible Alu preserving `slack_floor`.
    fn match_mul_idx(
        &mut self,
        s: &Ims,
        (mi, cone_rank, slack_floor, mode): (usize, &[usize], i32, u8),
        st: &mut MatchState,
    ) {
        let m = self.muls[mi];
        let mut cands: Vec<(usize, usize)> = (0..self.alus.len())
            .filter(|&ai| self.edge_open(s, &st.bounds, (mi, ai)))
            .map(|ai| (self.alu_deg(s, &st.bounds, ai), ai))
            .collect();
        cands.sort_by_key(|&(deg, ai)| {
            partner_rank_key((m, self.alus[ai]), (deg, mode), (&st.bounds, cone_rank))
        });
        for (_, ai) in cands {
            if commit_match(s, (m, self.alus[ai], 0, slack_floor), st) {
                self.used_m[mi] = true;
                self.used_a[ai] = true;
                return;
            }
            self.rej[mi][ai] = true;
        }
        self.dead_m[mi] = true;
    }

    // TRLC-LINKS: REQ-TC-970
    /// Match Alu `alus[ai]` with its best compatible Mul preserving `slack_floor`.
    fn match_alu_idx(
        &mut self,
        s: &Ims,
        (ai, cone_rank, slack_floor, mode): (usize, &[usize], i32, u8),
        st: &mut MatchState,
    ) {
        let a = self.alus[ai];
        let mut cands: Vec<(usize, usize)> = (0..self.muls.len())
            .filter(|&mi| self.edge_open(s, &st.bounds, (mi, ai)))
            .map(|mi| (self.mul_deg(s, &st.bounds, mi), mi))
            .collect();
        cands.sort_by_key(|&(deg, mi)| {
            partner_rank_key((a, self.muls[mi]), (deg, mode), (&st.bounds, cone_rank))
        });
        for (_, mi) in cands {
            if commit_match(s, (self.muls[mi], a, 0, slack_floor), st) {
                self.used_m[mi] = true;
                self.used_a[ai] = true;
                return;
            }
            self.rej[mi][ai] = true;
        }
        self.dead_a[ai] = true;
    }
}

// TRLC-LINKS: REQ-TC-970
/// Deterministic node selection key for `mode`: `0` cone-local with scarcity guard,
/// `1` min-degree with cone order, `2` min-degree MRV with cone-rank tie-break.
fn pick_node_key(
    op: usize,
    deg: usize,
    (cone_rank, mode): (&[usize], u8),
) -> (bool, i32, usize, usize) {
    if mode >= 2 {
        return (false, deg as i32, cone_rank[op], op);
    }
    let scarce = mode == 1 || deg <= SCARCE_DEG;
    let pri = if scarce {
        deg as i32
    } else {
        cone_rank[op] as i32
    };
    (!scarce, pri, cone_rank[op], op)
}

// TRLC-LINKS: REQ-TC-970
/// Deterministic partner preference key: modes `0..=1` minimize `|Δcone_rank| + 4 * loss`;
/// mode `2` aligns `|Δlst|` then `|Δest|` with cone-rank tie-break for maximum slack.
fn partner_rank_key(
    (u, p): (usize, usize),
    (deg, mode): (usize, u8),
    (b, cone_rank): (&MatchBounds, &[usize]),
) -> (bool, usize, i32, i32, usize, usize) {
    let dc = cone_dist(cone_rank, u, p);
    let loss = local_slack_loss(b, u, p);
    let de = (b.est[p] - b.est[u]).abs();
    let dl = (b.lst[p] - b.lst[u]).abs();
    if mode >= 2 {
        return (false, (dl + de) as usize, deg as i32, dl, dc, p);
    }
    (
        loss > SOFT_LOSS_CAP,
        dc + LOSS_WEIGHT * loss as usize,
        loss,
        de,
        deg,
        p,
    )
}

// TRLC-LINKS: REQ-TC-970
/// Exact O(1) local slack destroyed by binding `t[u] == t[p]`.
fn local_slack_loss(b: &MatchBounds, u: usize, p: usize) -> i32 {
    let su = b.lst[u] - b.est[u];
    let sp = b.lst[p] - b.est[p];
    let joint = b.lst[u].min(b.lst[p]) - b.est[u].max(b.est[p]);
    (su.min(sp) - joint).max(0)
}

// TRLC-LINKS: REQ-TC-970
/// Absolute distance between two nodes in `cone_rank`.
fn cone_dist(cone_rank: &[usize], a: usize, b: usize) -> usize {
    cone_rank[a].abs_diff(cone_rank[b])
}

// TRLC-LINKS: REQ-TC-970
/// Cone-local BFS augmenting paths (depth `<= AUGMENT_MAX_DEPTH`) to recover matching
/// cardinality up to `cap` while preserving half-consistency and SPFA acyclicity.
fn augment_same_stage(
    s: &Ims,
    (muls, alus, cone_rank, cap): (&[usize], &[usize], &[usize], usize),
    st: &mut MatchState,
) {
    let paired_m: BTreeSet<usize> = st.pairs.iter().map(|p| p.mul).collect();
    let rem_m: Vec<usize> = muls
        .iter()
        .copied()
        .filter(|m| !paired_m.contains(m))
        .collect();
    for m_free in rem_m {
        if st.pairs.len() >= cap {
            break;
        }
        try_augment_bfs(s, (m_free, alus, cone_rank), st);
    }
}

/// Parent link in augmenting-path BFS: `(mul_op, pair_idx_to_rebind_if_not_root, prev_alu_idx)`.
type BfsParent = (usize, Option<usize>, Option<usize>);

/// Outcome of stepping one candidate ALU edge during augmenting-path BFS.
enum BfsStep {
    Found,
    Exhausted,
    Continue,
}

// TRLC-LINKS: REQ-TC-970
/// BFS from unmatched Mul `m_free` exploring cone-close `same_stage_pair_ok` edges up to
/// [`AUGMENT_MAX_DEPTH`] hops, committing the first acyclic half-consistent augmenting path.
/// Free target ALUs are never marked visited on SPFA rejection so deeper paths can reach them.
fn try_augment_bfs(
    s: &Ims,
    (m_free, alus, cone_rank): (usize, &[usize], &[usize]),
    st: &mut MatchState,
) -> bool {
    let pair_of_alu = alu_pair_index(alus, &st.pairs);
    let mut parent: Vec<Option<BfsParent>> = vec![None; alus.len()];
    let mut q: VecDeque<(usize, Option<usize>, usize)> = VecDeque::from([(m_free, None, 0)]);
    let mut tried = 0usize;
    while let Some(node) = q.pop_front() {
        let edges = sorted_ok_alus(s, (node.0, alus, cone_rank), (&parent, &st.used_a));
        match expand_bfs_edges(
            (s, alus, &pair_of_alu),
            (m_free, node, &edges),
            (&mut parent, &mut q, &mut tried, st),
        ) {
            BfsStep::Found => return true,
            BfsStep::Exhausted => return false,
            BfsStep::Continue => {}
        }
    }
    false
}

/// Mutable BFS buffers `(parent, queue, tried_commits, match_state)`.
type BfsMut<'a> = (
    &'a mut [Option<BfsParent>],
    &'a mut VecDeque<(usize, Option<usize>, usize)>,
    &'a mut usize,
    &'a mut MatchState,
);

// TRLC-LINKS: REQ-TC-970
/// Expand candidate ALU edges from one BFS frontier node `(cur_m, prev_ai, depth)`.
fn expand_bfs_edges(
    (s, alus, pair_of_alu): (&Ims, &[usize], &[Option<usize>]),
    (m_free, (cur_m, prev_ai, depth), edges): (usize, (usize, Option<usize>, usize), &[usize]),
    (parent, q, tried, st): BfsMut<'_>,
) -> BfsStep {
    for &ai in edges {
        let link = (cur_m, prev_ai.and_then(|pi| pair_of_alu[pi]), prev_ai);
        let step = step_bfs_edge(
            (s, alus, pair_of_alu),
            (m_free, ai, link, depth),
            (parent, q, tried, st),
        );
        if !matches!(step, BfsStep::Continue) {
            return step;
        }
    }
    BfsStep::Continue
}

// TRLC-LINKS: REQ-TC-970
/// Process one candidate ALU edge `ai` in augmenting-path BFS.
fn step_bfs_edge(
    (s, alus, pair_of_alu): (&Ims, &[usize], &[Option<usize>]),
    (m_free, ai, link, depth): (usize, usize, BfsParent, usize),
    (parent, q, tried, st): BfsMut<'_>,
) -> BfsStep {
    if !st.used_a[alus[ai]] {
        return try_free_bfs_alu(
            (s, alus, pair_of_alu),
            (m_free, ai, link),
            (parent, tried, st),
        );
    }
    if depth < AUGMENT_MAX_DEPTH {
        enqueue_matched_alu((ai, link, depth), (pair_of_alu, st), (parent, q));
    }
    BfsStep::Continue
}

// TRLC-LINKS: REQ-TC-970
/// Test committing an augmenting path reaching free ALU `ai`.
fn try_free_bfs_alu(
    (s, alus, pair_of_alu): (&Ims, &[usize], &[Option<usize>]),
    (m_free, ai, link): (usize, usize, BfsParent),
    (parent, tried, st): (&mut [Option<BfsParent>], &mut usize, &mut MatchState),
) -> BfsStep {
    *tried += 1;
    parent[ai] = Some(link);
    if commit_bfs_path((s, alus), (m_free, ai), (parent, pair_of_alu, st)) {
        return BfsStep::Found;
    }
    parent[ai] = None;
    if *tried >= AUGMENT_TRY_CAP {
        BfsStep::Exhausted
    } else {
        BfsStep::Continue
    }
}

// TRLC-LINKS: REQ-TC-970
/// Mark matched ALU `ai` visited in BFS and enqueue its paired Mul at `depth + 1`.
fn enqueue_matched_alu(
    (ai, link, depth): (usize, BfsParent, usize),
    (pair_of_alu, st): (&[Option<usize>], &MatchState),
    (parent, q): (&mut [Option<BfsParent>], &mut BfsQueue),
) {
    parent[ai] = Some(link);
    if let Some(pidx) = pair_of_alu[ai] {
        q.push_back((st.pairs[pidx].mul, Some(ai), depth + 1));
    }
}

// TRLC-LINKS: REQ-TC-970
/// Map each ALU index in `alus` to its same-stage `pairs` index, if paired at `offset = 0`.
fn alu_pair_index(alus: &[usize], pairs: &[PairUnit]) -> Vec<Option<usize>> {
    alus.iter()
        .map(|&a| pairs.iter().position(|p| p.alu == a && p.offset == 0))
        .collect()
}

// TRLC-LINKS: REQ-TC-970
/// Candidate ALU indices legally pairable with `cur_m` (free ALUs always eligible; matched
/// ALUs only when unvisited), sorted by ascending `cone_dist`.
fn sorted_ok_alus(
    s: &Ims,
    (cur_m, alus, cone_rank): (usize, &[usize], &[usize]),
    (parent, used_a): (&[Option<BfsParent>], &[bool]),
) -> Vec<usize> {
    let mut out: Vec<usize> = (0..alus.len())
        .filter(|&ai| {
            (!used_a[alus[ai]] || parent[ai].is_none()) && same_stage_pair_ok(s, (cur_m, alus[ai]))
        })
        .collect();
    out.sort_by_key(|&ai| {
        (
            used_a[alus[ai]],
            cone_dist(cone_rank, cur_m, alus[ai]),
            alus[ai],
        )
    });
    out
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-919
/// Fast static check that `(m, a)` at `offset = 0` has no ancestor, exit-guard crossing, or
/// `MulOperandsFresh` conflict and fits `opt_pref`.
fn same_stage_pair_ok(s: &Ims, (m, a): (usize, usize)) -> bool {
    let cx = s.rows.cx;
    if is_anc(cx, m, a) || is_anc(cx, a, m) || crosses_exit_guard(cx, m, a) {
        return false;
    }
    !fresh_hazard_pair(cx, (m, a)) && pair_self_ok(&s.rows, (m, a))
}

// TRLC-LINKS: REQ-TC-919
/// Whether `(m, a)` lie on opposite sides of an `exit_guard` (forbidden at `offset = 0`).
fn crosses_exit_guard(cx: &Ctx, m: usize, a: usize) -> bool {
    if !cx.d.exit_guard() {
        return false;
    }
    let Some(g) = cx.g.ops.iter().position(|o| o.kind == Kind::Guard) else {
        return false;
    };
    (m < g) != (a < g)
}

// TRLC-LINKS: REQ-TC-970
/// Whether placing `(m, a)` on the same cycle creates a `MulOperandsFresh` hazard exceeding
/// `result_lat` for a shared `FMul` consumer (SHARC+ 3-cycle vs 2-cycle result latency).
fn fresh_hazard_pair(cx: &Ctx, (m, a): (usize, usize)) -> bool {
    if cx.m.clear_dist(Hazard::MulOperandsFresh) <= cx.m.result_lat() {
        return false;
    }
    cx.g.ops[m]
        .dsts
        .iter()
        .any(|&vm| val_feeds_shared_fmul(cx, vm, a))
}

// TRLC-LINKS: REQ-TC-970
/// Whether value `vm` feeds any `FMul` that also reads a result produced by op `a`.
fn val_feeds_shared_fmul(cx: &Ctx, vm: usize, a: usize) -> bool {
    cx.g.uses[vm]
        .iter()
        .any(|&(u, _)| cx.g.ops[u].kind == Kind::Compute(Opc::FMul) && op_reads_dst_of(cx, u, a))
}

// TRLC-LINKS: REQ-TC-970
/// Whether op `u` reads any destination value produced by op `p`.
fn op_reads_dst_of(cx: &Ctx, u: usize, p: usize) -> bool {
    cx.g.ops[p]
        .dsts
        .iter()
        .any(|v| cx.g.ops[u].srcs.contains(v))
}

// TRLC-LINKS: REQ-TC-970
/// Materialize, verify, and commit the augmenting path ending at free ALU index `end_ai`.
fn commit_bfs_path(
    (s, alus): (&Ims, &[usize]),
    (m_free, end_ai): (usize, usize),
    (parent, pair_of_alu, st): (&[Option<BfsParent>], &[Option<usize>], &mut MatchState),
) -> bool {
    let a_free = alus[end_ai];
    if !halves_allow_pair(&s.rows, (&st.chosen_m, &st.chosen_a), (m_free, a_free)) {
        return false;
    }
    let next = apply_bfs_rebind(&st.pairs, (alus, end_ai), (parent, pair_of_alu));
    let Some(bounds) = rebuild_bounds((s, Rc::clone(&st.bounds.fixed)), &next) else {
        return false;
    };
    st.pairs = next;
    st.bounds = bounds;
    st.chosen_m.push(m_free);
    st.chosen_a.push(a_free);
    st.used_a[a_free] = true;
    true
}

// TRLC-LINKS: REQ-TC-970
/// Build the updated `PairUnit` list by walking `parent` back from `end_ai` to `m_free`.
fn apply_bfs_rebind(
    pairs: &[PairUnit],
    (alus, end_ai): (&[usize], usize),
    (parent, pair_of_alu): (&[Option<BfsParent>], &[Option<usize>]),
) -> Vec<PairUnit> {
    let mut next = pairs.to_vec();
    let mut cur_ai = end_ai;
    while let Some((m, _, prev_ai)) = parent[cur_ai] {
        let a = alus[cur_ai];
        if let Some(pidx) = prev_ai.and_then(|pi| pair_of_alu[pi]) {
            next[pidx] = PairUnit {
                mul: m,
                alu: a,
                offset: 0,
            };
        } else {
            next.push(PairUnit {
                mul: m,
                alu: a,
                offset: 0,
            });
        }
        match prev_ai {
            Some(pi) => cur_ai = pi,
            None => break,
        }
    }
    next
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-970
/// Phase 4: match remaining unmatched ops cross-stage (`±II`), preferring cone-close partners.
fn match_cross_stage(
    s: &Ims,
    (muls, alus, cone_rank, cap): (&[usize], &[usize], &[usize], usize),
    st: &mut MatchState,
) {
    let ii = s.rows.ii;
    let paired_m: BTreeSet<usize> = st.pairs.iter().map(|p| p.mul).collect();
    let mut rem_m: Vec<usize> = muls
        .iter()
        .copied()
        .filter(|m| !paired_m.contains(m))
        .collect();
    rem_m.sort_by_key(|&m| (cone_rank[m], s.est[m], m));
    for m in rem_m {
        if st.pairs.len() >= cap {
            break;
        }
        if !try_match_cross_mul((s, alus, cone_rank), (m, ii), st) {
            try_match_cross_mul((s, alus, cone_rank), (m, -ii), st);
        }
    }
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-970
/// Try matching `m` at cross-stage `off` (`+ii` or `-ii`) with remaining unmatched ALUs.
fn try_match_cross_mul(
    (s, alus, cone_rank): (&Ims, &[usize], &[usize]),
    (m, off): (usize, i32),
    st: &mut MatchState,
) -> bool {
    let mut cands: Vec<usize> = alus
        .iter()
        .copied()
        .filter(|&a| !st.used_a[a] && prefilter_pair(s, (m, a, off), &st.bounds))
        .collect();
    cands.sort_by_key(|&a| {
        let dc = cone_dist(cone_rank, m, a);
        let tie = if off > 0 {
            -st.bounds.est[a]
        } else {
            st.bounds.est[a]
        };
        (dc, tie, a)
    });
    for a in cands {
        if commit_match(s, (m, a, off, 0), st) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-970
/// O(1) feasibility prefilter for candidate pair `(m, a, off)` before running SPFA.
fn prefilter_pair(s: &Ims, (m, a, off): (usize, usize, i32), b: &MatchBounds) -> bool {
    if b.est[m] + off > b.lst[a] || b.est[a] - off > b.lst[m] {
        return false;
    }
    match b.fixed.at((m, a)) {
        Some(k) if off == 0 => b.fixed.same0[k],
        Some(k) => !pair_has_bad_anc(s.rows.cx, (m, a, off)) && b.fixed.self_ok[k],
        None => static_ok(&s.rows, (m, a, off)),
    }
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-970
/// The static checks of pair `(m, a, off)` ([`Fixed`] keeps them for the matching's pairs):
/// no same-iteration ancestry conflict, at offset 0 no exit guard between them and no fresh
/// hazard, and the pair fits by itself.
fn static_ok(r: &Rows, (m, a, off): (usize, usize, i32)) -> bool {
    let cx = r.cx;
    if pair_has_bad_anc(cx, (m, a, off)) {
        return false;
    }
    if off == 0 && (crosses_exit_guard(cx, m, a) || fresh_hazard_pair(cx, (m, a))) {
        return false;
    }
    pair_self_ok(r, (m, a))
}

// TRLC-LINKS: REQ-TC-911
/// Whether `(m, a, off)` creates a same-iteration ancestry conflict.
fn pair_has_bad_anc(cx: &Ctx, (m, a, off): (usize, usize, i32)) -> bool {
    match off.cmp(&0) {
        std::cmp::Ordering::Equal => is_anc(cx, m, a) || is_anc(cx, a, m),
        std::cmp::Ordering::Greater => is_anc(cx, a, m),
        std::cmp::Ordering::Less => is_anc(cx, m, a),
    }
}

// TRLC-LINKS: REQ-TC-911
/// O(1) bitset check: whether `p` is a same-iteration ancestor of `o` in `cx`.
fn is_anc(cx: &Ctx, p: usize, o: usize) -> bool {
    (cx.anc[o][p / 64] & (1u64 << (p % 64))) != 0
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-970
/// Verify half 2-colorability, cross-half disjointness, incremental SPFA feasibility, and
/// `slack_floor` before committing `(m, a, off)`.
fn commit_match(
    s: &Ims,
    (m, a, off, slack_floor): (usize, usize, i32, i32),
    st: &mut MatchState,
) -> bool {
    if !halves_allow_pair(&s.rows, (&st.chosen_m, &st.chosen_a), (m, a)) {
        return false;
    }
    if !try_relax_add(
        s,
        (&mut st.bounds, &st.orig_slack, &st.used_a),
        (m, a, off, slack_floor),
    ) {
        return false;
    }
    st.bounds.add_edge((m, a), off);
    st.chosen_m.push(m);
    st.chosen_a.push(a);
    st.used_a[a] = true;
    st.pairs.push(PairUnit {
        mul: m,
        alu: a,
        offset: off,
    });
    true
}

// TRLC-LINKS: REQ-TC-912
/// Check that adding `m` to Mul-half and `a` to Alu-half preserves cross-half disjointness
/// and global 2-colorability.
fn halves_allow_pair(r: &Rows, (cm, ca): (&[usize], &[usize]), (m, a): (usize, usize)) -> bool {
    if ca.iter().any(|&pa| ops_share_unit(r, m, pa))
        || cm.iter().any(|&pm| ops_share_unit(r, a, pm))
    {
        return false;
    }
    let mut ms = cm.to_vec();
    ms.push(m);
    if !half_ops_consistent(r, &ms) {
        return false;
    }
    let mut alus = ca.to_vec();
    alus.push(a);
    half_ops_consistent(r, &alus)
}

impl MatchBounds {
    // TRLC-LINKS: REQ-TC-911, REQ-TC-970
    /// Initialize incremental constraint bounds from `s` (enforcing SHARC+ `MulOperandsFresh`
    /// clear distance on squaring `FMul(x, x)` data edges).
    fn new(s: &Ims, fixed: Rc<Fixed>) -> Self {
        let n = s.rows.cx.g.ops.len();
        let mut b = Self {
            est: s.est.clone(),
            lst: s.lst.clone(),
            pair_out: vec![Vec::new(); n],
            pair_in: vec![Vec::new(); n],
            fixed,
        };
        if s.rows.cx.m.clear_dist(Hazard::MulOperandsFresh) > s.rows.cx.m.result_lat() {
            tighten_fresh_self_edges(s, &mut b);
        }
        b
    }

    // TRLC-LINKS: REQ-TC-911
    /// Add equality pair edges `m -> a (lat=off)` and `a -> m (lat=-off)`.
    fn add_edge(&mut self, (m, a): (usize, usize), off: i32) {
        self.pair_out[m].push((a, off));
        self.pair_in[a].push((m, off));
        self.pair_out[a].push((m, -off));
        self.pair_in[m].push((a, -off));
    }
}

impl MatchState {
    // TRLC-LINKS: REQ-TC-911
    /// Initialize empty match state for `s`.
    fn new(s: &Ims, fixed: Rc<Fixed>) -> Self {
        let n = s.rows.cx.g.ops.len();
        let orig_slack = (0..n).map(|v| (s.lst[v] - s.est[v]).max(0)).collect();
        Self {
            pairs: Vec::new(),
            chosen_m: Vec::new(),
            chosen_a: Vec::new(),
            used_a: vec![false; n],
            orig_slack,
            bounds: MatchBounds::new(s, fixed),
        }
    }
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-970, REQ-TC-1301
/// Incrementally relax `b`'s `(est, lst)` with candidate equality `t[a] == t[m] + off` via
/// SPFA, in place; fails, with `b` as it was, on cycle, `est > lst`, or (when
/// `slack_floor > 0`) collapsing any node's slack below its per-node target floor.
fn try_relax_add(
    s: &Ims,
    (b, orig, _used_a): (&mut MatchBounds, &[i32], &[bool]),
    cand: (usize, usize, i32, i32),
) -> bool {
    RELAX.with(|cell| {
        let mut x = cell.take();
        let ok = relax_in(s, (b, &mut x), (orig, cand));
        x.finish(b, ok);
        cell.set(x);
        ok
    })
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-970, REQ-TC-1301
/// [`try_relax_add`]'s relaxation of candidate `(m, a, off, slack_floor)` in the buffers `x`,
/// which keep each changed op's bounds before the change: the same steps, in the same order,
/// as on a copy of the bounds.
fn relax_in(
    s: &Ims,
    (b, x): (&mut MatchBounds, &mut Relax),
    (orig, (m, a, off, slack_floor)): (&[i32], (usize, usize, i32, i32)),
) -> bool {
    let MatchBounds {
        est,
        lst,
        pair_out,
        pair_in,
        fixed,
    } = b;
    x.begin(est.len());
    if !tie_pair((est, lst), (m, a, off), x) {
        return false;
    }
    let arcs = (&**fixed, &pair_out[..], &pair_in[..]);
    let relaxed = spfa_est((arcs, (m, a, off)), (est, lst), x).is_some()
        && spfa_lst((arcs, (m, a, off)), (est, lst), x).is_some();
    relaxed && floors_hold((s, fixed, est, lst), x, (orig, slack_floor))
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-1301
/// After a relaxation: no node's slack crushed below its floor (`slack_floor > 0`) and, unless
/// `slack_floor < 0`, the EDF density test holds.
fn floors_hold(
    (s, fixed, est, lst): (&Ims, &Fixed, &[i32], &[i32]),
    x: &mut Relax,
    (orig, slack_floor): (&[i32], i32),
) -> bool {
    if slack_floor > 0 && slack_crushed(&s.rows, (&x.old, orig, est, lst), slack_floor) {
        return false;
    }
    slack_floor < 0 || edf_feasible(fixed, (est, lst), &mut x.edf)
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-1301
/// Bind `t[a] == t[m] + off` on the bounds of `m` and `a` themselves (kept in `x` first);
/// whether both stay non-empty.
fn tie_pair(
    (est, lst): (&mut [i32], &mut [i32]),
    (m, a, off): (usize, usize, i32),
    x: &mut Relax,
) -> bool {
    x.save((m, est[m], lst[m]));
    x.save((a, est[a], lst[a]));
    est[a] = est[a].max(est[m] + off);
    est[m] = est[m].max(est[a] - off);
    lst[m] = lst[m].min(lst[a] - off);
    lst[a] = lst[a].min(lst[m] + off);
    est[m] <= lst[m] && est[a] <= lst[a]
}

thread_local! {
    /// [`try_relax_add`]'s buffers, kept between candidates.
    static RELAX: std::cell::Cell<Relax> = std::cell::Cell::new(Relax::default());
}

/// The buffers of [`try_relax_add`]: the SPFA queue, each op's place in it and its visits in
/// the current pass, and the bounds of each op the candidate changed, before the change.
#[derive(Debug, Default)]
struct Relax {
    q: VecDeque<usize>,
    in_q: Vec<bool>,
    /// Per op: the pass of its count, and the count (an older pass's count is 0).
    vis: Vec<(u32, usize)>,
    pass: u32,
    /// `(op, est, lst)` before the candidate changed them, once per op.
    old: Vec<Saved>,
    saved: Vec<bool>,
    /// [`edf_feasible`]'s interval lists of the two halves and its starts.
    edf: (Vec<u64>, Vec<u64>, Vec<i32>),
}

impl Relax {
    // TRLC-LINKS: REQ-TC-1301
    /// Ready for a candidate over `n` ops.
    fn begin(&mut self, n: usize) {
        if self.in_q.len() != n {
            *self = Relax {
                in_q: vec![false; n],
                vis: vec![(0, 0); n],
                saved: vec![false; n],
                ..Relax::default()
            };
        }
    }

    // TRLC-LINKS: REQ-TC-1301
    /// Keep op `v`'s bounds `(est, lst)` before the candidate's first change of them.
    #[inline]
    fn save(&mut self, (v, e, l): Saved) {
        if !self.saved[v] {
            self.saved[v] = true;
            self.old.push((v, e, l));
        }
    }

    // TRLC-LINKS: REQ-TC-1301
    /// Start a pass seeded with `m` and `a` (no visits counted, an empty queue).
    fn seed(&mut self, (m, a): (usize, usize)) {
        while let Some(v) = self.q.pop_front() {
            self.in_q[v] = false;
        }
        self.pass = self.pass.wrapping_add(1);
        if self.pass == 0 {
            self.vis.iter_mut().for_each(|c| *c = (0, 0));
            self.pass = 1;
        }
        self.q.push_back(m);
        self.in_q[m] = true;
        if a != m {
            self.q.push_back(a);
            self.in_q[a] = true;
        }
    }

    // TRLC-LINKS: REQ-TC-911, REQ-TC-1301
    /// Enqueue `v` after a relaxation step, failing on `est > lst` (`!ok`) or more than `n`
    /// visits (a cycle).
    #[inline]
    fn push(&mut self, v: usize, ok: bool) -> Option<()> {
        if !ok {
            return None;
        }
        if !self.in_q[v] {
            let c = &mut self.vis[v];
            *c = (self.pass, if c.0 == self.pass { c.1 + 1 } else { 1 });
            if c.1 > self.in_q.len() {
                return None;
            }
            self.in_q[v] = true;
            self.q.push_back(v);
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-1301
    /// End a candidate: keep the bounds (`ok`) or put back those it changed.
    fn finish(&mut self, b: &mut MatchBounds, ok: bool) {
        for (v, e, l) in self.old.drain(..) {
            self.saved[v] = false;
            if !ok {
                b.est[v] = e;
                b.lst[v] = l;
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-1301
/// Necessary EDF / Hall interval-density feasibility condition on both compute halves:
/// neither `Mul ∪ Solo` nor `Alu ∪ Solo` may have more ops constrained to any `[a, d]`
/// interval than `d - a + 1` available cycles (prevents 2-cycle SHARC+ overload); each op's
/// halves read from `fixed`, in the buffers `bufs`.
fn edf_feasible(
    fixed: &Fixed,
    (est, lst): (&[i32], &[i32]),
    (mul_ivs, alu_ivs, starts): &mut (Vec<u64>, Vec<u64>, Vec<i32>),
) -> bool {
    mul_ivs.clear();
    alu_ivs.clear();
    for (o, &halves) in fixed.edf_halves.iter().enumerate() {
        let iv = edf_key(est[o], lst[o]);
        if halves & 1 != 0 {
            mul_ivs.push(iv);
        }
        if halves & 2 != 0 {
            alu_ivs.push(iv);
        }
    }
    edf_half_ok(mul_ivs, starts) && edf_half_ok(alu_ivs, starts)
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-1301
/// The compute halves [`edf_feasible`] counts node `o` in (bit 0: Mul, bit 1: Alu): none for
/// a load, a store, the guard call or a folded op; a multiply or ALU op its half; any other
/// compute (a select, a solo op) both.
fn edf_halves(r: &Rows, o: usize) -> u8 {
    if !r.is_node(o) || r.is_load(o) || matches!(r.cx.g.ops[o].kind, Kind::Store { .. }) {
        return 0;
    }
    match r.cx.unit(o) {
        Unit::Call => 0,
        Unit::Mul => 1,
        Unit::Alu => 2,
        _ => 3,
    }
}

/// The sign bit: an `i32` with it flipped orders as a `u32` the way the `i32` orders.
const SIGN: u32 = 1 << 31;

// TRLC-LINKS: REQ-TC-1301
/// The interval `[e, l]` as one number that orders as `(l, e)` does.
#[inline]
fn edf_key(e: i32, l: i32) -> u64 {
    (u64::from(l as u32 ^ SIGN) << 32) | u64::from(e as u32 ^ SIGN)
}

// TRLC-LINKS: REQ-TC-1301
/// The interval `(e, l)` of an [`edf_key`].
#[inline]
fn edf_iv(k: u64) -> (i32, i32) {
    ((k as u32 ^ SIGN) as i32, ((k >> 32) as u32 ^ SIGN) as i32)
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-1301
/// Verify EDF interval density (`cnt([a, d]) <= d - a + 1`) on one mutually-exclusive op set
/// (as [`edf_key`]s; `starts`: a buffer).
fn edf_half_ok(ivs: &mut [u64], starts: &mut Vec<i32>) -> bool {
    if ivs.len() <= 2 {
        return true;
    }
    ivs.sort_unstable();
    starts.clear();
    starts.extend(ivs.iter().map(|&k| edf_iv(k).0));
    starts.sort_unstable();
    starts.dedup();
    starts.iter().all(|&a| edf_from_start(ivs, a))
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-1301
/// Verify `cnt([a, l]) <= l - a + 1` for every deadline `l` starting at or after `a`.
fn edf_from_start(ivs: &[u64], a: i32) -> bool {
    let mut cnt = 0i32;
    for &k in ivs {
        let (e, l) = edf_iv(k);
        if e < a {
            continue;
        }
        cnt += 1;
        if cnt > l - a + 1 {
            return false;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-1301
/// Whether relaxing `(est, lst)` dropped any node's slack below its target floor (keeping
/// guarded loads above a safe bus-contention slack floor on 2-cycle latency targets); `old`
/// holds the bounds before the relaxation of every node it changed.
fn slack_crushed(
    r: &Rows,
    (old, orig, est, lst): (&[Saved], &[i32], &[i32], &[i32]),
    floor: i32,
) -> bool {
    old.iter().any(|&(v, e0, l0)| {
        if !r.is_node(v) {
            return false;
        }
        let target = floor.min((orig[v] / 2).max(2));
        let old_sl = l0 - e0;
        let new_sl = lst[v] - est[v];
        old_sl >= target && new_sl < target
    })
}

/// The arcs of a matching: the fixed edges and the pair equalities chosen so far.
type Arcs<'b> = (&'b Fixed, &'b [Vec<(usize, i32)>], &'b [Vec<(usize, i32)>]);

// TRLC-LINKS: REQ-TC-911, REQ-TC-973, REQ-TC-1301
/// Forward SPFA propagating `est` updates seeded at `{m, a}`; `None` on cycle or `est > lst`.
fn spfa_est(
    (arcs, extra): (Arcs<'_>, (usize, usize, i32)),
    (est, lst): (&mut [i32], &[i32]),
    x: &mut Relax,
) -> Option<()> {
    x.seed((extra.0, extra.1));
    while let Some(u) = x.q.pop_front() {
        crate::effort::tick(1);
        x.in_q[u] = false;
        relax_est_node(arcs, (u, extra), (est, lst, x))?;
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-973, REQ-TC-1301
/// Relax all outgoing static, paired, and `extra` arcs of node `u` without allocation.
fn relax_est_node(
    (fixed, pair_out, _): Arcs<'_>,
    (u, (m, a, off)): (usize, (usize, usize, i32)),
    (est, lst, x): (&mut [i32], &[i32], &mut Relax),
) -> Option<()> {
    let eu = est[u];
    for &arc in fixed.outs(u) {
        relax_est_one(eu, arc, (est, lst, x))?;
    }
    for &arc in &pair_out[u] {
        relax_est_one(eu, arc, (est, lst, x))?;
    }
    if u == m {
        relax_est_one(eu, (a, off), (est, lst, x))?;
    } else if u == a {
        relax_est_one(eu, (m, -off), (est, lst, x))?;
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-973, REQ-TC-1301
/// Relax a single outgoing arc `(v, w)` from `eu` during forward SPFA.
#[inline]
fn relax_est_one(
    eu: i32,
    (v, w): (usize, i32),
    (est, lst, x): (&mut [i32], &[i32], &mut Relax),
) -> Option<()> {
    if eu + w > est[v] {
        x.save((v, est[v], lst[v]));
        est[v] = eu + w;
        x.push(v, est[v] <= lst[v])?;
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-973, REQ-TC-1301
/// Backward SPFA propagating `lst` updates seeded at `{m, a}`; `None` on cycle or `est > lst`.
fn spfa_lst(
    (arcs, extra): (Arcs<'_>, (usize, usize, i32)),
    (est, lst): (&[i32], &mut [i32]),
    x: &mut Relax,
) -> Option<()> {
    x.seed((extra.0, extra.1));
    while let Some(v) = x.q.pop_front() {
        crate::effort::tick(1);
        x.in_q[v] = false;
        relax_lst_node(arcs, (v, extra), (est, lst, x))?;
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-973, REQ-TC-1301
/// Relax all incoming static, paired, and `extra` arcs of node `v` without allocation.
fn relax_lst_node(
    (fixed, _, pair_in): Arcs<'_>,
    (v, (m, a, off)): (usize, (usize, usize, i32)),
    (est, lst, x): (&[i32], &mut [i32], &mut Relax),
) -> Option<()> {
    let lv = lst[v];
    for &arc in fixed.ins(v) {
        relax_lst_one(lv, arc, (est, lst, x))?;
    }
    for &arc in &pair_in[v] {
        relax_lst_one(lv, arc, (est, lst, x))?;
    }
    if v == a {
        relax_lst_one(lv, (m, off), (est, lst, x))?;
    } else if v == m {
        relax_lst_one(lv, (a, -off), (est, lst, x))?;
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-973, REQ-TC-1301
/// Relax a single incoming arc `(u, w)` into `lv` during backward SPFA.
#[inline]
fn relax_lst_one(
    lv: i32,
    (u, w): (usize, i32),
    (est, lst, x): (&[i32], &mut [i32], &mut Relax),
) -> Option<()> {
    if lv - w < lst[u] {
        x.save((u, est[u], lst[u]));
        lst[u] = lv - w;
        x.push(u, est[u] <= lst[u])?;
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-970
/// Effective latency of `s.edges[ei]`, raising squaring `FMul(x, x)` edges from compute ops
/// to `clear_dist(MulOperandsFresh)` on SHARC+.
pub(super) fn edge_lat_eff(s: &Ims, ei: usize) -> i32 {
    let e = s.edges[ei];
    let cd = s.rows.cx.m.clear_dist(Hazard::MulOperandsFresh);
    if !e.data || e.dist != 0 || cd <= s.rows.cx.m.result_lat() {
        return e.lat;
    }
    if is_fresh_square_edge(&s.rows, e.from, e.to) {
        return e.lat.max(cd);
    }
    e.lat
}

// TRLC-LINKS: REQ-TC-970
/// Whether `(from, to)` feeds both operands of a squaring `FMul(x, x)` from compute op `from`.
fn is_fresh_square_edge(r: &Rows, from: usize, to: usize) -> bool {
    if r.is_load(from) {
        return false;
    }
    let dst = &r.cx.g.ops[to];
    if dst.kind != Kind::Compute(Opc::FMul) || dst.srcs.len() < 2 {
        return false;
    }
    dst.srcs[0] == dst.srcs[1] && r.cx.g.prod[dst.srcs[0]] == Some(from)
}

// TRLC-LINKS: REQ-TC-970
/// Propagate `MulOperandsFresh` squaring latencies across initial `MatchBounds`.
fn tighten_fresh_self_edges(s: &Ims, b: &mut MatchBounds) {
    let n = b.est.len();
    for _ in 0..n {
        if !relax_fresh_pass(s, b) {
            break;
        }
    }
}

// TRLC-LINKS: REQ-TC-970
/// Single Bellman-Ford pass relaxing `b` with `edge_lat_eff`; `true` on any change.
fn relax_fresh_pass(s: &Ims, b: &mut MatchBounds) -> bool {
    let mut changed = false;
    for (ei, e) in s.edges.iter().enumerate() {
        let w = b.fixed.w[ei];
        if b.est[e.from] + w > b.est[e.to] {
            b.est[e.to] = b.est[e.from] + w;
            changed = true;
        }
        if b.lst[e.to] - w < b.lst[e.from] {
            b.lst[e.from] = b.lst[e.to] - w;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-970
/// Rebuild full [`MatchBounds`] for an explicit list of active `pairs`.
fn rebuild_bounds((s, fixed): (&Ims, Rc<Fixed>), pairs: &[PairUnit]) -> Option<MatchBounds> {
    let mut b = MatchBounds::new(s, fixed);
    let empty_i: Vec<i32> = Vec::new();
    let mut used_a = vec![false; s.rows.cx.g.ops.len()];
    for p in pairs {
        if !try_relax_add(s, (&mut b, &empty_i, &used_a), (p.mul, p.alu, p.offset, -1)) {
            return None;
        }
        b.add_edge((p.mul, p.alu), p.offset);
        used_a[p.alu] = true;
    }
    Some(b)
}

// TRLC-LINKS: REQ-TC-911
/// Compute exact tight `(est, lst)` for `s` plus the active pair equality constraints `pairs`.
pub(super) fn compute_pair_bounds(s: &Ims, pairs: &[PairUnit]) -> Option<(Vec<i32>, Vec<i32>)> {
    let b = rebuild_bounds((s, Rc::new(Fixed::new(s, (&[], &[])))), pairs)?;
    Some((b.est, b.lst))
}
