// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Pre-matched composite `(Mul, Alu)` pair-unit placement under `KSYN_SWING` (REQ-TC-911):
//! uses the `optMF` half partition to bind compatible `(Mul, Alu)` ops into atomic pair
//! units (`t[alu] == t[mul] + k * II`, `k in {0, +1, -1}`) verified cycle-free by SPFA,
//! schedules each pair unit as one item through cone-wave + composite IMS eviction, and
//! unpacks a pair only via a bounded deterministic repair when a recurrence or guard forbids
//! a common row.

use std::collections::{BTreeSet, VecDeque};

use super::orient::{fits_pref, half_ops_consistent, pair_self_ok};
use super::wave;
use crate::ims::{Ims, GUARD_COST, HAZARD_COST, NARROW_COST, REVISIT_COST};
use crate::ir::{Kind, Unit};
use crate::prep::Ctx;
use crate::rows::Rows;

/// Maximum deterministic pair-unpack retries per candidate attempt.
const MAX_UNPACK: usize = 2;
/// Composite IMS eviction budget multiplier per op (bounded deterministic effort).
const PAIR_BUDGET: usize = 15;

/// One pre-matched composite `(Mul, Alu)` pair unit: `t[alu] == t[mul] + offset`, where
/// `offset` is `0`, `+ii`, or `-ii` so both ops share one modulo row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PairUnit {
    pub mul: usize,
    pub alu: usize,
    pub offset: i32,
}

/// Incremental constraint graph `(est, lst, extra_outs, extra_ins)` used during pair matching.
struct MatchBounds {
    est: Vec<i32>,
    lst: Vec<i32>,
    pair_out: Vec<Vec<(usize, i32)>>,
    pair_in: Vec<Vec<(usize, i32)>>,
}

/// Mutable state of pair matching: chosen pairs, half op lists, and used ALU flags.
struct MatchState {
    pairs: Vec<PairUnit>,
    chosen_m: Vec<usize>,
    chosen_a: Vec<usize>,
    used_a: Vec<bool>,
    bounds: MatchBounds,
}

/// Composite leader/partner lookup tables `(is_leader, partner_and_offset)`.
type PartnerMap<'a> = (&'a [bool], &'a [Option<(usize, i32)>]);

/// Composite unit scheduler wrapping `Ims` with atomic `(Mul, Alu)` pair bindings.
struct PairSched<'i, 'c, 'a> {
    s: &'i mut Ims<'c, 'a>,
    partner: Vec<Option<(usize, i32)>>,
    leader: Vec<bool>,
    est: Vec<i32>,
    lst: Vec<i32>,
    evicted: Vec<u32>,
    rank: Vec<usize>,
    budget: usize,
    stuck: Option<usize>,
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912
/// Schedule `s` using pre-matched composite `(Mul, Alu)` pair units derived from `opt_pref`,
/// with bounded deterministic pair-unpack repair on recurrence/guard conflicts.
pub(crate) fn run(
    s: &mut Ims,
    cone_order: &[usize],
    (opt_pref, margin, cone_first): (&[u16], i32, bool),
) -> bool {
    let cone_rank = wave::build_cone_rank(&s.rows, cone_order);
    let mut pairs = match_units(s, opt_pref, &cone_rank);
    if pairs.is_empty() {
        return false;
    }
    for attempt in 0..=MAX_UNPACK {
        clear_rows(&mut s.rows);
        if !wave::place_anchor(s) {
            return false;
        }
        let Some((est, lst)) = compute_pair_bounds(s, &pairs) else {
            return false;
        };
        let (ok, victim) =
            run_one_attempt(s, (&pairs, &est, &lst), (&cone_rank, margin, cone_first));
        if ok {
            return wave::finish_schedule(s);
        }
        if attempt == MAX_UNPACK || !unpack_one(&mut pairs, victim) {
            return false;
        }
    }
    false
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

// TRLC-LINKS: REQ-TC-911
/// Execute one composite compute-first wave + composite IMS eviction attempt; returns
/// `(ok, victim)` where `victim` is a deterministic pair index to unpack on failure.
fn run_one_attempt(
    s: &mut Ims,
    (pairs, est, lst): (&[PairUnit], &[i32], &[i32]),
    (cone_rank, margin, cone_first): (&[usize], i32, bool),
) -> (bool, Option<usize>) {
    let mut ps = PairSched::new(s, pairs, (est.to_vec(), lst.to_vec()));
    ps.compute_first_wave(cone_rank, (margin, cone_first));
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

// TRLC-LINKS: REQ-TC-911, REQ-TC-912
/// Pre-match compatible `(Mul, Alu)` pair units under `opt_pref` in two deterministic phases:
/// same-stage (`offset = 0`) first for cone locality, then cross-stage (`±II`) for trunk/tree pairs.
pub(super) fn match_units(s: &Ims, opt_pref: &[u16], cone_rank: &[usize]) -> Vec<PairUnit> {
    let (muls, alus) = collect_packable(&s.rows, opt_pref);
    let target = muls.len().min(alus.len());
    if target == 0 {
        return Vec::new();
    }
    let mut st = MatchState::new(s);
    match_same_stage(s, (&muls, &alus, cone_rank), &mut st);
    if st.pairs.len() < target && s.rows.p.stages >= 2 {
        match_cross_stage(s, (&muls, &alus), &mut st);
    }
    st.pairs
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

/// Symmetric MRV matching workspace over packable `(muls, alus)` at `offset = 0`.
struct MrvWork<'a> {
    muls: &'a [usize],
    alus: &'a [usize],
    used_m: Vec<bool>,
    used_a: Vec<bool>,
    dead_m: Vec<bool>,
    dead_a: Vec<bool>,
    rej: Vec<Vec<bool>>,
}

// TRLC-LINKS: REQ-TC-911
/// Phase 1: symmetric Minimum-Remaining-Values (MRV) matching at `offset = 0` (most-constrained
/// Mul or Alu first) so early-trunk Muls and late-tree ALUs claim their scarce partners first.
fn match_same_stage(
    s: &Ims,
    (muls, alus, cone_rank): (&[usize], &[usize], &[usize]),
    st: &mut MatchState,
) {
    let mut w = MrvWork::new(muls, alus);
    let target = muls.len().min(alus.len());
    while st.pairs.len() < target {
        let Some((is_mul, idx)) = w.pick_most_constrained(s, &st.bounds) else {
            break;
        };
        if is_mul {
            w.match_mul_idx(s, (idx, cone_rank), st);
        } else {
            w.match_alu_idx(s, (idx, cone_rank), st);
        }
    }
}

impl<'a> MrvWork<'a> {
    // TRLC-LINKS: REQ-TC-911
    /// Allocate MRV tracking arrays for `(muls, alus)`.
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

    // TRLC-LINKS: REQ-TC-911
    /// Whether `(muls[mi], alus[ai])` is still available and passes O(1) `offset = 0` prefilter.
    fn edge_open(&self, s: &Ims, b: &MatchBounds, (mi, ai): (usize, usize)) -> bool {
        let free = !self.used_m[mi] && !self.used_a[ai] && !self.rej[mi][ai];
        free && prefilter_pair(s, (self.muls[mi], self.alus[ai], 0), b)
    }

    // TRLC-LINKS: REQ-TC-911
    /// Count currently open partners of Mul index `mi`.
    fn mul_deg(&self, s: &Ims, b: &MatchBounds, mi: usize) -> usize {
        (0..self.alus.len())
            .filter(|&ai| self.edge_open(s, b, (mi, ai)))
            .count()
    }

    // TRLC-LINKS: REQ-TC-911
    /// Count currently open partners of Alu index `ai`.
    fn alu_deg(&self, s: &Ims, b: &MatchBounds, ai: usize) -> usize {
        (0..self.muls.len())
            .filter(|&mi| self.edge_open(s, b, (mi, ai)))
            .count()
    }

    // TRLC-LINKS: REQ-TC-911
    /// Pick the unused non-dead Mul or Alu with the fewest open partners (`None` when exhausted);
    /// matches constrained ops (`deg <= 8`) first, then advances horizontally by `est`.
    fn pick_most_constrained(&mut self, s: &Ims, b: &MatchBounds) -> Option<(bool, usize)> {
        let m = self.pick_best_mul(s, b);
        let a = self.pick_best_alu(s, b);
        match (m, a) {
            (Some((km, _mi)), Some((ka, ai))) if ka < km => Some((false, ai)),
            (Some((_, mi)), _) => Some((true, mi)),
            (None, Some((_, ai))) => Some((false, ai)),
            (None, None) => None,
        }
    }

    // TRLC-LINKS: REQ-TC-911
    /// Best unmatched Mul key `(not_scarce, deg_or_neg_lst, deg, op)` for height-aligned MRV.
    fn pick_best_mul(
        &mut self,
        s: &Ims,
        b: &MatchBounds,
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
            let m = self.muls[mi];
            let pri = if deg <= 8 { deg as i32 } else { -b.lst[m] };
            let key = (deg > 8, pri, deg, m);
            if best.is_none_or(|(bk, _)| key < bk) {
                best = Some((key, mi));
            }
        }
        best
    }

    // TRLC-LINKS: REQ-TC-911
    /// Best unmatched Alu key `(not_scarce, deg_or_neg_lst, deg, op)` for height-aligned MRV.
    fn pick_best_alu(
        &mut self,
        s: &Ims,
        b: &MatchBounds,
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
            let a = self.alus[ai];
            let pri = if deg <= 8 { deg as i32 } else { -b.lst[a] };
            let key = (deg > 8, pri, deg, a);
            if best.is_none_or(|(bk, _)| key < bk) {
                best = Some((key, ai));
            }
        }
        best
    }

    // TRLC-LINKS: REQ-TC-911
    /// Match Mul `muls[mi]` with its closest-height (`lst`) compatible Alu.
    fn match_mul_idx(&mut self, s: &Ims, (mi, cone_rank): (usize, &[usize]), st: &mut MatchState) {
        let m = self.muls[mi];
        let mut cands: Vec<(usize, usize)> = (0..self.alus.len())
            .filter(|&ai| self.edge_open(s, &st.bounds, (mi, ai)))
            .map(|ai| (self.alu_deg(s, &st.bounds, ai), ai))
            .collect();
        cands.sort_by_key(|&(deg, ai)| {
            let a = self.alus[ai];
            let dl = (st.bounds.lst[a] - st.bounds.lst[m]).abs();
            let de = (st.bounds.est[a] - st.bounds.est[m]).abs();
            let dc = (cone_rank[a] as isize - cone_rank[m] as isize).abs();
            (dl, deg, de, dc, a)
        });
        for (_, ai) in cands {
            if commit_match(s, (m, self.alus[ai], 0), st) {
                self.used_m[mi] = true;
                self.used_a[ai] = true;
                return;
            }
            self.rej[mi][ai] = true;
        }
        self.dead_m[mi] = true;
    }

    // TRLC-LINKS: REQ-TC-911
    /// Match Alu `alus[ai]` with its closest-height (`lst`) compatible Mul.
    fn match_alu_idx(&mut self, s: &Ims, (ai, cone_rank): (usize, &[usize]), st: &mut MatchState) {
        let a = self.alus[ai];
        let mut cands: Vec<(usize, usize)> = (0..self.muls.len())
            .filter(|&mi| self.edge_open(s, &st.bounds, (mi, ai)))
            .map(|mi| (self.mul_deg(s, &st.bounds, mi), mi))
            .collect();
        cands.sort_by_key(|&(deg, mi)| {
            let m = self.muls[mi];
            let dl = (st.bounds.lst[m] - st.bounds.lst[a]).abs();
            let de = (st.bounds.est[m] - st.bounds.est[a]).abs();
            let dc = (cone_rank[m] as isize - cone_rank[a] as isize).abs();
            (dl, deg, de, dc, m)
        });
        for (_, mi) in cands {
            if commit_match(s, (self.muls[mi], a, 0), st) {
                self.used_m[mi] = true;
                self.used_a[ai] = true;
                return;
            }
            self.rej[mi][ai] = true;
        }
        self.dead_a[ai] = true;
    }
}

// TRLC-LINKS: REQ-TC-911
/// Phase 2: match remaining unmatched trunk Muls with late ALUs (or vice versa) at `±II`.
fn match_cross_stage(s: &Ims, (muls, alus): (&[usize], &[usize]), st: &mut MatchState) {
    let ii = s.rows.ii;
    let paired_m: BTreeSet<usize> = st.pairs.iter().map(|p| p.mul).collect();
    let mut rem_m: Vec<usize> = muls
        .iter()
        .copied()
        .filter(|m| !paired_m.contains(m))
        .collect();
    rem_m.sort_by_key(|&m| (s.est[m], m));
    for m in rem_m {
        if !try_match_cross_mul((s, alus), (m, ii), st) {
            try_match_cross_mul((s, alus), (m, -ii), st);
        }
    }
}

// TRLC-LINKS: REQ-TC-911
/// Try matching `m` at cross-stage `off` (`+ii` or `-ii`) with remaining unmatched ALUs.
fn try_match_cross_mul(
    (s, alus): (&Ims, &[usize]),
    (m, off): (usize, i32),
    st: &mut MatchState,
) -> bool {
    let mut cands: Vec<usize> = alus
        .iter()
        .copied()
        .filter(|&a| !st.used_a[a] && prefilter_pair(s, (m, a, off), &st.bounds))
        .collect();
    if off > 0 {
        cands.sort_by_key(|&a| (std::cmp::Reverse(st.bounds.est[a]), a));
    } else {
        cands.sort_by_key(|&a| (st.bounds.est[a], a));
    }
    for a in cands {
        if commit_match(s, (m, a, off), st) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912
/// O(1) feasibility prefilter for candidate pair `(m, a, off)` before running SPFA.
fn prefilter_pair(s: &Ims, (m, a, off): (usize, usize, i32), b: &MatchBounds) -> bool {
    if b.est[m] + off > b.lst[a] || b.est[a] - off > b.lst[m] {
        return false;
    }
    let cx = s.rows.cx;
    let bad_anc = match off.cmp(&0) {
        std::cmp::Ordering::Equal => is_anc(cx, m, a) || is_anc(cx, a, m),
        std::cmp::Ordering::Greater => is_anc(cx, a, m),
        std::cmp::Ordering::Less => is_anc(cx, m, a),
    };
    !bad_anc && pair_self_ok(&s.rows, (m, a))
}

// TRLC-LINKS: REQ-TC-911
/// O(1) bitset check: whether `p` is a same-iteration ancestor of `o` in `cx`.
fn is_anc(cx: &Ctx, p: usize, o: usize) -> bool {
    (cx.anc[o][p / 64] & (1u64 << (p % 64))) != 0
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912
/// Verify global half-2-colorability and incremental SPFA feasibility, committing `(m, a, off)`.
fn commit_match(s: &Ims, (m, a, off): (usize, usize, i32), st: &mut MatchState) -> bool {
    if !halves_allow_pair(&s.rows, (&st.chosen_m, &st.chosen_a), (m, a)) {
        return false;
    }
    let Some((est, lst)) = try_relax_add(s, &st.bounds, (m, a, off)) else {
        return false;
    };
    st.bounds.est = est;
    st.bounds.lst = lst;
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
/// Check that adding `m` to Mul-half and `a` to Alu-half preserves global 2-colorability.
fn halves_allow_pair(r: &Rows, (cm, ca): (&[usize], &[usize]), (m, a): (usize, usize)) -> bool {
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
    // TRLC-LINKS: REQ-TC-911
    /// Initialize incremental constraint bounds from `s`.
    fn new(s: &Ims) -> Self {
        let n = s.rows.cx.g.ops.len();
        Self {
            est: s.est.clone(),
            lst: s.lst.clone(),
            pair_out: vec![Vec::new(); n],
            pair_in: vec![Vec::new(); n],
        }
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
    fn new(s: &Ims) -> Self {
        let n = s.rows.cx.g.ops.len();
        Self {
            pairs: Vec::new(),
            chosen_m: Vec::new(),
            chosen_a: Vec::new(),
            used_a: vec![false; n],
            bounds: MatchBounds::new(s),
        }
    }
}

// TRLC-LINKS: REQ-TC-911
/// Incrementally relax `(est, lst)` with candidate equality `t[a] == t[m] + off` via SPFA;
/// returns `None` on any positive-weight cycle or `est > lst` violation.
fn try_relax_add(
    s: &Ims,
    b: &MatchBounds,
    (m, a, off): (usize, usize, i32),
) -> Option<(Vec<i32>, Vec<i32>)> {
    let mut est = b.est.clone();
    let mut lst = b.lst.clone();
    est[a] = est[a].max(est[m] + off);
    est[m] = est[m].max(est[a] - off);
    lst[m] = lst[m].min(lst[a] - off);
    lst[a] = lst[a].min(lst[m] + off);
    if est[m] > lst[m] || est[a] > lst[a] {
        return None;
    }
    spfa_est((s, b), (m, a, off), (&mut est, &lst))?;
    spfa_lst((s, b), (m, a, off), (&est, &mut lst))?;
    Some((est, lst))
}

// TRLC-LINKS: REQ-TC-911
/// Forward SPFA propagating `est` updates seeded at `{m, a}`; `None` on cycle or `est > lst`.
fn spfa_est(
    (s, b): (&Ims, &MatchBounds),
    extra: (usize, usize, i32),
    (est, lst): (&mut [i32], &[i32]),
) -> Option<()> {
    let mut sp = init_spfa(est.len(), (extra.0, extra.1));
    while let Some(u) = sp.0.pop_front() {
        sp.1[u] = false;
        let arcs = out_arcs((s, b), u, extra);
        relax_est_arcs((est[u], &arcs), (est, lst), &mut sp)?;
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-911
/// Relax outgoing arcs of one node during forward SPFA.
fn relax_est_arcs(
    (eu, arcs): (i32, &[(usize, i32)]),
    (est, lst): (&mut [i32], &[i32]),
    sp: &mut (VecDeque<usize>, Vec<bool>, Vec<usize>),
) -> Option<()> {
    for &(v, w) in arcs {
        if eu + w > est[v] {
            est[v] = eu + w;
            push_spfa(v, est[v] <= lst[v], (&mut sp.0, &mut sp.1, &mut sp.2))?;
        }
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-911
/// Backward SPFA propagating `lst` updates seeded at `{m, a}`; `None` on cycle or `est > lst`.
fn spfa_lst(
    (s, b): (&Ims, &MatchBounds),
    extra: (usize, usize, i32),
    (est, lst): (&[i32], &mut [i32]),
) -> Option<()> {
    let mut sp = init_spfa(lst.len(), (extra.0, extra.1));
    while let Some(v) = sp.0.pop_front() {
        sp.1[v] = false;
        let arcs = in_arcs((s, b), v, extra);
        relax_lst_arcs((lst[v], &arcs), (est, lst), &mut sp)?;
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-911
/// Relax incoming arcs of one node during backward SPFA.
fn relax_lst_arcs(
    (lv, arcs): (i32, &[(usize, i32)]),
    (est, lst): (&[i32], &mut [i32]),
    sp: &mut (VecDeque<usize>, Vec<bool>, Vec<usize>),
) -> Option<()> {
    for &(u, w) in arcs {
        if lv - w < lst[u] {
            lst[u] = lv - w;
            push_spfa(u, est[u] <= lst[u], (&mut sp.0, &mut sp.1, &mut sp.2))?;
        }
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-911
/// Seed SPFA queue and tracking buffers with endpoints `(m, a)`.
fn init_spfa(n: usize, (m, a): (usize, usize)) -> (VecDeque<usize>, Vec<bool>, Vec<usize>) {
    let mut q = VecDeque::with_capacity(n);
    let mut in_q = vec![false; n];
    let vis = vec![0usize; n];
    q.push_back(m);
    in_q[m] = true;
    if a != m {
        q.push_back(a);
        in_q[a] = true;
    }
    (q, in_q, vis)
}

// TRLC-LINKS: REQ-TC-911
/// Enqueue `v` in SPFA after a relaxation step, failing on `est > lst` or `> n` visits (cycle).
fn push_spfa(
    v: usize,
    ok: bool,
    (q, in_q, vis): (&mut VecDeque<usize>, &mut [bool], &mut [usize]),
) -> Option<()> {
    if !ok {
        return None;
    }
    if !in_q[v] {
        vis[v] += 1;
        if vis[v] > in_q.len() {
            return None;
        }
        in_q[v] = true;
        q.push_back(v);
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-911
/// Outgoing weighted arcs `(to, lat - dist * II)` of `u` including pair edges and `extra`.
fn out_arcs(
    (s, b): (&Ims, &MatchBounds),
    u: usize,
    (m, a, off): (usize, usize, i32),
) -> Vec<(usize, i32)> {
    let ii = s.rows.ii;
    let mut out: Vec<(usize, i32)> = s.outs[u]
        .iter()
        .map(|&ei| {
            let e = s.edges[ei];
            (e.to, e.lat - e.dist as i32 * ii)
        })
        .collect();
    out.extend_from_slice(&b.pair_out[u]);
    if u == m {
        out.push((a, off));
    } else if u == a {
        out.push((m, -off));
    }
    out
}

// TRLC-LINKS: REQ-TC-911
/// Incoming weighted arcs `(from, lat - dist * II)` of `v` including pair edges and `extra`.
fn in_arcs(
    (s, b): (&Ims, &MatchBounds),
    v: usize,
    (m, a, off): (usize, usize, i32),
) -> Vec<(usize, i32)> {
    let ii = s.rows.ii;
    let mut inc: Vec<(usize, i32)> = s.ins[v]
        .iter()
        .map(|&ei| {
            let e = s.edges[ei];
            (e.from, e.lat - e.dist as i32 * ii)
        })
        .collect();
    inc.extend_from_slice(&b.pair_in[v]);
    if v == a {
        inc.push((m, off));
    } else if v == m {
        inc.push((a, -off));
    }
    inc
}

// TRLC-LINKS: REQ-TC-911
/// Compute exact tight `(est, lst)` for `s` plus the active pair equality constraints `pairs`.
fn compute_pair_bounds(s: &Ims, pairs: &[PairUnit]) -> Option<(Vec<i32>, Vec<i32>)> {
    let mut b = MatchBounds::new(s);
    for p in pairs {
        let (est, lst) = try_relax_add(s, &b, (p.mul, p.alu, p.offset))?;
        b.est = est;
        b.lst = lst;
        b.add_edge((p.mul, p.alu), p.offset);
    }
    Some((b.est, b.lst))
}

impl<'i, 'c, 'a> PairSched<'i, 'c, 'a> {
    // TRLC-LINKS: REQ-TC-911
    /// Build a composite unit scheduler over `s` with active `pairs` and tight `(est, lst)`.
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
        Self {
            s,
            partner,
            leader,
            est,
            lst,
            evicted: vec![0; n],
            rank,
            budget: 0,
            stuck: None,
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

    // TRLC-LINKS: REQ-TC-911
    /// Stage offset `k` (`0`, `+1`, or `-1`) of node `o` relative to its leader.
    fn stage_off(&self, o: usize) -> i32 {
        let node = self.s.rows.node_of(o).0;
        if self.leader[node] {
            return 0;
        }
        self.partner[node].map_or(0, |p| -p.1 / self.s.rows.ii)
    }

    // TRLC-LINKS: REQ-TC-911
    /// Tight dynamic `[lo, hi]` window for leader unit `u` across both ops if paired.
    fn unit_window(&self, u: usize) -> (i32, i32) {
        let (lo, hi) = self.s.window(u);
        let (mut lo, mut hi) = (lo.max(self.est[u]), hi.min(self.lst[u]));
        if let Some((a, off)) = self.partner[u] {
            let (la, ha) = self.s.window(a);
            lo = lo.max(la - off).max(self.est[a] - off);
            hi = hi.min(ha - off).min(self.lst[a] - off);
        }
        (lo, hi)
    }

    // TRLC-LINKS: REQ-TC-911
    /// Whether leader unit `u` fits atomically at `t` (fast O(1) compute-empty check first;
    /// global pair consistency was already verified during `match_units`).
    fn unit_fits(&self, u: usize, t: i32) -> bool {
        let lim = self.s.limit();
        let Some((a, off)) = self.partner[u] else {
            return self.s.rows.fits(u, t);
        };
        let ta = t + off;
        if ta < 0 || ta > lim {
            return false;
        }
        let r = &self.s.rows;
        let sl = r.mrt.at(t);
        if sl.mul.is_some() || !sl.alu_open() || !sl.compute_free() {
            return false;
        }
        r.fits(u, t) && r.fits(a, ta)
    }

    // TRLC-LINKS: REQ-TC-911
    /// Atomically place leader unit `u` at `t` (rolling back `u` if follower fails).
    fn unit_put(&mut self, u: usize, t: i32) -> bool {
        let Some((a, off)) = self.partner[u] else {
            return self.s.rows.put(u, t);
        };
        let ta = t + off;
        if ta < 0 || ta > self.s.limit() || !self.s.rows.put(u, t) {
            return false;
        }
        if self.s.rows.put(a, ta) {
            return true;
        }
        self.s.rows.take(u);
        false
    }

    // TRLC-LINKS: REQ-TC-911
    /// Atomically remove leader unit `u` (and its paired follower if present) from `Rows`.
    fn unit_take(&mut self, u: usize) {
        self.s.rows.take(u);
        if let Some((a, _)) = self.partner[u] {
            self.s.rows.take(a);
        }
    }

    // TRLC-LINKS: REQ-TC-911
    /// Three-phase compute-first wave over composite units: (1) pack compute/non-mem units
    /// forward in cone-local or critical-path (`lst`) order with zero store-drain gaps,
    /// (2) place stores and guard forward on free bus/call rows, (3) place loads backward
    /// just-in-time before their consumers.
    fn compute_first_wave(&mut self, cone_rank: &[usize], (margin, cone_first): (i32, bool)) {
        self.place_compute_phase(cone_rank, (margin, cone_first));
        self.place_stores_and_guard();
        self.place_loads_backward(cone_rank, margin);
    }

    // TRLC-LINKS: REQ-TC-911
    /// Starting row for forward compute/store phases: aligned with guarded loads when anchored,
    /// or `ii / 2` when unanchored so loads have full pre-compute bus headroom.
    fn wave_start(&self) -> i32 {
        let ii = self.s.rows.ii;
        match self.s.anchor {
            Some(tg) => (tg - ii + 1).max(0),
            None => ii / 2,
        }
    }

    // TRLC-LINKS: REQ-TC-911
    /// Place all fitting leaders in `ready` on row `t` and remove placed entries from `left`.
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
    /// Phase 1: place all compute/non-mem leader units forward in cone-local or `lst` order.
    fn place_compute_phase(&mut self, cone_rank: &[usize], (margin, cone_first): (i32, bool)) {
        let mut left: Vec<usize> = self
            .unplaced_leaders()
            .into_iter()
            .filter(|&u| self.is_compute_unit(u))
            .collect();
        for t in self.wave_start()..=self.s.limit() {
            if left.is_empty() {
                break;
            }
            let mut ready: Vec<(bool, usize, i32, i32, usize)> = left
                .iter()
                .copied()
                .filter(|&u| self.compute_preds_placed(u))
                .filter_map(|u| self.compute_ready_key(u, (t, margin, cone_first), cone_rank))
                .collect();
            ready.sort_unstable();
            let ops: Vec<usize> = ready.into_iter().map(|x| x.4).collect();
            self.place_ready_at(t, &ops, &mut left);
        }
    }

    // TRLC-LINKS: REQ-TC-911
    /// Sort key for a Phase-1 compute leader unit `u` eligible at row `t`.
    fn compute_ready_key(
        &self,
        u: usize,
        (t, margin, cone_first): (i32, i32, bool),
        cone_rank: &[usize],
    ) -> Option<(bool, usize, i32, i32, usize)> {
        let (lo, hi) = self.unit_window(u);
        if t < lo || t > hi {
            return None;
        }
        let cr = self.partner[u].map_or(cone_rank[u], |(a, _)| cone_rank[u].min(cone_rank[a]));
        if cone_first {
            Some((hi - t > margin, cr, self.lst[u], self.est[u], u))
        } else {
            Some((false, 0, self.lst[u], self.est[u], u))
        }
    }

    // TRLC-LINKS: REQ-TC-911
    /// Phase 2: place stores and unanchored guard forward as soon as compute producers finish.
    fn place_stores_and_guard(&mut self) {
        let mut left: Vec<usize> = self
            .unplaced_leaders()
            .into_iter()
            .filter(|&u| !self.s.rows.is_load(u))
            .collect();
        for t in self.wave_start()..=self.s.limit() {
            if left.is_empty() {
                break;
            }
            let mut ready: Vec<(u8, i32, usize)> = left
                .iter()
                .copied()
                .filter(|&u| self.non_load_preds_placed(u))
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

    // TRLC-LINKS: REQ-TC-911
    /// Phase 3: place remaining loads backward just-in-time before their consumers, placing
    /// single-bus (`DM`/`PM`-pinned) loads before `any`-bus loads so flexible loads take `PM`.
    fn place_loads_backward(&mut self, cone_rank: &[usize], margin: i32) {
        let mut left: Vec<usize> = self
            .unplaced_leaders()
            .into_iter()
            .filter(|&u| self.s.rows.is_load(u))
            .collect();
        for t in (0..=self.s.limit()).rev() {
            if left.is_empty() {
                break;
            }
            let mut ready: Vec<(bool, bool, std::cmp::Reverse<i32>, usize, usize)> = left
                .iter()
                .copied()
                .filter_map(|u| self.load_ready_key(u, (t, margin), cone_rank))
                .collect();
            ready.sort_unstable();
            let ops: Vec<usize> = ready.into_iter().map(|x| x.4).collect();
            self.place_ready_at(t, &ops, &mut left);
        }
    }

    // TRLC-LINKS: REQ-TC-911
    /// Sort key for a load `u` eligible at row `t`: urgent first, pinned-bus before `any`-bus.
    fn load_ready_key(
        &self,
        u: usize,
        (t, margin): (i32, i32),
        cone_rank: &[usize],
    ) -> Option<(bool, bool, std::cmp::Reverse<i32>, usize, usize)> {
        let (lo, hi) = self.unit_window(u);
        if t < lo || t > hi {
            return None;
        }
        let cx = self.s.rows.cx;
        let flex = crate::rows::region_of(cx, u)
            .is_some_and(|r| cx.d.regions[r].bus == crate::desc::Bus::Any);
        Some((
            t - lo > margin,
            flex,
            std::cmp::Reverse(lo),
            usize::MAX - cone_rank[u],
            u,
        ))
    }

    // TRLC-LINKS: REQ-TC-911
    /// Whether leader unit `u` belongs to Phase 1 (not a load, store, or call/guard).
    fn is_compute_unit(&self, u: usize) -> bool {
        let cx = self.s.rows.cx;
        !self.s.rows.is_load(u)
            && !matches!(cx.g.ops[u].kind, Kind::Store { .. })
            && cx.unit(u) != Unit::Call
    }

    // TRLC-LINKS: REQ-TC-911
    /// Whether every Phase-1 incoming folded predecessor of leader `u` is already placed.
    fn compute_preds_placed(&self, u: usize) -> bool {
        if !self.op_compute_preds_placed(u, u) {
            return false;
        }
        self.partner[u].is_none_or(|(a, _)| self.op_compute_preds_placed(a, u))
    }

    // TRLC-LINKS: REQ-TC-911
    /// Check incoming Phase-1 folded precedence edges to `op` belonging to leader `u`.
    fn op_compute_preds_placed(&self, op: usize, u: usize) -> bool {
        let dst_off = self.stage_off(op);
        for &ei in &self.s.ins[op] {
            let e = self.s.edges[ei];
            let src = self.leader_of(e.from);
            let eff_dist = e.dist as i32 + dst_off - self.stage_off(e.from);
            if src == u || e.lat < 0 || eff_dist > 0 {
                continue;
            }
            if self.is_compute_unit(src) && self.s.rows.t[src].is_none() {
                return false;
            }
        }
        true
    }

    // TRLC-LINKS: REQ-TC-911
    /// List of currently unplaced composite leader units.
    fn unplaced_leaders(&self) -> Vec<usize> {
        let n = self.s.rows.cx.g.ops.len();
        (0..n)
            .filter(|&u| self.leader[u] && self.s.rows.t[u].is_none())
            .collect()
    }

    // TRLC-LINKS: REQ-TC-911
    /// Whether every non-load incoming folded predecessor of leader `u` is placed.
    fn non_load_preds_placed(&self, u: usize) -> bool {
        if !self.op_non_load_preds_placed(u, u) {
            return false;
        }
        self.partner[u].is_none_or(|(a, _)| self.op_non_load_preds_placed(a, u))
    }

    // TRLC-LINKS: REQ-TC-911
    /// Check non-load incoming folded precedence edges to `op` belonging to leader `u`.
    fn op_non_load_preds_placed(&self, op: usize, u: usize) -> bool {
        let dst_off = self.stage_off(op);
        for &ei in &self.s.ins[op] {
            let e = self.s.edges[ei];
            let src = self.leader_of(e.from);
            let eff_dist = e.dist as i32 + dst_off - self.stage_off(e.from);
            if src == u || e.lat < 0 || eff_dist > 0 {
                continue;
            }
            if !self.s.rows.is_load(src) && self.s.rows.t[src].is_none() {
                return false;
            }
        }
        true
    }

    // TRLC-LINKS: REQ-TC-911
    /// Composite IMS eviction over all leader units left unplaced by `compute_first_wave`.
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

    // TRLC-LINKS: REQ-TC-911
    /// Place one unplaced leader unit `u`, evicting blockers atomically as leader units;
    /// prefers cheap memory-bus evictions over delaying placed compute readers.
    fn step(&mut self, u: usize, queue: &mut BTreeSet<(usize, usize)>) -> bool {
        let (lo, hi) = self.unit_window(u);
        let top = self.lst[u].min(lo + self.s.rows.ii - 1);
        let hi = hi.min(top);
        let back = self.partner[u].is_none() && self.s.read_placed(u);
        let free = self.unit_free_row(u, (lo, hi, top), back);
        let t = free.unwrap_or_else(|| self.unit_forced(u, (lo, top)));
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
    /// Clear blockers (if forced), place leader `u` at `t`, and re-queue any broken neighbors.
    fn commit_step(
        &mut self,
        u: usize,
        (t, is_free): (i32, bool),
        queue: &mut BTreeSet<(usize, usize)>,
    ) {
        if (is_free || self.unit_clear(u, t, queue)) && self.unit_put(u, t) {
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
    /// First free row for leader unit `u` in `lo..=top` (or last in `lo..=hi` for loads).
    fn unit_free_row(&self, u: usize, (lo, hi, top): (i32, i32, i32), back: bool) -> Option<i32> {
        if self.partner[u].is_none() && !back {
            if let Some(t) = wave::partner_fit(&self.s.rows, u, (lo, hi, top)) {
                return Some(t);
            }
        }
        if back {
            (lo..=hi).rev().find(|&t| self.unit_fits(u, t))
        } else {
            (lo..=top).find(|&t| self.unit_fits(u, t))
        }
    }

    // TRLC-LINKS: REQ-TC-911
    /// Lowest eviction-cost row in `lo..=top` for leader unit `u`.
    fn unit_forced(&self, u: usize, (lo, top): (i32, i32)) -> i32 {
        (lo..=top.max(lo))
            .min_by_key(|&t| (self.unit_cost(u, t), t))
            .unwrap_or(lo)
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
        out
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
