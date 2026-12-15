// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Incremental cyclic live-register tracking, contracted supernode min-live ordering, and
//! load-wait tightening for composite pair-unit scheduling (REQ-TC-970, REQ-TC-971, REQ-TC-972).

use std::collections::BTreeSet;

use super::wave;
use crate::ims::{early, Ims};
use crate::ir::{Kind, Unit};
use crate::mrt::Bus;
use crate::rows::Rows;

/// Composite leader/partner lookup tables `(is_leader, partner_and_offset)`.
pub(super) type PartnerMap<'a> = (&'a [bool], &'a [Option<(usize, i32)>]);

/// Contracted intra-iteration (`eff_dist <= 0`) DAG over non-load composite leader units.
pub(super) struct SuperDag {
    pub(super) nodes: Vec<usize>,
    pub(super) preds: Vec<Vec<usize>>,
    pub(super) succs: Vec<Vec<usize>>,
    pub(super) srcs: Vec<Vec<usize>>,
    pub(super) dsts: Vec<Vec<usize>>,
}

/// Incremental cyclic live-register occupancy across modulo rows `0..ii` (`REQ-TC-971`).
pub(super) struct LiveTracker {
    ii: i32,
    file_cap: u16,
    live: Vec<u16>,
    span: Vec<Option<(i32, i32)>>,
}

/// Incremental live-register cost `(over_cap_excess, at_cap_hits, added_cycles)` for a row.
pub(super) type RowLiveCost = (u32, u32, i32);

impl LiveTracker {
    // TRLC-LINKS: REQ-TC-971
    /// Build an empty live tracker initialized from any already-placed ops in `s`.
    pub(super) fn new(s: &Ims) -> Self {
        let ii = s.rows.ii;
        let file_cap = (16 - s.rows.cx.pinned.count_ones()) as u16;
        let nv = s.rows.cx.g.prod.len();
        let mut lt = Self {
            ii,
            file_cap,
            live: vec![0; ii as usize],
            span: vec![None; nv],
        };
        lt.rebuild(s);
        lt
    }

    // TRLC-LINKS: REQ-TC-971
    /// Recompute exact live counts across all values from current placements in `s`.
    pub(super) fn rebuild(&mut self, s: &Ims) {
        self.live.fill(0);
        for v in 0..self.span.len() {
            let sp = val_span(s, v, None);
            self.span[v] = sp;
            if let Some(iv) = sp {
                add_interval(&mut self.live, (self.ii, iv, 1));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-971
    /// Incrementally update `live` and `span` for every value touched by leader `u` (and partner).
    pub(super) fn sync_unit(&mut self, s: &Ims, u: usize, partner: Option<(usize, i32)>) {
        for v in touched_values(&s.rows, u, partner) {
            let next = val_span(s, v, None);
            if next == self.span[v] {
                continue;
            }
            if let Some(old) = self.span[v] {
                add_interval(&mut self.live, (self.ii, old, -1));
            }
            if let Some(iv) = next {
                add_interval(&mut self.live, (self.ii, iv, 1));
            }
            self.span[v] = next;
        }
    }

    // TRLC-LINKS: REQ-TC-971
    /// Exact incremental `(over_cap_excess, at_cap_hits, added_cycles)` of placing `u` at `t`.
    pub(super) fn score_unit(
        &self,
        s: &Ims,
        (u, partner, t): (usize, Option<(usize, i32)>, i32),
    ) -> RowLiveCost {
        let hyp = Some((u, t, partner));
        let mut bumps: Vec<(usize, u16)> = Vec::new();
        let mut added = 0i32;
        for v in touched_values(&s.rows, u, partner) {
            let old = self.span[v];
            let next = val_span(s, v, hyp);
            added += span_len(next) - span_len(old);
            accumulate_new_rows(self.ii, (old, next), &mut bumps);
        }
        tally_bumps((&self.live, self.file_cap), &mut bumps, added)
    }
}

// TRLC-LINKS: REQ-TC-971
/// Tally `(over_cap_excess, at_cap_hits, added)` from sparse row bumps against `live`.
fn tally_bumps((live, cap): (&[u16], u16), bumps: &mut [(usize, u16)], added: i32) -> RowLiveCost {
    bumps.sort_unstable_by_key(|x| x.0);
    let (mut over, mut tight, mut i) = (0u32, 0u32, 0usize);
    while i < bumps.len() {
        let q = bumps[i].0;
        let mut d = 0u16;
        while i < bumps.len() && bumps[i].0 == q {
            d += bumps[i].1;
            i += 1;
        }
        let b = live[q];
        let a = b + d;
        over += u32::from(a.saturating_sub(cap) - b.saturating_sub(cap));
        tight += u32::from(a >= cap && b < cap);
    }
    (over, tight, added)
}

/// Optional inclusive value-lifetime span `(start, end)`.
type Span = Option<(i32, i32)>;
/// Read-only supernode context `(ims, leader_flags, partner_offsets)`.
type SuperCtx<'a, 'b, 'c> = (&'a Ims<'b, 'c>, &'a [bool], &'a [Option<(usize, i32)>]);

// TRLC-LINKS: REQ-TC-971
/// Append `(q, 1)` for each cyclic row present in `next` that was absent in `old`.
fn accumulate_new_rows(ii: i32, (old, next): (Span, Span), bumps: &mut Vec<(usize, u16)>) {
    let Some((a, b)) = next else {
        return;
    };
    for tau in a..=b {
        if !in_span(old, tau) {
            bumps.push((tau.rem_euclid(ii) as usize, 1));
        }
    }
}

// TRLC-LINKS: REQ-TC-971
/// Whether cycle `tau` falls within optional inclusive interval `sp`.
fn in_span(sp: Option<(i32, i32)>, tau: i32) -> bool {
    sp.is_some_and(|(a, b)| tau >= a && tau <= b)
}

// TRLC-LINKS: REQ-TC-971
/// Length of inclusive interval `sp` (0 when `None`).
fn span_len(sp: Option<(i32, i32)>) -> i32 {
    sp.map_or(0, |(a, b)| (b - a + 1).max(0))
}

// TRLC-LINKS: REQ-TC-971
/// Add `delta` (`+1` or `-1`) to `live[q]` over cyclic rows of inclusive interval `(a, b)`.
fn add_interval(live: &mut [u16], (ii, (a, b), delta): (i32, (i32, i32), i16)) {
    for tau in a..=b {
        let q = tau.rem_euclid(ii) as usize;
        live[q] = (i32::from(live[q]) + i32::from(delta)).max(0) as u16;
    }
}

// TRLC-LINKS: REQ-TC-971
/// Hypothetical placement `(leader_u, time_t, optional_partner)` for live-span queries.
type HypPlace = Option<(usize, i32, Option<(usize, i32)>)>;

// TRLC-LINKS: REQ-TC-971
/// Current (or hypothetical) inclusive live cycle interval `(lo, hi)` of value `v`.
fn val_span(s: &Ims, v: usize, hyp: HypPlace) -> Option<(i32, i32)> {
    let r = &s.rows;
    let prod = r.cx.g.prod[v]?;
    let pw = op_time(r, prod, hyp);
    let (min_r, max_r) = reader_bounds(r, v, hyp)?;
    if let Some(w) = pw {
        let e = max_r.min(w + r.ii);
        return (e > w).then_some((w + 1, e));
    }
    if r.is_load(prod) {
        let lo = min_r - r.cx.m.load_lat() + 1;
        let hi = max_r.min(lo + r.ii - 1);
        return (hi >= lo).then_some((lo, hi));
    }
    (max_r > min_r).then_some((min_r, max_r.min(min_r + r.ii - 1)))
}

// TRLC-LINKS: REQ-TC-971
/// Earliest and latest read times among placed (or hypothetical) readers of value `v`.
fn reader_bounds(r: &Rows, v: usize, hyp: HypPlace) -> Option<(i32, i32)> {
    let (mut lo, mut hi) = (i32::MAX, i32::MIN);
    for &(u, pos) in &r.cx.g.uses[v] {
        let Some(tu) = op_time(r, u, hyp) else {
            continue;
        };
        let rt = tu - early(r, u, pos);
        lo = lo.min(rt);
        hi = hi.max(rt);
    }
    (lo <= hi).then_some((lo, hi))
}

// TRLC-LINKS: REQ-TC-971
/// Effective cycle of op `o` given current `r.t` and optional hypothetical placement `hyp`.
fn op_time(r: &Rows, o: usize, hyp: HypPlace) -> Option<i32> {
    let (nd, off) = r.node_of(o);
    if let Some(t) = hyp.and_then(|h| hyp_node_time(nd, h)) {
        return Some(t + off);
    }
    r.t[nd].map(|t| t + off)
}

// TRLC-LINKS: REQ-TC-971
/// Hypothetical base time for node `nd` under `(hu, ht, partner)`, if `nd` matches either op.
fn hyp_node_time(nd: usize, (hu, ht, partner): (usize, i32, Option<(usize, i32)>)) -> Option<i32> {
    if nd == hu {
        return Some(ht);
    }
    partner.and_then(|(a, poff)| (nd == a).then_some(ht + poff))
}

// TRLC-LINKS: REQ-TC-971
/// Distinct non-pinned values read or written by leader `u` (including folded flag and partner).
fn touched_values(r: &Rows, u: usize, partner: Option<(usize, i32)>) -> Vec<usize> {
    let mut vals = Vec::with_capacity(8);
    push_node_vals(r, u, &mut vals);
    if let Some((a, _)) = partner {
        push_node_vals(r, a, &mut vals);
    }
    vals.sort_unstable();
    vals.dedup();
    vals
}

// TRLC-LINKS: REQ-TC-971
/// Append all non-pinned values read or written by node `node` (plus its folded flag op).
fn push_node_vals(r: &Rows, node: usize, out: &mut Vec<usize>) {
    push_op_vals(r, node, out);
    if let Some((f, _, _)) = r.flag.filter(|f| f.1 == node) {
        push_op_vals(r, f, out);
    }
}

// TRLC-LINKS: REQ-TC-971
/// Append all non-pinned values read or written by op `o`.
fn push_op_vals(r: &Rows, o: usize, out: &mut Vec<usize>) {
    let op = &r.cx.g.ops[o];
    for &v in op.srcs.iter().chain(&op.dsts) {
        if r.cx.g.prod[v].is_some() {
            out.push(v);
        }
    }
}

// TRLC-LINKS: REQ-TC-970
/// Whether node `o` is a plain or `via`-broadcast load (scheduled just-in-time before readers).
pub(super) fn is_any_load(r: &Rows, o: usize) -> bool {
    r.is_load(o) || r.cx.unit(o) == Unit::Via
}

// TRLC-LINKS: REQ-TC-970
/// Build the contracted intra-iteration (`eff_dist <= 0`) DAG over non-load composite leaders.
pub(super) fn build_super_dag(s: &Ims, (leader, partner): PartnerMap<'_>) -> SuperDag {
    let n = s.rows.cx.g.ops.len();
    let nodes: Vec<usize> = (0..n)
        .filter(|&u| leader[u] && !is_any_load(&s.rows, u))
        .collect();
    let mut preds = vec![Vec::new(); n];
    let mut succs = vec![Vec::new(); n];
    let mut srcs = vec![Vec::new(); n];
    let mut dsts = vec![Vec::new(); n];
    for &u in &nodes {
        collect_super_io(&s.rows, (u, partner[u]), (&mut srcs[u], &mut dsts[u]));
        collect_super_preds((s, leader, partner), u, (&mut preds, &mut succs));
    }
    dedup_vecs(&mut preds);
    dedup_vecs(&mut succs);
    SuperDag {
        nodes,
        preds,
        succs,
        srcs,
        dsts,
    }
}

// TRLC-LINKS: REQ-TC-970
/// Collect all source and destination values of composite leader `u` (including partner and flag).
fn collect_super_io(
    r: &Rows,
    (u, partner): (usize, Option<(usize, i32)>),
    (srcs, dsts): (&mut Vec<usize>, &mut Vec<usize>),
) {
    let mut ops = vec![u];
    if let Some((a, _)) = partner {
        ops.push(a);
    }
    if let Some((f, g, _)) = r.flag {
        if g == u {
            ops.push(f);
        }
    }
    for o in ops {
        srcs.extend_from_slice(&r.cx.g.ops[o].srcs);
        dsts.extend_from_slice(&r.cx.g.ops[o].dsts);
    }
    srcs.sort_unstable();
    srcs.dedup();
    dsts.sort_unstable();
    dsts.dedup();
}

// TRLC-LINKS: REQ-TC-970
/// Populate intra-iteration (`eff_dist <= 0`, `lat >= 0`) non-load predecessor edges of leader `u`.
fn collect_super_preds(
    (s, leader, partner): SuperCtx<'_, '_, '_>,
    u: usize,
    adj: (&mut [Vec<usize>], &mut [Vec<usize>]),
) {
    push_op_super_preds((s, leader, partner), (u, u), (adj.0, adj.1));
    if let Some((a, _)) = partner[u] {
        push_op_super_preds((s, leader, partner), (u, a), (adj.0, adj.1));
    }
}

// TRLC-LINKS: REQ-TC-970
/// Append intra-iteration non-load predecessor edges from `op` into leader `u`.
fn push_op_super_preds(
    (s, leader, partner): SuperCtx<'_, '_, '_>,
    (u, op): (usize, usize),
    (preds, succs): (&mut [Vec<usize>], &mut [Vec<usize>]),
) {
    let dst_off = stage_off_of(&s.rows, (leader, partner), op);
    for &ei in &s.ins[op] {
        let e = s.edges[ei];
        let src = leader_of_op(&s.rows, (leader, partner), e.from);
        let eff = e.dist as i32 + dst_off - stage_off_of(&s.rows, (leader, partner), e.from);
        if src != u && is_intra_nonload_edge(&s.rows, (e.lat, eff, src)) {
            preds[u].push(src);
            succs[src].push(u);
        }
    }
}

// TRLC-LINKS: REQ-TC-970
/// Whether `(lat, eff_dist, src)` is a non-negative intra-iteration edge from a non-load op.
fn is_intra_nonload_edge(r: &Rows, (lat, eff, src): (i32, i32, usize)) -> bool {
    lat >= 0 && eff <= 0 && !is_any_load(r, src)
}

// TRLC-LINKS: REQ-TC-970
/// Canonical leader unit for op `o`.
fn leader_of_op(r: &Rows, (leader, partner): PartnerMap<'_>, o: usize) -> usize {
    let nd = r.node_of(o).0;
    if leader[nd] {
        nd
    } else {
        partner[nd].map_or(nd, |p| p.0)
    }
}

// TRLC-LINKS: REQ-TC-970
/// Stage offset (`0`, `+1`, `-1`) of op `o` relative to its leader.
fn stage_off_of(r: &Rows, (leader, partner): PartnerMap<'_>, o: usize) -> i32 {
    let nd = r.node_of(o).0;
    if leader[nd] {
        0
    } else {
        partner[nd].map_or(0, |p| -p.1 / r.ii)
    }
}

// TRLC-LINKS: REQ-TC-970
/// Sort and deduplicate every adjacency list in `vecs`.
fn dedup_vecs(vecs: &mut [Vec<usize>]) {
    for v in vecs {
        v.sort_unstable();
        v.dedup();
    }
}

// TRLC-LINKS: REQ-TC-970
/// Backward min-live topological order of non-store, non-load composite supernodes (from guard
/// and compute sinks back to inputs, closing one cone at a time).
pub(super) fn supernode_bwd_order(s: &Ims, dag: &SuperDag, cone_rank: &[usize]) -> Vec<usize> {
    let n = s.rows.cx.g.ops.len();
    let keep = |u: usize| !matches!(s.rows.cx.g.ops[u].kind, Kind::Store { .. });
    let mut rem_out = vec![0usize; n];
    let mut ready = BTreeSet::new();
    for &u in dag.nodes.iter().filter(|&&u| keep(u)) {
        rem_out[u] = dag.succs[u].iter().filter(|&&w| keep(w)).count();
        if rem_out[u] == 0 {
            ready.insert(u);
        }
    }
    let mut needed = vec![false; s.rows.cx.g.prod.len()];
    let mut done = vec![false; n];
    let mut out = Vec::with_capacity(dag.nodes.len());
    while let Some(&best) = ready
        .iter()
        .min_by_key(|&&u| bwd_super_key((s, dag), (u, cone_rank), &needed))
    {
        ready.remove(&best);
        done[best] = true;
        out.push(best);
        update_bwd_super((s, dag), best, &mut needed);
        unlock_bwd_super_preds(&dag.preds[best], (&keep, &done), (&mut rem_out, &mut ready));
    }
    append_unvisited_bwd((&dag.nodes, cone_rank), (&done, keep), &mut out);
    out
}

// TRLC-LINKS: REQ-TC-970
/// Decrement remaining successor counts of `preds` and enqueue newly ready supernodes.
fn unlock_bwd_super_preds(
    preds: &[usize],
    (keep, done): (&impl Fn(usize) -> bool, &[bool]),
    (rem_out, ready): (&mut [usize], &mut BTreeSet<usize>),
) {
    for &p in preds.iter().filter(|&&p| keep(p)) {
        rem_out[p] = rem_out[p].saturating_sub(1);
        if rem_out[p] == 0 && !done[p] {
            ready.insert(p);
        }
    }
}

// TRLC-LINKS: REQ-TC-970
/// Backward min-live key for supernode `u`: guard first, smallest backward net demand delta.
fn bwd_super_key(
    (s, dag): (&Ims, &SuperDag),
    (u, cone_rank): (usize, &[usize]),
    needed: &[bool],
) -> (bool, i32, usize, usize) {
    let cx = s.rows.cx;
    let opens = dag.srcs[u]
        .iter()
        .filter(|&&v| !needed[v] && cx.g.prod[v].is_some_and(|p| !s.rows.is_load(p)))
        .count() as i32;
    let closes = dag.dsts[u].iter().filter(|&&v| needed[v]).count() as i32;
    (
        cx.unit(u) != Unit::Call,
        opens - closes,
        usize::MAX - cone_rank[u],
        u,
    )
}

// TRLC-LINKS: REQ-TC-970
/// Update backward demand bitset `needed` when emitting supernode `best`.
fn update_bwd_super((s, dag): (&Ims, &SuperDag), best: usize, needed: &mut [bool]) {
    dag.dsts[best].iter().for_each(|&v| needed[v] = false);
    for &v in &dag.srcs[best] {
        if s.rows.cx.g.prod[v].is_some_and(|p| !s.rows.is_load(p)) {
            needed[v] = true;
        }
    }
}

// TRLC-LINKS: REQ-TC-970
/// Append any unvisited non-store nodes in reverse `cone_rank` order.
fn append_unvisited_bwd(
    (nodes, cone_rank): (&[usize], &[usize]),
    (done, keep): (&[bool], impl Fn(usize) -> bool),
    out: &mut Vec<usize>,
) {
    let mut rem: Vec<usize> = nodes
        .iter()
        .copied()
        .filter(|&u| keep(u) && !done[u])
        .collect();
    rem.sort_by_key(|&u| (std::cmp::Reverse(cone_rank[u]), u));
    out.extend(rem);
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-972
/// Place all unplaced loads whose readers are already placed tightly before their first reader,
/// respecting pair-tightened `(est, lst)` bounds and balancing `bus=any` whole-regions across DM/PM.
pub(super) fn place_loads_tight(s: &mut Ims, (est, lst): (&[i32], &[i32]), lt: &mut LiveTracker) {
    let loads: Vec<usize> = (0..s.rows.cx.g.ops.len())
        .filter(|&o| is_ready_unplaced_load(s, o))
        .collect();
    let (mut flex, mut pinned): (Vec<usize>, Vec<usize>) = loads
        .into_iter()
        .partition(|&o| wave::is_flex_table(&s.rows, o));
    sort_loads_for_placement(s, (&mut pinned, est, lst), false);
    sort_loads_for_placement(s, (&mut flex, est, lst), true);
    for l in pinned.into_iter().chain(flex) {
        place_one_load_tight(s, (l, est[l], lst[l]), lt);
    }
}

// TRLC-LINKS: REQ-TC-970
/// Whether node `o` is an unplaced plain/`via` load whose readers are already placed.
fn is_ready_unplaced_load(s: &Ims, o: usize) -> bool {
    let load = s.rows.is_node(o) && is_any_load(&s.rows, o);
    load && s.rows.t[o].is_none() && s.read_placed(o)
}

// TRLC-LINKS: REQ-TC-970
/// Order loads by urgency (window <= 6), reader count (for flexible loads), and descending `hi`.
fn sort_loads_for_placement(
    s: &Ims,
    (loads, est, lst): (&mut [usize], &[i32], &[i32]),
    multi_first: bool,
) {
    loads.sort_by_key(|&l| {
        let (lo, hi) = clamped_load_win(s, l, (est[l], lst[l]));
        let uses = s.rows.cx.g.uses[s.rows.cx.g.ops[l].dsts[0]].len();
        let ukey = if multi_first {
            std::cmp::Reverse(uses)
        } else {
            std::cmp::Reverse(0)
        };
        (hi - lo > 6, ukey, std::cmp::Reverse(hi), lo, l)
    });
}

// TRLC-LINKS: REQ-TC-970
/// Dynamic `[lo, hi]` window of load `l` clamped to pair-tightened `(est_l, lst_l)`.
fn clamped_load_win(s: &Ims, l: usize, (est_l, lst_l): (i32, i32)) -> (i32, i32) {
    let (lo, hi) = s.window(l);
    (lo.max(est_l), hi.min(lst_l))
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-971
/// Place single load `l` on its latest best-bus row in `[lo, hi]`, minimizing pre-reader wait.
fn place_one_load_tight(s: &mut Ims, (l, est_l, lst_l): (usize, i32, i32), lt: &mut LiveTracker) {
    let (lo, hi) = clamped_load_win(s, l, (est_l, lst_l));
    if lo > hi {
        return;
    }
    let Some((t, bus)) = pick_tight_load_slot(s, (l, lo, hi), lt) else {
        return;
    };
    if s.rows.put_on(l, t, bus) {
        lt.sync_unit(s, l, None);
    }
}

/// Scored load-placement candidate `((far, tier, wait, over, -t), t, bus)`.
type LoadSlotCand = ((bool, u8, i32, u32, i32), i32, Bus);

// TRLC-LINKS: REQ-TC-970, REQ-TC-971
/// Choose the `(t, bus)` in `lo..=hi` minimizing wait before first reader (preferring clean
/// PM within 4 cycles for flexible tables and balancing unpinned `bus=any` whole-regions).
fn pick_tight_load_slot(
    s: &Ims,
    (l, lo, hi): (usize, i32, i32),
    lt: &LiveTracker,
) -> Option<(i32, Bus)> {
    let flex = wave::is_flex_table(&s.rows, l);
    let buses = load_bus_order(&s.rows, l, flex);
    let mut best: Option<LoadSlotCand> = None;
    for t in (lo..=hi).rev() {
        let cand = best_load_bus_at((s, lt), (l, t, hi - t, flex), &buses);
        if cand.is_some_and(|c| best.is_none_or(|b| c.0 < b.0)) {
            best = cand;
        }
        if best.is_some_and(|b| is_ideal_load_slot(b.0)) {
            break;
        }
    }
    best.map(|(_, t, bus)| (t, bus))
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-971
/// Best legal `(key, t, bus)` across `buses` on cycle `t` for load `l`.
fn best_load_bus_at(
    (s, lt): (&Ims, &LiveTracker),
    (l, t, wait, flex): (usize, i32, i32, bool),
    buses: &[Bus],
) -> Option<LoadSlotCand> {
    buses
        .iter()
        .enumerate()
        .filter(|&(_, &bus)| s.rows.plan_on(l, t, bus).is_some())
        .map(|(bi, &bus)| {
            (
                load_slot_key(s, (l, t, bus, wait, flex, bi as u8), lt),
                t,
                bus,
            )
        })
        .min_by_key(|c| c.0)
}

// TRLC-LINKS: REQ-TC-970
/// Whether load-slot key `k` is already ideal (near, tier 0, wait <= 1, zero over-cap).
fn is_ideal_load_slot((far, tier, wait, over, _): (bool, u8, i32, u32, i32)) -> bool {
    let clean = !far && tier == 0;
    clean && wait <= 1 && over == 0
}

// TRLC-LINKS: REQ-TC-970
/// Preferred bus order for load `l`: for unpinned non-table `bus=any` regions, prefer the
/// bus with fewer currently occupied slots so independent streams balance across DM and PM.
fn load_bus_order(r: &Rows, l: usize, flex: bool) -> Vec<Bus> {
    let mut buses = r.buses(l);
    if !flex && buses.len() == 2 {
        let dm = (0..r.ii).filter(|&q| r.mrt.at(q).dm.is_some()).count();
        let pm = (0..r.ii).filter(|&q| r.mrt.at(q).pm.is_some()).count();
        if pm < dm {
            buses.swap(0, 1);
        }
    }
    buses
}

// TRLC-LINKS: REQ-TC-970, REQ-TC-971
/// Lexicographic slot score for load `l` at `(t, bus)` with pre-reader wait `wait`.
fn load_slot_key(
    s: &Ims,
    (l, t, bus, wait, flex, bus_rank): (usize, i32, Bus, i32, bool, u8),
    lt: &LiveTracker,
) -> (bool, u8, i32, u32, i32) {
    let r = &s.rows;
    let sl = r.mrt.at(t);
    let far_lim = if r.p.chains { 8 } else { 4 };
    let far = wait > far_lim;
    let tier = if far {
        bus_rank
    } else if flex {
        flex_bus_tier(r, sl, bus)
    } else {
        let other = match bus {
            Bus::Dm => sl.pm.is_some(),
            Bus::Pm => sl.dm.is_some(),
        };
        bus_rank * 2 + u8::from(other)
    };
    let (over, _, _) = lt.score_unit(s, (l, None, t));
    (far, tier, wait, over, -t)
}

// TRLC-LINKS: REQ-TC-970
/// Bus-cleanliness tier for a flexible `Table` load within 4 cycles of its reader.
fn flex_bus_tier(r: &Rows, sl: &crate::mrt::Slot, bus: Bus) -> u8 {
    match bus {
        Bus::Pm if sl.dm.is_none() => 0,
        Bus::Pm => 1,
        Bus::Dm if sl.pm.is_none() && !wave::pm_has_room(r) => 2,
        Bus::Dm if sl.pm.is_none() => 3,
        Bus::Dm => 4,
    }
}

// TRLC-LINKS: REQ-TC-972
/// Post-placement load-wait tightening: sinks loads with `wait > 2` directly or via 1-hop
/// same-bus swaps with later loads/stores that strictly lower `max(wait1, wait2)` / sum wait.
pub(super) fn tighten_load_waits(s: &mut Ims) {
    for _ in 0..2 {
        if !tighten_loads_pass(s) {
            break;
        }
    }
}

// TRLC-LINKS: REQ-TC-972
/// One pass over all loads with pre-reader wait `> 2` (worst waits first).
fn tighten_loads_pass(s: &mut Ims) -> bool {
    let mut cands: Vec<(i32, usize)> = (0..s.rows.cx.g.ops.len())
        .filter(|&o| s.rows.is_node(o) && is_any_load(&s.rows, o))
        .filter_map(|o| {
            let w = load_wait(s, o)?;
            (w > 2).then_some((w, o))
        })
        .collect();
    cands.sort_by_key(|&(w, o)| (std::cmp::Reverse(w), o));
    let mut moved = false;
    for (_, l) in cands {
        if sink_or_swap_load(s, l) {
            moved = true;
        }
    }
    moved
}

// TRLC-LINKS: REQ-TC-972
/// Pre-reader wait `first_read - load_lat - t[l]` of placed load `l`.
fn load_wait(s: &Ims, l: usize) -> Option<i32> {
    let t = s.rows.t[l]?;
    let v = s.rows.cx.g.ops[l].dsts[0];
    let r1 = s.rows.cx.g.uses[v].iter().map(|&u| s.read_time(u)).min()?;
    Some((r1 - s.rows.cx.m.load_lat() - t).max(0))
}

// TRLC-LINKS: REQ-TC-972
/// Try direct late move then 1-hop load-load swap to shorten wait of load `l`.
fn sink_or_swap_load(s: &mut Ims, l: usize) -> bool {
    if direct_sink_load(s, l) {
        return true;
    }
    swap_long_load(s, l)
}

// TRLC-LINKS: REQ-TC-972
/// Sink load `l` onto the latest fitting row in `(old + 1..=hi)` on either legal bus.
fn direct_sink_load(s: &mut Ims, l: usize) -> bool {
    let Some((old, claims)) = s.rows.snapshot(l) else {
        return false;
    };
    let hi = s.window(l).1;
    if hi <= old {
        return false;
    }
    let buses = s.rows.buses(l);
    s.rows.take(l);
    for t in (old + 1..=hi).rev() {
        if try_put_any_bus(s, (l, t), &buses) {
            return true;
        }
    }
    s.rows.restore(l, old, claims);
    false
}

// TRLC-LINKS: REQ-TC-972
/// Place taken load `l` at row `t` on the first bus in `buses` whose placement keeps all edges.
fn try_put_any_bus(s: &mut Ims, (l, t): (usize, i32), buses: &[Bus]) -> bool {
    for &b in buses {
        if s.rows.put_on(l, t, b) && s.edges_hold() {
            return true;
        }
        s.rows.take(l);
    }
    false
}

// TRLC-LINKS: REQ-TC-972
/// Swap long-waiting load `l` with another load `l2` at a later row `(old+1..=hi)` when both
/// fit each other's windows and `(max_wait, sum_wait)` strictly decreases.
fn swap_long_load(s: &mut Ims, l: usize) -> bool {
    let (Some(t1), Some(w1)) = (s.rows.t[l], load_wait(s, l)) else {
        return false;
    };
    let (_, hi1) = s.window(l);
    let peers = later_load_peers(s, l, (t1, hi1));
    for l2 in peers {
        if try_swap_two_loads(s, (l, l2, t1, w1)) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-972
/// Placed loads currently sitting strictly inside `(t1 + 1..=hi1)`, latest first.
fn later_load_peers(s: &Ims, l: usize, (t1, hi1): (i32, i32)) -> Vec<usize> {
    let mut out: Vec<(i32, usize)> = (0..s.rows.cx.g.ops.len())
        .filter(|&o| o != l && s.rows.is_node(o) && s.rows.is_load(o))
        .filter_map(|o| {
            let t2 = s.rows.t[o]?;
            (t2 > t1 && t2 <= hi1).then_some((t2, o))
        })
        .collect();
    out.sort_by_key(|&(t2, o)| (std::cmp::Reverse(t2), o));
    out.into_iter().take(16).map(|x| x.1).collect()
}

// TRLC-LINKS: REQ-TC-972
/// Tentatively swap loads `l1` (at `t1`, wait `w1`) and `l2`; commit iff `(max_wait, sum)` drops.
fn try_swap_two_loads(s: &mut Ims, (l1, l2, t1, w1): (usize, usize, i32, i32)) -> bool {
    let (Some(t2), Some(w2)) = (s.rows.t[l2], load_wait(s, l2)) else {
        return false;
    };
    let (lo2, hi2) = s.window(l2);
    if t1 < lo2 || t1 > hi2 {
        return false;
    }
    let nw1 = (w1 - (t2 - t1)).max(0);
    let nw2 = w2 + (t2 - t1);
    if (nw1.max(nw2), nw1 + nw2) >= (w1.max(w2), w1 + w2) {
        return false;
    }
    let (Some((_, c1)), Some((_, c2))) = (s.rows.snapshot(l1), s.rows.snapshot(l2)) else {
        return false;
    };
    let (b1, b2) = (
        s.rows.bus_at(l1, t1).unwrap_or(Bus::Dm),
        s.rows.bus_at(l2, t2).unwrap_or(Bus::Dm),
    );
    s.rows.take(l1);
    s.rows.take(l2);
    let ok = try_put_pair_buses(s, (l1, t2, b2), (l2, t1, b1));
    if ok && s.edges_hold() {
        return true;
    }
    s.rows.take(l1);
    s.rows.take(l2);
    s.rows.restore(l1, t1, c1);
    s.rows.restore(l2, t2, c2);
    false
}

// TRLC-LINKS: REQ-TC-972
/// Place two taken loads at swapped rows trying their swapped buses first, then default buses.
fn try_put_pair_buses(s: &mut Ims, p1: (usize, i32, Bus), p2: (usize, i32, Bus)) -> bool {
    put_with_pref_bus(s, p1) && put_with_pref_bus(s, p2)
}

// TRLC-LINKS: REQ-TC-972
/// Place taken load `o` at `t`, preferring bus `pref` when legal, else default bus.
fn put_with_pref_bus(s: &mut Ims, (o, t, pref): (usize, i32, Bus)) -> bool {
    (s.rows.buses(o).contains(&pref) && s.rows.put_on(o, t, pref)) || s.rows.put(o, t)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ims::swing::{eval, orient};
    use crate::model::Model;
    use crate::prep::Ctx;
    use crate::rows::Params;
    use sharc_isa::target::Cpu;

    // TRLC-LINKS: REQ-TC-972
    /// Tight-file 4-load record kernel (`file_cap = 4`) where early-placed loads (`wait = 7`)
    /// overflow the register file until `tighten_load_waits` sinks them just before their readers.
    fn stretched_loads_ksd() -> String {
        let mut t = String::from(
            "kernel tight_loads\nlanes 1\nregion R record bus=dm\n\
             region OUT stream step=1 bus=dm\n\
             obj R.a0\nobj R.a1\nobj R.a2\nobj R.a3\n",
        );
        for (i, r) in [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14]
            .into_iter()
            .enumerate()
        {
            t += &format!("pin p{i} r{r} 1.0\n");
        }
        t += "x0 = load R.a0\nx1 = load R.a1\nx2 = load R.a2\nx3 = load R.a3\n\
              c0 = fadd x0 p0\nc1 = fadd x1 c0\nc2 = fadd x2 c1\nc3 = fadd x3 c2\n\
              store OUT@0 c3\n";
        t
    }

    // TRLC-LINKS: REQ-TC-972
    /// Place `x0..x3` early at `t = 0..3` while their chain readers sit at `t = 8..11`
    /// (`II = 12`, `file_cap = 4`), causing `max_file = 5 > 4` before `tighten_load_waits`.
    fn place_stretched_loads(s: &mut Ims) {
        for o in 0..4usize {
            assert!(s.rows.put_on(o, o as i32, Bus::Dm));
        }
        for (o, t) in [(4, 8), (5, 9), (6, 10), (7, 11)] {
            assert!(s.rows.put(o, t));
        }
        assert!(s.rows.put_on(8, 16, Bus::Dm));
        assert!(s.edges_hold());
    }

    // TRLC-LINKS: REQ-TC-972
    /// `tighten_load_waits` sinks long-waiting loads right before their readers, dropping peak
    /// live registers from `5 > 4` down to `<= 4` so the kernel colours, emits, and validates.
    #[test]
    fn tighten_load_waits_clears_stretched_load_overflow() {
        let d = crate::ksd::parse(&stretched_loads_ksd()).expect("parse");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let p = Params {
            gap: 60,
            stages: 2,
            swing: true,
            ..Params::default()
        };
        let mut s = Ims::new(Rows::new(&cx, &p, 12), None).expect("ims");
        place_stretched_loads(&mut s);
        orient::refresh_hints(&mut s);
        assert!(
            eval::evaluate(&s).file_excess > 0,
            "stretched loads must overflow cap"
        );
        tighten_load_waits(&mut s);
        orient::refresh_hints(&mut s);
        assert_eq!(
            eval::evaluate(&s).file_excess,
            0,
            "tighten_load_waits must clear overflow"
        );
        s.split_loads();
        let sched = crate::color::color(&s).expect("color after load-wait tightening");
        let k = crate::emit::emit(&cx, &sched).expect("emit");
        crate::validate::validate(&cx, &sched, &k).expect("validate");
    }
}
