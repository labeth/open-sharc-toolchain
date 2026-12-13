// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Pressure-aware lockstep supernode scheduler for [`super`].
//!
//! Incrementally evaluates ranked candidate chains from [`super::match_lanes`], choosing
//! between pull-up (`anchor = a`) and sink-down (`anchor = b`) placement by exact
//! SIMD-adjusted R-class live-register pressure (`eff_pressure`, targeting SHARC's 16-register
//! PEx/PEy data file, PGR 6-27), and rejecting chains that would stretch live ranges across
//! unrelated code.

use super::deps::BlockDag;
use super::match_lanes::Chain;
use crate::ir::*;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

/// Maximum peak R-register increase allowed over the original block schedule.
const MAX_PEAK_INCREASE: usize = 2;
/// Maximum unadjusted SISD peak increase allowed on register-saturated blocks.
const MAX_SISD_INCREASE: usize = 4;

/// One accepted pair with its chosen anchor position (`a` for pull-up, `b` for sink-down).
#[derive(Clone, Copy)]
struct AnchoredPair {
    a: usize,
    b: usize,
    anchor: usize,
}

/// One schedulable supernode: ordered original instruction indices to emit together.
struct SuperNode {
    ops: Vec<usize>,
    anchor: usize,
    pair_key: Option<usize>,
}

/// Contracted supernode DAG.
struct SuperGraph {
    nodes: Vec<SuperNode>,
    succ: Vec<Vec<usize>>,
    indeg: Vec<usize>,
}

/// Precomputed R-class value liveness metadata for one basic block.
struct PressureInfo {
    r_vals: Vec<Value>,
    val_idx: BTreeMap<Value, usize>,
    used_outside: Vec<bool>,
    def_inst: Vec<Option<usize>>,
    use_insts: Vec<Vec<usize>>,
}

/// Minimum live-range span reduction per accepted pair for non-`lanes`-fact chains on
/// register-saturated blocks so interleaving never hurts SISD/SHARC+ register pressure.
const MIN_SPAN_DROP_PER_PAIR: usize = 4;

/// Anchor placement mode tried when adding a candidate chain.
#[derive(Clone, Copy)]
enum AnchorMode {
    PullUp,
    SinkDown,
}

/// Pressure metrics `(peak_live, total_span, sisd_peak, sisd_span)` for a candidate schedule.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Pressure {
    peak: usize,
    sisd_span: usize,
    span: usize,
    sisd_peak: usize,
}

/// Mutable state maintained while incrementally accepting candidate chains.
struct SchedState {
    accepted: Vec<AnchoredPair>,
    partner: BTreeMap<usize, usize>,
    perm: Vec<usize>,
    cur_p: Pressure,
    base_p: Pressure,
}

/// Scheduled block permutation together with its accepted lockstep pairs.
pub(super) type Schedule = (Vec<usize>, Vec<(usize, usize)>);

// TRLC-LINKS: REQ-TC-630
/// Greedily accepts pressure-safe lane chains from `chains` and returns the interleaved
/// permutation of `0..dag.n` and the accepted `(a, b)` pairs, or `None` if nothing improved.
pub(super) fn schedule_chains(
    (f, bi): (&Function, usize),
    dag: &BlockDag,
    chains: Vec<Chain>,
) -> Option<Schedule> {
    if chains.is_empty() {
        return None;
    }
    let pinfo = PressureInfo::build(f, bi);
    let identity: Vec<usize> = (0..dag.n).collect();
    let base_p = pinfo.measure(&identity, &[]);
    let mut st = SchedState {
        accepted: Vec::new(),
        partner: BTreeMap::new(),
        perm: identity,
        cur_p: base_p,
        base_p,
    };
    let deferred = accept_pass((dag, &pinfo), &mut st, chains);
    if st.cur_p.peak < st.base_p.peak {
        let _ = accept_pass((dag, &pinfo), &mut st, deferred);
    }
    let changed = st.perm.iter().enumerate().any(|(i, &k)| i != k);
    let pairs: Vec<(usize, usize)> = st.accepted.into_iter().map(|p| (p.a, p.b)).collect();
    (changed && !pairs.is_empty()).then_some((st.perm, pairs))
}

// TRLC-LINKS: REQ-TC-630
fn accept_pass(
    (dag, pinfo): (&BlockDag, &PressureInfo),
    st: &mut SchedState,
    chains: Vec<Chain>,
) -> Vec<Chain> {
    let mut skipped = Vec::new();
    for ch in chains {
        if !try_accept_chain((dag, pinfo), st, ch.clone()) {
            skipped.push(ch);
        }
    }
    skipped
}

// TRLC-LINKS: REQ-TC-630
fn try_accept_chain(
    (dag, pinfo): (&BlockDag, &PressureInfo),
    st: &mut SchedState,
    mut ch: Chain,
) -> bool {
    if chain_conflicts(&st.partner, &ch.pairs) {
        return false;
    }
    ch.pairs.retain(|&(a, _)| !st.partner.contains_key(&a));
    if ch.pairs.is_empty() || !has_distant_pair(&ch.pairs) {
        return false;
    }
    let Some((next_pairs, next_perm, next_p)) =
        try_add_chain((dag, pinfo), (&st.accepted, st.cur_p, st.base_p), &ch)
    else {
        return false;
    };
    for p in &next_pairs {
        st.partner.insert(p.a, p.b);
        st.partner.insert(p.b, p.a);
    }
    st.accepted = next_pairs;
    st.perm = next_perm;
    st.cur_p = next_p;
    true
}

// TRLC-LINKS: REQ-TC-630
fn chain_conflicts(partner: &BTreeMap<usize, usize>, pairs: &[(usize, usize)]) -> bool {
    pairs.iter().any(|&(a, b)| {
        partner.get(&a).is_some_and(|&p| p != b) || partner.get(&b).is_some_and(|&p| p != a)
    })
}

/// Candidate schedule evaluation result `(pairs, perm, pressure)`.
type TrialResult = (Vec<AnchoredPair>, Vec<usize>, Pressure);

// TRLC-LINKS: REQ-TC-630
fn try_add_chain(
    (dag, pinfo): (&BlockDag, &PressureInfo),
    (accepted, cur_p, base_p): (&[AnchoredPair], Pressure, Pressure),
    ch: &Chain,
) -> Option<TrialResult> {
    [AnchorMode::PullUp, AnchorMode::SinkDown]
        .into_iter()
        .filter_map(|mode| eval_anchor_mode((dag, pinfo), (accepted, cur_p, base_p), (ch, mode)))
        .min_by_key(|res| res.2)
}

// TRLC-LINKS: REQ-TC-630
fn eval_anchor_mode(
    (dag, pinfo): (&BlockDag, &PressureInfo),
    (accepted, cur_p, base_p): (&[AnchoredPair], Pressure, Pressure),
    (ch, mode): (&Chain, AnchorMode),
) -> Option<TrialResult> {
    let mut trial = accepted.to_vec();
    for &(a, b) in &ch.pairs {
        let anchor = match mode {
            AnchorMode::PullUp => a,
            AnchorMode::SinkDown => b,
        };
        trial.push(AnchoredPair { a, b, anchor });
    }
    let (clean_pairs, perm) = schedule_pairs(dag, trial)?;
    if clean_pairs.len() <= accepted.len() {
        return None;
    }
    let p = pinfo.measure(&perm, &clean_pairs);
    pressure_ok(p, (cur_p, base_p), ch).then_some((clean_pairs, perm, p))
}

// TRLC-LINKS: REQ-TC-630
/// Accepts a schedule when SIMD-adjusted peak live registers stay bounded, unadjusted SISD
/// peak does not spike on register-saturated blocks, and interleaving genuinely reduces both
/// peak pressure and live-range span (so both SIMD and SHARC+ SISD benefit without spills).
fn pressure_ok(p: Pressure, (cur_p, base_p): (Pressure, Pressure), ch: &Chain) -> bool {
    if ch.lane_fact {
        return p.peak <= base_p.peak + MAX_PEAK_INCREASE
            && p.span <= cur_p.span.saturating_add(ch.compute_pairs * 8);
    }
    if base_p.sisd_peak >= 16 {
        return saturated_pressure_ok(p, (cur_p, base_p), ch);
    }
    p.peak <= base_p.peak + MAX_PEAK_INCREASE
        && p.span <= cur_p.span.saturating_add(ch.compute_pairs * 2)
}

/// Minimum compute pairs for wide whole-channel interleaving on 1-cycle-float SIMD targets.
const WIDE_MIN_COMPUTE_PAIRS: usize = 64;

// TRLC-LINKS: REQ-TC-630
fn wide_pressure_ok(p: Pressure, (cur_p, base_p): (Pressure, Pressure), ch: &Chain) -> bool {
    if !super::wide_simd() || p.peak > base_p.peak + MAX_PEAK_INCREASE {
        return false;
    }
    if cur_p.peak > base_p.peak && p.peak <= cur_p.peak && p.span < cur_p.span {
        return true;
    }
    ch.compute_pairs >= WIDE_MIN_COMPUTE_PAIRS
        && p.span <= cur_p.span.saturating_add(ch.compute_pairs * 12)
}

// TRLC-LINKS: REQ-TC-630
fn saturated_pressure_ok(p: Pressure, (cur_p, base_p): (Pressure, Pressure), ch: &Chain) -> bool {
    if wide_pressure_ok(p, (cur_p, base_p), ch) {
        return true;
    }
    if p.peak >= base_p.peak || p.peak > cur_p.peak {
        return false;
    }
    let sisd_ok =
        p.sisd_peak <= base_p.sisd_peak + MAX_SISD_INCREASE || p.sisd_peak <= cur_p.sisd_peak;
    let sisd_span_ok = p.sisd_span <= cur_p.sisd_span.saturating_add(ch.pairs.len() * 4);
    let min_drop = ch.pairs.len() * MIN_SPAN_DROP_PER_PAIR;
    sisd_ok && sisd_span_ok && p.span.saturating_add(min_drop) <= cur_p.span
}

// TRLC-LINKS: REQ-TC-630
fn has_distant_pair(pairs: &[(usize, usize)]) -> bool {
    pairs.iter().any(|&(a, b)| b > a + 2)
}

// TRLC-LINKS: REQ-TC-630
fn schedule_pairs(
    dag: &BlockDag,
    mut pairs: Vec<AnchoredPair>,
) -> Option<(Vec<AnchoredPair>, Vec<usize>)> {
    let graph = loop {
        if pairs.is_empty() {
            return None;
        }
        let g = build_super_graph(dag, &pairs);
        let cyclic = find_cyclic_paired(&g);
        if cyclic.is_empty() {
            break g;
        }
        pairs.retain(|p| !cyclic.contains(&p.a));
    };
    let order = priority_topo(&graph)?;
    let perm: Vec<usize> = order
        .into_iter()
        .flat_map(|u| graph.nodes[u].ops.iter().copied())
        .collect();
    debug_assert_valid_order(dag, &perm);
    Some((pairs, perm))
}

// TRLC-LINKS: REQ-TC-630
fn build_super_graph(dag: &BlockDag, pairs: &[AnchoredPair]) -> SuperGraph {
    let (nodes, node_of) = build_super_nodes(dag, pairs);
    let m = nodes.len();
    let succ_sets = collect_super_succs(dag, &node_of, m);
    let mut indeg = vec![0usize; m];
    let succ: Vec<Vec<usize>> = succ_sets
        .into_iter()
        .map(|s| {
            for &v in &s {
                indeg[v] += 1;
            }
            s.into_iter().collect()
        })
        .collect();
    SuperGraph { nodes, succ, indeg }
}

// TRLC-LINKS: REQ-TC-630
fn collect_super_succs(dag: &BlockDag, node_of: &[usize], m: usize) -> Vec<BTreeSet<usize>> {
    let mut succ_sets = vec![BTreeSet::new(); m];
    for (i, targets) in dag.succ.iter().enumerate() {
        let ui = node_of[i];
        succ_sets[ui].extend(targets.iter().map(|&j| node_of[j]).filter(|&uj| uj != ui));
    }
    succ_sets
}

// TRLC-LINKS: REQ-TC-630
fn build_super_nodes(dag: &BlockDag, pairs: &[AnchoredPair]) -> (Vec<SuperNode>, Vec<usize>) {
    let mut node_of = vec![usize::MAX; dag.n];
    let mut nodes = Vec::new();
    add_pair_nodes(dag, pairs, (&mut nodes, &mut node_of));
    add_singleton_nodes(dag, &mut nodes, &mut node_of);
    (nodes, node_of)
}

// TRLC-LINKS: REQ-TC-630
fn add_pair_nodes(
    dag: &BlockDag,
    pairs: &[AnchoredPair],
    (nodes, node_of): (&mut Vec<SuperNode>, &mut [usize]),
) {
    for p in pairs {
        let ops = pair_ops(dag, p.a, p.b);
        push_super_node((nodes, node_of), ops, (p.anchor, Some(p.a)));
    }
}

// TRLC-LINKS: REQ-TC-630
fn add_singleton_nodes(dag: &BlockDag, nodes: &mut Vec<SuperNode>, node_of: &mut [usize]) {
    for k in 0..dag.n {
        if node_of[k] != usize::MAX || dag.sel_of_cmp[k].is_some() {
            continue;
        }
        let ops = singleton_ops(dag, k);
        push_super_node((nodes, node_of), ops, (k, None));
    }
}

// TRLC-LINKS: REQ-TC-630
fn push_super_node(
    (nodes, node_of): (&mut Vec<SuperNode>, &mut [usize]),
    ops: Vec<usize>,
    (anchor, pair_key): (usize, Option<usize>),
) {
    let id = nodes.len();
    for &k in &ops {
        node_of[k] = id;
    }
    nodes.push(SuperNode {
        ops,
        anchor,
        pair_key,
    });
}

// TRLC-LINKS: REQ-TC-630
fn pair_ops(dag: &BlockDag, a: usize, b: usize) -> Vec<usize> {
    let mut ops = Vec::with_capacity(4);
    if let Some(ca) = dag.cmp_of_sel[a] {
        ops.push(ca);
    }
    ops.push(a);
    if let Some(cb) = dag.cmp_of_sel[b] {
        ops.push(cb);
    }
    ops.push(b);
    ops
}

// TRLC-LINKS: REQ-TC-630
fn singleton_ops(dag: &BlockDag, k: usize) -> Vec<usize> {
    match dag.cmp_of_sel[k] {
        Some(ck) => vec![ck, k],
        None => vec![k],
    }
}

// TRLC-LINKS: REQ-TC-630
fn find_cyclic_paired(g: &SuperGraph) -> BTreeSet<usize> {
    let m = g.nodes.len();
    let mut indeg = g.indeg.clone();
    let mut queue: Vec<usize> = (0..m).filter(|&u| indeg[u] == 0).collect();
    let mut visited = 0usize;
    while let Some(u) = queue.pop() {
        visited += 1;
        release_queue(&g.succ[u], &mut indeg, &mut queue);
    }
    if visited == m {
        return BTreeSet::new();
    }
    (0..m)
        .filter(|&u| indeg[u] > 0)
        .filter_map(|u| g.nodes[u].pair_key)
        .collect()
}

// TRLC-LINKS: REQ-TC-630
fn release_queue(succs: &[usize], indeg: &mut [usize], queue: &mut Vec<usize>) {
    for &v in succs {
        indeg[v] -= 1;
        if indeg[v] == 0 {
            queue.push(v);
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn priority_topo(g: &SuperGraph) -> Option<Vec<usize>> {
    let m = g.nodes.len();
    let base = plain_topo(g)?;
    let need = compute_needs(g, &base);
    let mut indeg = g.indeg.clone();
    let mut ready: BinaryHeap<Reverse<(usize, usize, usize)>> = (0..m)
        .filter(|&u| indeg[u] == 0)
        .map(|u| Reverse((need[u], g.nodes[u].anchor, u)))
        .collect();
    let mut out = Vec::with_capacity(m);
    while let Some(Reverse((_, _, u))) = ready.pop() {
        out.push(u);
        release_priority((g, &need, u), &mut indeg, &mut ready);
    }
    (out.len() == m).then_some(out)
}

// TRLC-LINKS: REQ-TC-630
fn compute_needs(g: &SuperGraph, base: &[usize]) -> Vec<usize> {
    let mut need: Vec<usize> = g.nodes.iter().map(|n| n.anchor).collect();
    for &u in base.iter().rev() {
        if let Some(min_s) = g.succ[u].iter().map(|&v| need[v]).min() {
            need[u] = need[u].min(min_s);
        }
    }
    need
}

// TRLC-LINKS: REQ-TC-630
fn release_priority(
    (g, need, u): (&SuperGraph, &[usize], usize),
    indeg: &mut [usize],
    ready: &mut BinaryHeap<Reverse<(usize, usize, usize)>>,
) {
    for &v in &g.succ[u] {
        indeg[v] -= 1;
        if indeg[v] == 0 {
            ready.push(Reverse((need[v], g.nodes[v].anchor, v)));
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn plain_topo(g: &SuperGraph) -> Option<Vec<usize>> {
    let m = g.nodes.len();
    let mut indeg = g.indeg.clone();
    let mut queue: Vec<usize> = (0..m).filter(|&u| indeg[u] == 0).collect();
    let mut out = Vec::with_capacity(m);
    while let Some(u) = queue.pop() {
        out.push(u);
        release_queue(&g.succ[u], &mut indeg, &mut queue);
    }
    (out.len() == m).then_some(out)
}

impl PressureInfo {
    // TRLC-LINKS: REQ-TC-630
    fn build(f: &Function, bi: usize) -> PressureInfo {
        let consts = const_values(f);
        let outside = used_outside_block(f, bi);
        let mut info = PressureInfo {
            r_vals: Vec::new(),
            val_idx: BTreeMap::new(),
            used_outside: Vec::new(),
            def_inst: Vec::new(),
            use_insts: Vec::new(),
        };
        for (k, inst) in f.blocks[bi].insts.iter().enumerate() {
            info.record_inst((f, &consts, &outside), k, inst);
        }
        info
    }

    // TRLC-LINKS: REQ-TC-630
    fn record_inst(
        &mut self,
        ctx: (&Function, &BTreeSet<Value>, &BTreeSet<Value>),
        k: usize,
        inst: &Inst,
    ) {
        if let Some(r) = inst.result {
            self.intern(ctx, r, Some(k));
        }
        for &a in &inst.args {
            if let Some(id) = self.intern(ctx, a, None) {
                self.use_insts[id].push(k);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-630
    fn intern(
        &mut self,
        (f, consts, outside): (&Function, &BTreeSet<Value>, &BTreeSet<Value>),
        v: Value,
        d: Option<usize>,
    ) -> Option<usize> {
        if consts.contains(&v) || !is_r_type(f.ty(v)) {
            return None;
        }
        if let Some(&id) = self.val_idx.get(&v) {
            if d.is_some() {
                self.def_inst[id] = d;
            }
            return Some(id);
        }
        let id = self.r_vals.len();
        self.val_idx.insert(v, id);
        self.r_vals.push(v);
        self.def_inst.push(d);
        self.use_insts.push(Vec::new());
        self.used_outside.push(outside.contains(&v));
        Some(id)
    }

    // TRLC-LINKS: REQ-TC-630
    /// Computes SIMD-adjusted `(peak_live, total_span)` for schedule `perm` and `pairs`:
    /// two paired R-class values live simultaneously count as 1 R/S pair instead of 2.
    fn measure(&self, perm: &[usize], pairs: &[AnchoredPair]) -> Pressure {
        let n = perm.len();
        let (mut diff, intervals, sisd_span) = self.sisd_liveness(perm);
        let sisd_peak = scan_peak(&diff[..n]);
        let span = self.apply_pair_overlap((&mut diff, &intervals), pairs, sisd_span);
        let peak = scan_peak(&diff[..n]);
        Pressure {
            peak,
            sisd_span,
            span,
            sisd_peak,
        }
    }

    // TRLC-LINKS: REQ-TC-630
    fn sisd_liveness(&self, perm: &[usize]) -> (Vec<i32>, Vec<(usize, usize)>, usize) {
        let n = perm.len();
        let mut pos = vec![0usize; n];
        for (p, &orig) in perm.iter().enumerate() {
            pos[orig] = p;
        }
        let mut diff = vec![0i32; n + 2];
        let mut intervals = vec![(0usize, 0usize); self.r_vals.len()];
        let mut span = 0usize;
        for (id, iv) in intervals.iter_mut().enumerate() {
            let (start, end) = self.val_interval(id, &pos, n);
            *iv = (start, end);
            if end > start {
                diff[start] += 1;
                diff[end] -= 1;
                span += end - start;
            }
        }
        (diff, intervals, span)
    }

    // TRLC-LINKS: REQ-TC-630
    fn val_interval(&self, id: usize, pos: &[usize], n: usize) -> (usize, usize) {
        let start = self.def_inst[id].map_or(0, |k| pos[k]);
        let end = if self.used_outside[id] {
            n
        } else {
            self.use_insts[id]
                .iter()
                .map(|&k| pos[k])
                .max()
                .unwrap_or(start)
        };
        (start, end)
    }

    // TRLC-LINKS: REQ-TC-630
    fn apply_pair_overlap(
        &self,
        (diff, intervals): (&mut [i32], &[(usize, usize)]),
        pairs: &[AnchoredPair],
        mut span: usize,
    ) -> usize {
        let def_to_id = self.def_inst_map();
        for p in pairs {
            if let Some((lo, hi)) = pair_overlap(&def_to_id, intervals, p) {
                diff[lo] -= 1;
                diff[hi] += 1;
                span = span.saturating_sub(hi - lo);
            }
        }
        span
    }

    // TRLC-LINKS: REQ-TC-630
    fn def_inst_map(&self) -> BTreeMap<usize, usize> {
        self.def_inst
            .iter()
            .enumerate()
            .filter_map(|(id, d)| d.map(|k| (k, id)))
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-630
fn pair_overlap(
    def_to_id: &BTreeMap<usize, usize>,
    intervals: &[(usize, usize)],
    p: &AnchoredPair,
) -> Option<(usize, usize)> {
    let (&ia, &ib) = (def_to_id.get(&p.a)?, def_to_id.get(&p.b)?);
    let lo = intervals[ia].0.max(intervals[ib].0);
    let hi = intervals[ia].1.min(intervals[ib].1);
    (hi > lo).then_some((lo, hi))
}

// TRLC-LINKS: REQ-TC-630
fn scan_peak(diff: &[i32]) -> usize {
    let (mut cur, mut peak) = (0i32, 0i32);
    for &d in diff {
        cur += d;
        peak = peak.max(cur);
    }
    peak.max(0) as usize
}

// TRLC-LINKS: REQ-TC-630
fn is_r_type(t: Type) -> bool {
    matches!(
        t,
        Type::I1 | Type::I32 | Type::U32 | Type::Q31 | Type::UQ32 | Type::F32 | Type::F40
    )
}

// TRLC-LINKS: REQ-TC-630
fn const_values(f: &Function) -> BTreeSet<Value> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| matches!(i.op, Opcode::Const | Opcode::Addr))
        .filter_map(|i| i.result)
        .collect()
}

// TRLC-LINKS: REQ-TC-630
fn used_outside_block(f: &Function, bi: usize) -> BTreeSet<Value> {
    let mut out: BTreeSet<Value> = f.blocks[bi].term.uses().into_iter().collect();
    for (k, b) in f.blocks.iter().enumerate() {
        if k == bi {
            continue;
        }
        for i in &b.insts {
            out.extend(i.args.iter().copied());
        }
        out.extend(b.term.uses());
    }
    out
}

// TRLC-LINKS: REQ-TC-630
fn debug_assert_valid_order(dag: &BlockDag, perm: &[usize]) {
    debug_assert_eq!(perm.len(), dag.n);
    let mut pos = vec![usize::MAX; dag.n];
    for (p, &orig) in perm.iter().enumerate() {
        debug_assert_eq!(pos[orig], usize::MAX);
        pos[orig] = p;
    }
    for (i, targets) in dag.succ.iter().enumerate() {
        for &j in targets {
            debug_assert!(pos[i] < pos[j], "dependence violated: {} -> {}", i, j);
        }
    }
}
