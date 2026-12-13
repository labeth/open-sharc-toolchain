// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Stages of a run's lane pairing: when the pairing is not convex in the run's dependence
//! graph (a value of the paired operations leaves through SISD code and comes back, as the
//! lane 1 tap of a delay line read at an index both lanes compute: the index pairs, the read
//! at another address does not), it is cut into stages, each convex, in an order the
//! dependences allow: stage s + 1 holds the paired operations that depend on stage s through
//! an unpaired operation. Every stage becomes regions of its own ([`super::build`]), and the run
//! is re-scheduled around them ([`schedule`]).
//!
//! Stage numbers grow along every dependence path and by one where the path leaves the pairing,
//! so no unpaired operation both depends on a stage and feeds it: a stage is convex. Partners
//! share a stage, and an operation that reads a pair input defined by a paired operation comes
//! a stage later (the input is read back from PEy or copied into it between the regions).

use super::{Pairing, Role, Run};
use crate::mir::{Reg, MI};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

/// Most stages one run's pairing is cut into (each costs a region's entry and exit; the
/// identifier has 4 bits for them).
const MAX_STAGES: usize = 8;

/// The stage of every paired operation (by run index, `None` for the others) and of the
/// highest stage reaching each other one.
struct Levels {
    paired: Vec<Option<usize>>,
    reached: Vec<Option<usize>>,
}

// TRLC-LINKS: REQ-TC-350
/// Lower bounds from region inputs: `d` in `out[x]` when lane 0 operation `x` (for its lane 1
/// partner too) reads an input pair one of whose values paired operation `d` defines.
fn input_floors(run: &Run, p: &Pairing) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new(); run.ops.len()];
    for (x, y) in super::lane0_ops(p) {
        let inputs = super::operand_pairs(run, p, (x, y))
            .into_iter()
            .filter(|ab| p.inputs.contains(ab));
        let defs = inputs
            .flat_map(|(a, b)| [a, b])
            .filter_map(|r| run.def.get(&r).copied());
        out[x].extend(defs.filter(|d| p.role.contains_key(d)));
    }
    out
}

// TRLC-LINKS: REQ-TC-350
/// The stage operation `k` needs from its predecessors (one more past an unpaired one).
fn needed(run: &Run, lv: &Levels, k: usize) -> Option<usize> {
    run.pred[k]
        .iter()
        .filter_map(|&j| match lv.paired[j] {
            Some(s) => Some(s),
            None => lv.reached[j].map(|s| s + 1),
        })
        .max()
}

// TRLC-LINKS: REQ-TC-350
/// One pass in program order: the stages of the paired operations raised to what their
/// predecessors and floors need, the reach of the others. `true` if a stage changed.
fn propagate(run: &Run, lv: &mut Levels, floors: &[Vec<usize>]) -> bool {
    let mut changed = false;
    for (k, floor_k) in floors.iter().enumerate() {
        let Some(cur) = lv.paired[k] else {
            lv.reached[k] = run.pred[k]
                .iter()
                .filter_map(|&j| lv.paired[j].or(lv.reached[j]))
                .max();
            continue;
        };
        let need = needed(run, lv, k);
        let floor = floor_k
            .iter()
            .filter_map(|d| lv.paired[*d].map(|s| s + 1))
            .max();
        let s = cur.max(need.unwrap_or(0)).max(floor.unwrap_or(0));
        changed |= s != cur;
        lv.paired[k] = Some(s);
        lv.reached[k] = Some(s);
    }
    changed
}

// TRLC-LINKS: REQ-TC-350, REQ-TC-597
/// Partners and atomic select triples take the higher of their stages; `true` if one changed.
fn unify(run: &Run, p: &Pairing, lv: &mut Levels) -> bool {
    let mut changed = false;
    for (&x, role) in &p.role {
        let Role::Lane0(y) = *role else { continue };
        let s = lv.paired[x].max(lv.paired[y]);
        changed |= lv.paired[x] != s || lv.paired[y] != s;
        lv.paired[x] = s;
        lv.paired[y] = s;
        if run.selects.contains_key(&x) {
            changed |= unify_select(lv, (x, y));
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-597
fn unify_select(lv: &mut Levels, (x, y): (usize, usize)) -> bool {
    let group = [x - 2, x - 1, x, y - 2, y - 1, y];
    let ms = group.into_iter().filter_map(|k| lv.paired[k]).max();
    let mut changed = false;
    for k in group {
        changed |= lv.paired[k] != ms;
        lv.paired[k] = ms;
    }
    changed
}

// TRLC-LINKS: REQ-TC-350
/// The stage of every operation of pairing `p`, or `None` when it needs more than
/// [`MAX_STAGES`] (or none exists: an operation would have to follow its own partner).
pub(super) fn stages(run: &Run, p: &Pairing) -> Option<BTreeMap<usize, usize>> {
    let floors = input_floors(run, p);
    let mut lv = Levels {
        paired: vec![None; run.ops.len()],
        reached: vec![None; run.ops.len()],
    };
    for k in p.role.keys() {
        lv.paired[*k] = Some(0);
    }
    loop {
        // Also follow the inputs a lane 1 operation reads from an earlier paired operation:
        // propagate handles lane 0 floors, unify carries them to the partner.
        let a = propagate(run, &mut lv, &floors);
        let b = unify(run, p, &mut lv);
        if lv.paired.iter().flatten().any(|s| *s >= MAX_STAGES) {
            return None;
        }
        if !a && !b {
            let mut st: BTreeMap<usize, usize> = (0..run.ops.len())
                .filter_map(|k| lv.paired[k].map(|s| (k, s)))
                .collect();
            sink_index_moves(run, p, &mut st);
            return Some(st);
        }
    }
}

// TRLC-LINKS: REQ-TC-350, REQ-TC-353
/// Index move pairs ([`super::gather`]) whose registers only paired operations read go to the
/// stage of those readers: a modify register then lives inside one region, from its move to
/// its gather (there are four per DAG), not across the SISD code between stages.
fn sink_index_moves(run: &Run, p: &Pairing, st: &mut BTreeMap<usize, usize>) {
    for (x, y) in super::lane0_ops(p) {
        if !super::gather::is_dag_move(run.mf, &run.ops[x]) {
            continue;
        }
        let readers: Vec<usize> = [x, y]
            .iter()
            .flat_map(|k| run.succ[*k].iter().copied())
            .collect();
        let target = readers
            .iter()
            .map(|r| st.get(r).copied())
            .collect::<Option<Vec<_>>>();
        if let Some(s) = target.and_then(|v| v.into_iter().min()) {
            let s = s.max(st[&x]);
            st.insert(x, s);
            st.insert(y, s);
        }
    }
}

// TRLC-LINKS: REQ-TC-350
/// Pairing `p` cut into its stages, each with the inputs its lane 0 operations read.
pub(super) fn split(run: &Run, p: &Pairing) -> Vec<Pairing> {
    let Some(st) = stages(run, p) else {
        return Vec::new();
    };
    let n = st.values().max().map_or(0, |m| m + 1);
    let mut out = vec![Pairing::default(); n];
    for (&k, role) in &p.role {
        let c = &mut out[st[&k]];
        c.role.insert(k, *role);
        c.swapped.extend(p.swapped.get(&k));
    }
    out.into_iter().map(|c| stage_inputs(run, p, c)).collect()
}

// TRLC-LINKS: REQ-TC-350
/// Stage `c` of pairing `p` with its inputs: the pairing's inputs its lane 0 operations read,
/// and the values of paired operations of other stages they read.
fn stage_inputs(run: &Run, p: &Pairing, mut c: Pairing) -> Pairing {
    let elsewhere = |r: &Reg| run.def.get(r).is_some_and(|d| !c.role.contains_key(d));
    let pairs: Vec<(usize, usize)> = super::lane0_ops(&c).collect();
    let mut inputs = BTreeSet::new();
    for xy in pairs {
        let used = super::operand_pairs(run, &c, xy).into_iter();
        inputs.extend(used.filter(|(a, b)| p.inputs.contains(&(*a, *b)) || elsewhere(a)));
    }
    c.inputs = inputs;
    c
}

/// The new order's items: unpaired operations of the run and regions.
struct Graph {
    /// The smallest run index of each node's operations.
    first: Vec<usize>,
    succ: Vec<BTreeSet<usize>>,
}

// TRLC-LINKS: REQ-TC-350
/// The nodes: one per kept region (`regions`), then one per remaining operation.
fn graph(run: &Run, regions: &[(Pairing, Vec<MI>)]) -> Graph {
    let (node_of, first) = nodes(run, regions);
    let mut succ = vec![BTreeSet::new(); first.len()];
    let edges = (0..run.ops.len()).flat_map(|k| run.succ[k].iter().map(move |j| (k, *j)));
    for (k, j) in edges.filter(|(k, j)| node_of[*k] != node_of[*j]) {
        succ[node_of[k]].insert(node_of[j]);
    }
    Graph { first, succ }
}

// TRLC-LINKS: REQ-TC-350
/// The node of every operation of the run and the smallest run index of every node: the
/// regions first, then one node per remaining operation.
fn nodes(run: &Run, regions: &[(Pairing, Vec<MI>)]) -> (Vec<usize>, Vec<usize>) {
    let mut node_of = vec![usize::MAX; run.ops.len()];
    for (r, (p, _)) in regions.iter().enumerate() {
        p.all_ops().for_each(|k| node_of[k] = r);
    }
    let mut first: Vec<usize> = regions
        .iter()
        .map(|(p, _)| p.all_ops().min().unwrap_or(0))
        .collect();
    for (k, node) in node_of.iter_mut().enumerate() {
        if *node == usize::MAX {
            *node = first.len();
            first.push(k);
        }
    }
    (node_of, first)
}

// TRLC-LINKS: REQ-TC-350
/// Each node's priority: the earliest run index of it or of anything that depends on it, so
/// what a region needs comes right before it and the rest keeps its place. `None` if the
/// nodes form a cycle.
fn keys(g: &Graph) -> Option<Vec<usize>> {
    let order = topo(g, &g.first)?;
    let mut key = g.first.clone();
    for &v in order.iter().rev() {
        let m = g.succ[v].iter().map(|s| key[*s]).min();
        key[v] = key[v].min(m.unwrap_or(usize::MAX));
    }
    Some(key)
}

// TRLC-LINKS: REQ-TC-350
/// A topological order of the nodes, smallest `prio` first among the ready ones; `None` if
/// they form a cycle.
fn topo(g: &Graph, prio: &[usize]) -> Option<Vec<usize>> {
    let nn = g.first.len();
    let mut indeg = vec![0usize; nn];
    for s in g.succ.iter().flatten() {
        indeg[*s] += 1;
    }
    let mut ready: BinaryHeap<Reverse<(usize, usize, usize)>> = (0..nn)
        .filter(|v| indeg[*v] == 0)
        .map(|v| Reverse((prio[v], g.first[v], v)))
        .collect();
    let mut out = Vec::with_capacity(nn);
    while let Some(Reverse((_, _, v))) = ready.pop() {
        out.push(v);
        for &s in &g.succ[v] {
            indeg[s] -= 1;
            let now = (indeg[s] == 0).then_some(Reverse((prio[s], g.first[s], s)));
            ready.extend(now);
        }
    }
    (out.len() == nn).then_some(out)
}

// TRLC-LINKS: REQ-TC-350
/// The run's operations re-ordered around the kept regions (pairing and code of each): every
/// dependence of the run kept, regions as single items. `None` if the regions cannot be
/// ordered (a cycle through unpaired operations).
pub(super) fn schedule(run: &Run, regions: Vec<(Pairing, Vec<MI>)>) -> Option<Vec<MI>> {
    let g = graph(run, &regions);
    let key = keys(&g)?;
    let order = topo(&g, &key)?;
    let mut code: Vec<Vec<MI>> = regions.into_iter().map(|(_, c)| c).collect();
    let mut out = Vec::new();
    for v in order {
        match code.get_mut(v) {
            Some(c) => out.append(c),
            None => out.push(run.ops[g.first[v]].clone()),
        }
    }
    Some(out)
}
