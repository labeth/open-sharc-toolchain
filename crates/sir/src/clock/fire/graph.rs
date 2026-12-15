// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Strongly connected component condensation and priority-ordered topological sort for
//! intra-stage WAR/RAW scheduling (docs/design/clocking.md section 4.21, REQ-TC-952).

use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};

/// Tarjan DFS state for strongly connected component condensation.
struct Tarjan<'a> {
    adj: &'a [BTreeSet<usize>],
    next_id: usize,
    index: Vec<Option<usize>>,
    low: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    comp_of: Vec<usize>,
    comps: Vec<Vec<usize>>,
}

impl<'a> Tarjan<'a> {
    // TRLC-LINKS: REQ-TC-952
    /// Initializes Tarjan traversal state for directed graph `adj`.
    fn new(adj: &'a [BTreeSet<usize>]) -> Self {
        let n = adj.len();
        Self {
            adj,
            next_id: 0,
            index: vec![None; n],
            low: vec![0; n],
            on_stack: vec![false; n],
            stack: Vec::new(),
            comp_of: vec![0; n],
            comps: Vec::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// Visits edge `v -> w` during Tarjan's DFS.
    fn visit_edge(&mut self, v: usize, w: usize) {
        if self.index[w].is_none() {
            self.dfs(w);
            self.low[v] = self.low[v].min(self.low[w]);
        } else if self.on_stack[w] {
            self.low[v] = self.low[v].min(self.index[w].unwrap());
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// Pops one strongly connected component rooted at `v` off the Tarjan stack.
    fn pop_comp(&mut self, v: usize) {
        let cid = self.comps.len();
        let mut comp = Vec::new();
        while let Some(w) = self.stack.pop() {
            self.on_stack[w] = false;
            self.comp_of[w] = cid;
            comp.push(w);
            if w == v {
                break;
            }
        }
        self.comps.push(comp);
    }

    // TRLC-LINKS: REQ-TC-952
    /// Visits node `v` during Tarjan's SCC traversal.
    fn dfs(&mut self, v: usize) {
        let id = self.next_id;
        self.next_id += 1;
        self.index[v] = Some(id);
        self.low[v] = id;
        self.stack.push(v);
        self.on_stack[v] = true;
        for &w in &self.adj[v] {
            self.visit_edge(v, w);
        }
        if self.low[v] == id {
            self.pop_comp(v);
        }
    }
}

// TRLC-LINKS: REQ-TC-952
/// Builds the condensation DAG `(cadj, indeg)` over `nc` components mapped by `comp_of`.
fn condensation(
    adj: &[BTreeSet<usize>],
    comp_of: &[usize],
    nc: usize,
) -> (Vec<BTreeSet<usize>>, Vec<usize>) {
    let mut cadj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nc];
    let mut indeg: Vec<usize> = vec![0; nc];
    let edges = adj
        .iter()
        .enumerate()
        .flat_map(|(u, nbrs)| nbrs.iter().map(move |&v| (comp_of[u], comp_of[v])));
    for (cu, cv) in edges {
        if cu != cv && cadj[cu].insert(cv) {
            indeg[cv] += 1;
        }
    }
    (cadj, indeg)
}

/// Priority key for a condensed strongly connected component.
type CompPrio = ((i64, u8), usize);

/// Min-heap of ready components ordered by `(priority, min_node, comp_id)`.
type ReadyHeap = BinaryHeap<Reverse<((i64, u8), usize, usize)>>;

// TRLC-LINKS: REQ-TC-952
/// Decrements in-degrees of `succs` and pushes newly ready components onto `heap`.
fn release_ready(
    succs: &BTreeSet<usize>,
    (indeg, cprio): (&mut [usize], &[CompPrio]),
    heap: &mut ReadyHeap,
) {
    for &nxt in succs {
        indeg[nxt] -= 1;
        if indeg[nxt] == 0 {
            heap.push(Reverse((cprio[nxt].0, cprio[nxt].1, nxt)));
        }
    }
}

// TRLC-LINKS: REQ-TC-952
/// Emits components in Kahn topological order, preferring smaller `cprio[c]` first.
fn kahn_pop(
    (cadj, mut indeg): (Vec<BTreeSet<usize>>, Vec<usize>),
    cprio: &[CompPrio],
    comps: &mut [Vec<usize>],
) -> Vec<Vec<usize>> {
    let mut heap: ReadyHeap = indeg
        .iter()
        .enumerate()
        .filter(|(_, &d)| d == 0)
        .map(|(c, _)| Reverse((cprio[c].0, cprio[c].1, c)))
        .collect();
    let mut order = Vec::with_capacity(comps.len());
    while let Some(Reverse((_, _, c))) = heap.pop() {
        order.push(std::mem::take(&mut comps[c]));
        release_ready(&cadj[c], (&mut indeg, cprio), &mut heap);
    }
    order
}

// TRLC-LINKS: REQ-TC-952
/// Returns strongly connected components of directed graph `adj` (edge `u -> v` means `u`
/// precedes `v`) in topological order, prioritizing components with smaller `priority[u]`.
pub(super) fn scc_topo_order(adj: &[BTreeSet<usize>], priority: &[(i64, u8)]) -> Vec<Vec<usize>> {
    if adj.is_empty() {
        return Vec::new();
    }
    let mut t = Tarjan::new(adj);
    for v in 0..adj.len() {
        if t.index[v].is_none() {
            t.dfs(v);
        }
    }
    for comp in &mut t.comps {
        comp.sort_by_key(|&u| (priority[u], u));
    }
    let nc = t.comps.len();
    let cprio: Vec<((i64, u8), usize)> = t
        .comps
        .iter()
        .map(|c| c.iter().map(|&u| (priority[u], u)).min().unwrap())
        .collect();
    let dag = condensation(adj, &t.comp_of, nc);
    kahn_pop(dag, &cprio, &mut t.comps)
}
