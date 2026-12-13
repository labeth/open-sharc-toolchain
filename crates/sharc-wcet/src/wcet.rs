// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Structural worst-case path over a reducible flow graph with bounded loops.
//!
//! Loops are the natural loops of the back edges (an edge to a dominator). Innermost first,
//! each loop becomes one node whose cost is `(B - 1) * iteration + exit + extra`, where
//! `iteration` is the longest path from the header back to it, `exit` the longest path from
//! the header out of the loop and `B` the bound on header executions per loop entry (the
//! last iteration leaves through an exit, so `B` iterations cost at most that). The function
//! is then the longest path from entry to exit of the acyclic graph that remains. An
//! irreducible graph (a cycle with two entries) is reported, not bounded.

use std::collections::{BTreeMap, BTreeSet};

/// The graph: node costs and edges with costs.
#[derive(Clone, Debug)]
pub struct Graph {
    pub cost: Vec<u64>,
    pub succs: Vec<BTreeMap<usize, u64>>,
    pub entry: usize,
    pub exit: usize,
}

/// A natural loop.
#[derive(Clone, Debug)]
pub struct Loop {
    pub header: usize,
    pub body: BTreeSet<usize>,
    /// Sources of back edges.
    pub latches: Vec<usize>,
    /// Nodes outside with an edge to the header.
    pub entries: Vec<usize>,
    pub parent: Option<usize>,
}

/// Result per loop.
#[derive(Clone, Debug, Default)]
pub struct LoopCost {
    pub bound: u64,
    pub iteration: u64,
    pub exit: u64,
    pub total: u64,
}

// TRLC-LINKS: REQ-TC-110
/// The predecessors of every node.
fn predecessors(g: &Graph) -> Vec<Vec<usize>> {
    let mut preds = vec![vec![]; g.cost.len()];
    for (u, s) in g.succs.iter().enumerate() {
        for &v in s.keys() {
            preds[v].push(u);
        }
    }
    preds
}

const UNDEF: usize = usize::MAX;

/// Immediate dominators being computed, with the reverse post-order numbers.
struct Dom<'a> {
    idom: Vec<usize>,
    rpo: &'a [usize],
}

impl Dom<'_> {
    // TRLC-LINKS: REQ-TC-110
    /// `x` moved up the dominator tree until it is not after `y` in reverse post-order.
    fn climb(&self, mut x: usize, y: usize) -> usize {
        while self.rpo[x] > self.rpo[y] {
            x = self.idom[x];
        }
        x
    }

    // TRLC-LINKS: REQ-TC-110
    /// The common dominator of `x` and `y`.
    fn intersect(&self, mut x: usize, mut y: usize) -> usize {
        while x != y {
            x = self.climb(x, y);
            y = self.climb(y, x);
        }
        x
    }

    // TRLC-LINKS: REQ-TC-110
    /// One pass over the nodes (after the entry) in reverse post-order: true if a dominator
    /// changed.
    fn sweep(&mut self, order: &[usize], preds: &[Vec<usize>]) -> bool {
        let mut changed = false;
        for &b in order.iter().skip(1) {
            let new = self.idom_of_preds(&preds[b]);
            if new != UNDEF && self.idom[b] != new {
                self.idom[b] = new;
                changed = true;
            }
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-110
    /// The dominator of a node from its processed predecessors.
    fn idom_of_preds(&self, preds: &[usize]) -> usize {
        let mut new = UNDEF;
        for &p in preds.iter().filter(|&&p| self.idom[p] != UNDEF) {
            new = if new == UNDEF {
                p
            } else {
                self.intersect(p, new)
            };
        }
        new
    }
}

// TRLC-LINKS: REQ-TC-110
/// Dominators (Cooper, Harvey, Kennedy: "A Simple, Fast Dominance Algorithm").
fn dominators(g: &Graph, order: &[usize], rpo: &[usize]) -> Vec<usize> {
    let preds = predecessors(g);
    let mut d = Dom {
        idom: vec![UNDEF; g.cost.len()],
        rpo,
    };
    d.idom[g.entry] = g.entry;
    while d.sweep(order, &preds) {}
    d.idom
}

// TRLC-LINKS: REQ-TC-110
/// Whether `a` dominates `b`.
fn dominates(idom: &[usize], (a, mut b): (usize, usize), entry: usize) -> bool {
    loop {
        if a == b {
            return true;
        }
        if b == entry || idom[b] == UNDEF {
            return false;
        }
        b = idom[b];
    }
}

// TRLC-LINKS: REQ-TC-110
/// Reverse post-order from the entry.
fn rpo(g: &Graph) -> (Vec<usize>, Vec<usize>) {
    let n = g.cost.len();
    let mut seen = vec![false; n];
    let mut post = Vec::new();
    let mut stack = vec![(g.entry, 0usize)];
    seen[g.entry] = true;
    while let Some((u, k)) = stack.pop() {
        let s: Vec<usize> = g.succs[u].keys().copied().collect();
        if k >= s.len() {
            post.push(u);
            continue;
        }
        stack.push((u, k + 1));
        let v = s[k];
        if !seen[v] {
            seen[v] = true;
            stack.push((v, 0));
        }
    }
    post.reverse();
    let mut idx = vec![UNDEF; n];
    for (i, &u) in post.iter().enumerate() {
        idx[u] = i;
    }
    (post, idx)
}

// TRLC-LINKS: REQ-TC-110
/// The latches of every loop header (sources of back edges). Errors on an irreducible graph.
fn back_edges(
    g: &Graph,
    (order, idx): (&[usize], &[usize]),
) -> Result<BTreeMap<usize, Vec<usize>>, String> {
    let idom = dominators(g, order, idx);
    let mut by_header: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let retreating = order
        .iter()
        .flat_map(|&u| g.succs[u].keys().map(move |&v| (u, v)))
        .filter(|&(u, v)| idx[v] <= idx[u]);
    for (u, v) in retreating {
        if !dominates(&idom, (v, u), g.entry) {
            return Err(format!(
                "irreducible flow: edge {u} -> {v} enters a cycle that has another entry"
            ));
        }
        by_header.entry(v).or_default().push(u);
    }
    Ok(by_header)
}

// TRLC-LINKS: REQ-TC-110
/// The natural loop of header `h` with its latches (over the reachable nodes).
fn natural_loop((h, latches): (usize, Vec<usize>), preds: &[Vec<usize>], idx: &[usize]) -> Loop {
    let mut body = BTreeSet::from([h]);
    let mut st: Vec<usize> = latches.clone();
    while let Some(x) = st.pop() {
        if body.insert(x) {
            st.extend(preds[x].iter().copied().filter(|&p| idx[p] != UNDEF));
        }
    }
    let entries = preds[h]
        .iter()
        .copied()
        .filter(|p| !body.contains(p) && idx[*p] != UNDEF)
        .collect();
    Loop {
        header: h,
        body,
        latches,
        entries,
        parent: None,
    }
}

// TRLC-LINKS: REQ-TC-110
/// Natural loops, innermost first. Errors on an irreducible graph.
pub fn loops(g: &Graph) -> Result<Vec<Loop>, String> {
    let (order, idx) = rpo(g);
    let by_header = back_edges(g, (&order, &idx))?;
    let preds = predecessors(g);
    let mut ls: Vec<Loop> = by_header
        .into_iter()
        .map(|hl| natural_loop(hl, &preds, &idx))
        .collect();
    ls.sort_by_key(|l| l.body.len());
    for i in 0..ls.len() {
        ls[i].parent = (i + 1..ls.len()).find(|&j| ls[j].body.contains(&ls[i].header));
    }
    Ok(ls)
}

type Edges = BTreeMap<usize, BTreeMap<usize, u64>>;

/// An acyclic graph: its nodes, edges and node weights.
struct Dag<'a> {
    nodes: &'a BTreeSet<usize>,
    edges: &'a Edges,
    w: &'a BTreeMap<usize, u64>,
}

impl Dag<'_> {
    // TRLC-LINKS: REQ-TC-110
    fn targets(&self, u: usize) -> Vec<usize> {
        self.edges
            .get(&u)
            .map(|e| e.keys().copied().collect())
            .unwrap_or_default()
    }

    // TRLC-LINKS: REQ-TC-110
    /// The nodes reachable from `src`.
    fn reach(&self, src: usize) -> BTreeSet<usize> {
        let mut reach = BTreeSet::from([src]);
        let mut st = vec![src];
        while let Some(u) = st.pop() {
            let new: Vec<usize> = self
                .targets(u)
                .into_iter()
                .filter(|v| self.nodes.contains(v) && reach.insert(*v))
                .collect();
            st.extend(new);
        }
        reach
    }

    // TRLC-LINKS: REQ-TC-110
    /// The in-degrees within `reach`.
    fn indegrees(&self, reach: &BTreeSet<usize>) -> BTreeMap<usize, usize> {
        let mut indeg: BTreeMap<usize, usize> = reach.iter().map(|&u| (u, 0)).collect();
        let inner = reach
            .iter()
            .flat_map(|&u| self.targets(u))
            .filter(|v| reach.contains(v));
        for v in inner {
            *indeg.get_mut(&v).unwrap() += 1;
        }
        indeg
    }

    // TRLC-LINKS: REQ-TC-110
    /// Longest path from `src`: distances (including node costs). Errors if a cycle remains.
    fn longest(&self, src: usize) -> Result<BTreeMap<usize, u64>, String> {
        // topological order (Kahn) of the nodes reachable from src
        let reach = self.reach(src);
        let mut indeg = self.indegrees(&reach);
        let mut q: Vec<usize> = indeg.iter().filter(|x| *x.1 == 0).map(|x| *x.0).collect();
        let mut dist: BTreeMap<usize, u64> = BTreeMap::new();
        dist.insert(src, self.w[&src]);
        let mut done = 0;
        while let Some(u) = q.pop() {
            done += 1;
            let du = dist.get(&u).copied();
            let out = self.edges.get(&u).into_iter().flatten();
            for (&v, &c) in out.filter(|(v, _)| reach.contains(v)) {
                self.relax(&mut dist, du, (v, c));
                q.extend(dec(&mut indeg, v).then_some(v));
            }
        }
        if done != reach.len() {
            return Err(
                "a cycle remains after collapsing the loops (loop with two headers?)".into(),
            );
        }
        Ok(dist)
    }

    // TRLC-LINKS: REQ-TC-110
    /// The distance of `v` over an edge of cost `c` from a node at distance `du`.
    fn relax(&self, dist: &mut BTreeMap<usize, u64>, du: Option<u64>, (v, c): (usize, u64)) {
        if let Some(du) = du {
            let d = du + c + self.w[&v];
            let e = dist.entry(v).or_insert(0);
            *e = (*e).max(d);
        }
    }
}

// TRLC-LINKS: REQ-TC-110
/// One edge into `v` processed: true when it was the last.
fn dec(indeg: &mut BTreeMap<usize, usize>, v: usize) -> bool {
    let k = indeg.get_mut(&v).unwrap();
    *k -= 1;
    *k == 0
}

// TRLC-LINKS: REQ-TC-110
/// Longest path through the acyclic graph `nodes`/`edges` from `src`: distances (including
/// node costs). Errors if a cycle remains.
fn longest(
    (nodes, edges): (&BTreeSet<usize>, &Edges),
    w: &BTreeMap<usize, u64>,
    src: usize,
) -> Result<BTreeMap<usize, u64>, String> {
    Dag { nodes, edges, w }.longest(src)
}

/// What the worst case of the loops needs: `bound(loop)` the header executions per entry
/// (`Err` = not bounded: computed with 1 and reported); `extra(loop)` cycles added once per
/// loop entry (first misses of the instruction cache); `total(loop)` the flow fact of
/// [`worst_flow`].
#[derive(Debug)]
pub struct LoopFacts<B, X, T> {
    pub bound: B,
    pub extra: X,
    pub total: T,
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-111
/// Worst-case cost from entry to exit with `bound` and `extra` of [`LoopFacts`]. Returns the
/// total (`None` when the exit is not reachable), the per-loop costs and the unbounded loops'
/// messages.
#[allow(clippy::type_complexity)]
pub fn worst(
    g: &Graph,
    ls: &[Loop],
    (bound, extra): (
        impl FnMut(usize, &Loop) -> Result<u64, String>,
        impl Fn(usize) -> u64,
    ),
) -> Result<(Option<u64>, Vec<LoopCost>, Vec<String>), String> {
    worst_flow(
        g,
        ls,
        LoopFacts {
            bound,
            extra,
            total: |_| None,
        },
    )
}

/// The graph with the loops collapsed so far.
struct Quotient {
    /// The node (or collapsed loop) each original node is part of.
    rep: Vec<usize>,
    w: BTreeMap<usize, u64>,
    edges: Edges,
    flow_extra: u64,
    unb: Vec<String>,
}

/// A loop's edges: inside (without the back edges), back to the header and leaving it.
#[derive(Default)]
struct LoopEdges {
    local: Edges,
    back: Vec<(usize, u64)>,
    exits: Vec<(usize, usize, u64)>,
}

impl Quotient {
    // TRLC-LINKS: REQ-TC-110
    fn loop_edges(&self, members: &BTreeSet<usize>, h: usize) -> LoopEdges {
        let mut le = LoopEdges::default();
        let out = members.iter().flat_map(|u| {
            self.edges
                .get(u)
                .into_iter()
                .flatten()
                .map(move |(v, c)| (*u, *v, *c))
        });
        for (u, v, c) in out {
            if v == h {
                le.back.push((u, c));
            } else if members.contains(&v) {
                le.local.entry(u).or_default().insert(v, c);
            } else {
                le.exits.push((u, v, c));
            }
        }
        le
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-111, REQ-TC-112
    /// The bound used for loop `k` (a flow-fact loop counts once and adds its total).
    fn bound<B, X, T>(
        &mut self,
        (k, l): (usize, &Loop),
        iter: u64,
        f: &mut LoopFacts<B, X, T>,
    ) -> u64
    where
        B: FnMut(usize, &Loop) -> Result<u64, String>,
        T: Fn(usize) -> Option<u64>,
    {
        match ((f.total)(k), (f.bound)(k, l)) {
            (Some(t), _) => {
                self.flow_extra = self.flow_extra.saturating_add(t.saturating_mul(iter));
                1
            }
            (None, Ok(b)) => b.max(1),
            (None, Err(m)) => {
                self.unb.push(m);
                1
            }
        }
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-112
    /// Loop `k` costed and collapsed into node `sup`.
    fn collapse<B, X, T>(
        &mut self,
        (k, l): (usize, &Loop),
        f: &mut LoopFacts<B, X, T>,
    ) -> Result<LoopCost, String>
    where
        B: FnMut(usize, &Loop) -> Result<u64, String>,
        X: Fn(usize) -> u64,
        T: Fn(usize) -> Option<u64>,
    {
        let sup = self.rep.len() + k;
        let members: BTreeSet<usize> = l.body.iter().map(|&u| self.rep[u]).collect();
        let h = self.rep[l.header];
        let le = self.loop_edges(&members, h);
        let dist = longest((&members, &le.local), &self.w, h)?;
        let iter = le
            .back
            .iter()
            .filter_map(|(u, c)| dist.get(u).map(|d| d + c))
            .max()
            .unwrap_or(0);
        let exit = le
            .exits
            .iter()
            .filter_map(|(u, _, c)| dist.get(u).map(|d| d + c))
            .max();
        let b = self.bound((k, l), iter, f);
        let total = exit.map(|e| (b - 1) * iter + e + (f.extra)(k));
        for &u in &l.body {
            self.rep[u] = sup;
        }
        self.w.insert(sup, total.unwrap_or(0));
        self.edges = merged_edges(
            std::mem::take(&mut self.edges),
            (&members, sup),
            total.is_some(),
        );
        Ok(LoopCost {
            bound: b,
            iteration: iter,
            exit: exit.unwrap_or(0),
            total: total.unwrap_or(0),
        })
    }
}

// TRLC-LINKS: REQ-TC-110
/// Node `x`, or `sup` if it is one of the loop `members`.
fn rep_of(x: usize, (members, sup): (&BTreeSet<usize>, usize)) -> usize {
    if members.contains(&x) {
        sup
    } else {
        x
    }
}

// TRLC-LINKS: REQ-TC-110
/// The edges with the loop `members` replaced by node `sup` (its exit edges dropped when the
/// loop has no exit path, `exits`).
fn merged_edges(edges: Edges, (members, sup): (&BTreeSet<usize>, usize), exits: bool) -> Edges {
    let mut new_edges: Edges = BTreeMap::new();
    let all = edges
        .into_iter()
        .flat_map(|(u, es)| es.into_iter().map(move |(v, c)| (u, v, c)));
    for (u, v, c) in all {
        let (u2, v2) = (rep_of(u, (members, sup)), rep_of(v, (members, sup)));
        let from_loop = u2 == sup;
        if from_loop && (v2 == sup || !exits) {
            continue;
        }
        // costs of exit edges are inside the loop's total
        let c = if from_loop { 0 } else { c };
        let e = new_edges.entry(u2).or_default().entry(v2).or_insert(0);
        *e = (*e).max(c);
    }
    new_edges
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-112
/// [`worst`] with flow facts: `total(loop)` = the loop body's executions summed over all its
/// entries during one run of the graph. Such a loop counts one pass per entry (its exit
/// path), and the graph pays `total * iteration` once: with h header executions over e
/// entries, h - e passes take an iteration and e an exit, and h - e <= total.
#[allow(clippy::type_complexity)]
pub fn worst_flow<B, X, T>(
    g: &Graph,
    ls: &[Loop],
    mut f: LoopFacts<B, X, T>,
) -> Result<(Option<u64>, Vec<LoopCost>, Vec<String>), String>
where
    B: FnMut(usize, &Loop) -> Result<u64, String>,
    X: Fn(usize) -> u64,
    T: Fn(usize) -> Option<u64>,
{
    let n = g.cost.len();
    let mut q = Quotient {
        rep: (0..n).collect(),
        w: (0..n).map(|u| (u, g.cost[u])).collect(),
        edges: BTreeMap::new(),
        flow_extra: 0,
        unb: vec![],
    };
    // edges of the current quotient graph
    for (u, s) in g.succs.iter().enumerate() {
        for (&v, &c) in s {
            let e = q.edges.entry(u).or_default().entry(v).or_insert(0);
            *e = (*e).max(c);
        }
    }
    let mut costs = Vec::with_capacity(ls.len());
    for (k, l) in ls.iter().enumerate() {
        costs.push(q.collapse((k, l), &mut f)?);
    }
    let all: BTreeSet<usize> = q.w.keys().copied().collect();
    let dist = longest((&all, &q.edges), &q.w, q.rep[g.entry])?;
    Ok((
        dist.get(&q.rep[g.exit])
            .map(|d| d.saturating_add(q.flow_extra)),
        costs,
        q.unb,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph(cost: &[u64], e: &[(usize, usize, u64)]) -> Graph {
        let mut succs = vec![BTreeMap::new(); cost.len()];
        for &(a, b, c) in e {
            succs[a].insert(b, c);
        }
        Graph {
            cost: cost.to_vec(),
            succs,
            entry: 0,
            exit: cost.len() - 1,
        }
    }

    // TRLC-LINKS: REQ-TC-110
    #[test]
    fn straight_and_branch() {
        let g = graph(&[1, 5, 2, 1], &[(0, 1, 0), (0, 2, 3), (1, 3, 0), (2, 3, 0)]);
        let ls = loops(&g).unwrap();
        let (t, _, _) = worst(&g, &ls, (|_, _| Ok(1), |_| 0)).unwrap();
        assert_eq!(t, Some(7));
    }

    // TRLC-LINKS: REQ-TC-110
    #[test]
    fn nested_loops() {
        // 0 -> 1 (outer header) -> 2 (inner header) -> 3 -> 2 | 4 -> 1 | 5
        let g = graph(
            &[1, 1, 2, 3, 1, 1],
            &[
                (0, 1, 0),
                (1, 2, 0),
                (2, 3, 0),
                (3, 2, 0),
                (3, 4, 0),
                (4, 1, 0),
                (4, 5, 0),
            ],
        );
        let ls = loops(&g).unwrap();
        assert_eq!(ls.len(), 2);
        let (t, c, u) = worst(&g, &ls, (|k, _| Ok(if k == 0 { 4 } else { 3 }), |_| 0)).unwrap();
        assert!(u.is_empty());
        // inner: 4 iterations of (2 + 3) = 20; outer iteration 1 + 20 + 1 = 22, 3 times
        assert_eq!(c[0].total, 20);
        assert_eq!(t, Some(1 + 3 * 22 + 1));
    }

    // TRLC-LINKS: REQ-TC-110
    #[test]
    fn irreducible() {
        let g = graph(
            &[1, 1, 1, 1],
            &[(0, 1, 0), (0, 2, 0), (1, 2, 0), (2, 1, 0), (2, 3, 0)],
        );
        assert!(loops(&g).is_err());
    }
}
