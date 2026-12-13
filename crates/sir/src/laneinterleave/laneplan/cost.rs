// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! What a lane plan costs: compute operations, memory pairs, transfers and the live peak of
//! the merged block in R/S register pairs (part of the lane planner, `docs/faust.md`).

use super::grow::{Kind, Plan, Planner};
use super::Adapter;
use std::collections::BTreeMap;

/// Live-value limit of the pressure-capped order (R/S pairs the reference keeps live).
const LIMIT: usize = 12;

/// The numbers of one plan.
pub(crate) struct Report {
    /// Compute operations of the block before and after pairing (pads included).
    comp: (usize, usize),
    /// Compute pairs, of which sign folds and pads.
    cpairs: usize,
    folds: usize,
    pads: usize,
    /// Memory pairs: one access for two words, and gathers/scatters (one access per lane).
    words: usize,
    split: usize,
    lane_loads: usize,
    dup: usize,
    /// Cross-lane operand transfers and lane-1 read-backs.
    xfers: (usize, usize),
    /// Live peak (R/S pairs) of the merged block in a pressure-capped order, unpaired peak.
    peak: (usize, usize),
}

impl Report {
    // TRLC-LINKS: REQ-TC-770
    pub(crate) fn new(p: &Planner, st: &Plan) -> Report {
        let pairs = st.pairs();
        let is = |k: Kind| move |(a, _): &&(usize, usize)| p.kind[*a] == k;
        let cpairs = pairs.iter().filter(is(Kind::Compute)).count();
        let mem: Vec<_> = pairs
            .iter()
            .filter(|(a, _)| p.kind[*a] != Kind::Compute)
            .collect();
        let split = mem.iter().filter(|(a, _)| p.is_split(*a)).count();
        let count = |a: Adapter| pairs.iter().filter(|(x, _)| st.adapter[*x] == a).count();
        let comp = p.kind.iter().filter(|k| **k == Kind::Compute).count();
        Report {
            comp: (comp, comp - cpairs + st.pads()),
            cpairs,
            folds: count(Adapter::SignFold),
            pads: st.pads(),
            words: mem.len() - split,
            split,
            lane_loads: st.loads.len(),
            dup: st.dup.iter().filter(|d| **d).count(),
            xfers: (st.made.len(), p.readbacks(st)),
            peak: (peak(p, st), peak(p, &Plan::unpaired(p))),
        }
    }
}

impl std::fmt::Display for Report {
    // TRLC-LINKS: REQ-TC-770
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let cov = 200.0 * self.cpairs as f64 / self.comp.0.max(1) as f64;
        write!(
            f,
            "compute {} -> {} ({} pairs, {cov:.0} % covered; {} sign folds, {} pads), \
             memory pairs {} + {} gathers + {} lane loads, dup {}, transfers {} (+ {} read-backs), \
             peak {} pairs (unpaired {})",
            self.comp.0,
            self.comp.1,
            self.cpairs,
            self.folds,
            self.pads,
            self.words,
            self.split,
            self.lane_loads,
            self.dup,
            self.xfers.0,
            self.xfers.1,
            self.peak.0,
            self.peak.1,
        )
    }
}

impl Plan {
    // TRLC-LINKS: REQ-TC-770
    fn unpaired(p: &Planner) -> Plan {
        Plan {
            partner: vec![None; p.insts.len()],
            adapter: vec![Adapter::Same; p.insts.len()],
            dup: vec![false; p.insts.len()],
            words: BTreeMap::new(),
            made: Default::default(),
            loads: Default::default(),
        }
    }
}

/// The merged block: one node per pair or unpaired instruction.
struct Merged {
    /// Node of each instruction.
    node: Vec<usize>,
    succ: Vec<Vec<usize>>,
    pred_count: Vec<usize>,
    /// Nodes reading the value each node defines (by node), and whether it lives out.
    readers: Vec<Vec<usize>>,
    live_out: Vec<bool>,
    /// Whether the node defines a register value (not a store, not an address).
    defines: Vec<bool>,
}

// TRLC-LINKS: REQ-TC-770
fn merge(p: &Planner, st: &Plan) -> Merged {
    let n = p.insts.len();
    let mut ids = BTreeMap::new();
    let node: Vec<usize> = (0..n)
        .map(|k| {
            let len = ids.len();
            *ids.entry(st.rep(k)).or_insert(len)
        })
        .collect();
    let m = ids.len();
    let mut g = Merged {
        node,
        succ: vec![Vec::new(); m],
        pred_count: vec![0; m],
        readers: vec![Vec::new(); m],
        live_out: vec![false; m],
        defines: vec![false; m],
    };
    for k in 0..n {
        link(p, &mut g, k);
    }
    g
}

// TRLC-LINKS: REQ-TC-770
fn link(p: &Planner, g: &mut Merged, k: usize) {
    let a = g.node[k];
    for &s in &p.dag.succ[k] {
        let b = g.node[s];
        let new = a != b && !g.succ[a].contains(&b);
        g.succ[a].extend(new.then_some(b));
        g.pred_count[b] += usize::from(new);
    }
    if let Some(v) = p.insts[k].result {
        link_value(p, g, (k, v));
    }
}

// TRLC-LINKS: REQ-TC-770
/// The readers and liveness of the value `v` instruction `k` defines.
fn link_value(p: &Planner, g: &mut Merged, (k, v): (usize, crate::ir::Value)) {
    let a = g.node[k];
    g.defines[a] |= matches!(p.kind[k], Kind::Compute | Kind::Load);
    let users = p.users.get(&v).map_or(&[][..], |u| &u[..]);
    for b in users.iter().map(|&u| g.node[u]) {
        if b != a && !g.readers[a].contains(&b) {
            g.readers[a].push(b);
        }
    }
    g.live_out[a] |= used_outside(p, v);
}

// TRLC-LINKS: REQ-TC-770
fn used_outside(p: &Planner, v: crate::ir::Value) -> bool {
    p.f.blocks.iter().any(|b| {
        let in_term = match &b.term {
            crate::ir::Term::Br(t) => t.args.contains(&v),
            crate::ir::Term::CondBr(c, a, e) => {
                *c == v || a.args.contains(&v) || e.args.contains(&v)
            }
            _ => false,
        };
        in_term
            || !std::ptr::eq(b.insts.as_ptr(), p.insts.as_ptr())
                && b.insts.iter().any(|i| i.args.contains(&v))
    })
}

// TRLC-LINKS: REQ-TC-770
/// Height of each node (longest path to a sink), the order's priority.
fn heights(g: &Merged) -> Vec<usize> {
    let m = g.succ.len();
    let order = topo(g);
    let mut h = vec![0usize; m];
    for &a in order.iter().rev() {
        h[a] = g.succ[a].iter().map(|&b| h[b] + 1).max().unwrap_or(0);
    }
    h
}

// TRLC-LINKS: REQ-TC-770
fn topo(g: &Merged) -> Vec<usize> {
    let mut indeg = g.pred_count.clone();
    let mut work: Vec<usize> = (0..indeg.len()).filter(|&a| indeg[a] == 0).collect();
    let mut out = Vec::new();
    while let Some(a) = work.pop() {
        out.push(a);
        work.extend(release(&mut indeg, &g.succ[a]));
    }
    out
}

// TRLC-LINKS: REQ-TC-770
/// Counts down the predecessors of `succ`; the nodes that became ready.
fn release(indeg: &mut [usize], succ: &[usize]) -> Vec<usize> {
    let mut ready = Vec::new();
    for &b in succ {
        indeg[b] -= 1;
        ready.extend((indeg[b] == 0).then_some(b));
    }
    ready
}

/// Liveness while ordering.
struct Live {
    left: Vec<usize>,
    live: usize,
}

// TRLC-LINKS: REQ-TC-770
/// Whether node `d` defines a value that dies in the block (not used after it).
fn dies_inside(g: &Merged, d: usize) -> bool {
    !g.live_out[d] && g.defines[d]
}

impl Live {
    // TRLC-LINKS: REQ-TC-770
    /// Values that become dead when `a` is placed, minus the one it defines.
    fn net(&self, g: &Merged, a: usize, readers_of: &[Vec<usize>]) -> isize {
        let dies = readers_of[a]
            .iter()
            .filter(|&&d| self.left[d] == 1 && dies_inside(g, d))
            .count();
        isize::from(g.defines[a]) - dies as isize
    }

    // TRLC-LINKS: REQ-TC-770
    fn place(&mut self, g: &Merged, a: usize, readers_of: &[Vec<usize>]) {
        for &d in &readers_of[a] {
            self.left[d] -= 1;
            let dies = self.left[d] == 0 && dies_inside(g, d);
            self.live = self.live.saturating_sub(usize::from(dies));
        }
        let read = !g.readers[a].is_empty() || g.live_out[a];
        self.live += usize::from(g.defines[a] && read);
    }
}

// TRLC-LINKS: REQ-TC-770
/// Live peak of the merged block of `st` in a pressure-capped list order: the highest node
/// first while fewer than [`LIMIT`] values are live, the best net live change above it.
pub(crate) fn peak(p: &Planner, st: &Plan) -> usize {
    let g = merge(p, st);
    let m = g.succ.len();
    let h = heights(&g);
    let readers_of = invert(&g.readers);
    let mut lv = Live {
        left: g.readers.iter().map(Vec::len).collect(),
        live: 0,
    };
    let mut indeg = g.pred_count.clone();
    let mut ready: Vec<usize> = (0..m).filter(|&a| indeg[a] == 0).collect();
    let mut top = 0;
    while !ready.is_empty() {
        let key = |a: &usize| {
            if lv.live < LIMIT {
                (0, h[*a] as isize)
            } else {
                (-lv.net(&g, *a, &readers_of), h[*a] as isize)
            }
        };
        let i = (0..ready.len())
            .max_by_key(|&i| key(&ready[i]))
            .unwrap_or(0);
        let a = ready.swap_remove(i);
        lv.place(&g, a, &readers_of);
        top = top.max(lv.live);
        ready.extend(release(&mut indeg, &g.succ[a]));
    }
    top
}

// TRLC-LINKS: REQ-TC-770
/// The values each node reads (the inverse of `readers`).
fn invert(readers: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new(); readers.len()];
    for (d, rs) in readers.iter().enumerate() {
        for &r in rs {
            out[r].push(d);
        }
    }
    out
}
