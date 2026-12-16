// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The times of the constructive core (docs/design/ksyn.md 5.5 layer 2): iterative modulo
//! scheduling with eviction over [`crate::rows`], the serial driver, the sink pass and the
//! placement of loads next to their readers.

use std::collections::BTreeSet;

mod exact;
pub(crate) mod swing;

pub(crate) use exact::align;
pub use exact::Carry;

use crate::ir::{read_early, Edge, Kind, Unit};
use crate::mrt::Bus;
use crate::rows::Rows;

/// One load instruction: the load op, its time and bus, and the readers it serves (op,
/// operand position).
#[derive(Clone, Debug)]
pub struct LoadAt {
    pub op: usize,
    pub t: i32,
    pub bus: Bus,
    pub uses: Vec<(usize, usize)>,
}

/// Placements per node an [`Ims::run`] may make (evictions included).
const BUDGET: usize = 30;
/// Eviction costs (see [`Ims::evict_cost`]): per earlier eviction of the node, for a node
/// whose window is one row, for a row a hazard rule keeps, for the anchored guard.
pub(super) const REVISIT_COST: u32 = 4;
pub(super) const NARROW_COST: u32 = 8;
pub(super) const HAZARD_COST: u32 = 50;
pub(super) const GUARD_COST: u32 = 10_000;

/// The scheduler of one run at one II.
pub struct Ims<'c, 'a> {
    pub rows: Rows<'c, 'a>,
    /// Time relations between nodes (plain loads and the flag op folded in).
    pub(super) edges: Vec<Edge>,
    pub(super) ins: Vec<Vec<usize>>,
    pub(super) outs: Vec<Vec<usize>>,
    /// Earliest and latest start of each node from the edges alone (and the anchor).
    pub(super) est: Vec<i32>,
    pub(super) lst: Vec<i32>,
    /// The guard's block is fixed at this time and never evicted (REQ-TC-875).
    pub(super) anchor: Option<i32>,
    pub(super) rank: Vec<usize>,
    /// Times each node was evicted (a node evicted often costs more to evict again).
    pub(super) evicted: Vec<u32>,
    /// Placements [`Ims::iterate`] may still make.
    pub(super) budget: usize,
    pub loads: Vec<LoadAt>,
    /// Why [`Ims::run`] stopped.
    pub note: String,
    /// The exact model of this II once built (kept for refinement, REQ-TC-896).
    exact: Option<exact::Model>,
    /// A solve of the exact model hit the wall-clock safety cap: the run must fail loudly
    /// rather than give a result that depends on the machine.
    pub capped: bool,
}

/// Its name only: the state is large and holds references to shared data.
impl<'c, 'a> std::fmt::Debug for Ims<'c, 'a> {
    // TRLC-LINKS: REQ-TC-874
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Ims").finish_non_exhaustive()
    }
}

// TRLC-LINKS: REQ-TC-874
/// Instructions before its node's time at which op `u` reads operand `pos`.
pub(crate) fn early(r: &Rows, u: usize, pos: usize) -> i32 {
    let k = &r.cx.g.ops[u].kind;
    match k {
        Kind::Gather { .. } if pos == 0 => crate::ir::gather_lead(&r.cx.m, k),
        // a conditional lane store reads its value in its own instruction (REQ-TC-902)
        _ if r.cx.tf_lane(u) => 0,
        _ => read_early(k, pos),
    }
}

// TRLC-LINKS: REQ-TC-874
/// The edges between nodes at `r.ii`: the graph's with the flag op folded into the guard,
/// a reader at most II after its value's write, and a select after the other readers of
/// its else operand.
fn node_edges(r: &Rows) -> Vec<Edge> {
    let fold = |e: &Edge| {
        let ((from, a), (to, b)) = (r.node_of(e.from), r.node_of(e.to));
        Edge {
            from,
            to,
            lat: e.lat + a - b,
            ..*e
        }
    };
    let mut out: Vec<Edge> = r.cx.g.edges.iter().map(fold).collect();
    out.extend(reach_edges(r).iter().map(fold));
    out.retain(|e| e.from != e.to || e.dist > 0);
    out
}

// TRLC-LINKS: REQ-TC-874
/// A reader of a value at most II after its write (the value's next copy takes the
/// register then; a load's first instruction, see [`Ims::split_loads`]), and a select no earlier than the other readers of its else operand.
fn reach_edges(r: &Rows) -> Vec<Edge> {
    let g = &r.cx.g;
    let mut out = Vec::new();
    for (v, uses) in g.uses.iter().enumerate() {
        let Some(p) = g.prod[v] else {
            continue;
        };
        for &(u, pos) in uses {
            let lat = -r.ii - early(r, u, pos);
            out.push(Edge {
                from: u,
                to: p,
                lat,
                dist: 0,
                data: false,
            });
        }
        let sels = uses
            .iter()
            .filter(|u| u.1 == 3 && r.cx.unit(u.0) == Unit::Sel);
        for &(s, _) in sels {
            let others = uses.iter().filter(|u| u.0 != s);
            out.extend(others.map(|u| Edge {
                from: u.0,
                to: s,
                lat: 0,
                dist: 0,
                data: false,
            }));
        }
    }
    out
}

impl<'c, 'a> Ims<'c, 'a> {
    // TRLC-LINKS: REQ-TC-874, REQ-TC-875
    /// The scheduler over `rows`, the guard's call fixed at `anchor` if given; `None` when
    /// a recurrence does not fit in the II or the anchor leaves a node no time.
    pub fn new(rows: Rows<'c, 'a>, anchor: Option<i32>) -> Option<Self> {
        let n = rows.cx.g.ops.len();
        let edges = node_edges(&rows);
        let mut ins = vec![Vec::new(); n];
        let mut outs = vec![Vec::new(); n];
        for (k, e) in edges.iter().enumerate() {
            ins[e.to].push(k);
            outs[e.from].push(k);
        }
        let none = Vec::new;
        let mut s = Ims {
            rows,
            edges,
            ins,
            outs,
            est: none(),
            lst: none(),
            anchor,
            rank: Vec::new(),
            evicted: vec![0; n],
            budget: 0,
            loads: Vec::new(),
            note: String::new(),
            exact: None,
            capped: false,
        };
        let guard = (0..n).find(|&o| s.rows.cx.unit(o) == Unit::Call);
        s.anchor = anchor.filter(|_| guard.is_some());
        let fixed = guard.zip(s.anchor);
        (s.est, s.lst) = s.bounds(fixed)?;
        s.rank = s.ranks();

        Some(s)
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-875
    /// The earliest and latest starts: the longest paths over the edges from the nodes'
    /// own leads and back from the last time, with node `fixed.0` at time `fixed.1`.
    fn bounds(&self, fixed: Option<(usize, i32)>) -> Option<(Vec<i32>, Vec<i32>)> {
        let r = &self.rows;
        let n = r.cx.g.ops.len();
        let mut est: Vec<i32> = (0..n).map(|o| r.lead(o)).collect();
        let mut lst = vec![self.limit(); n];
        if let Some((g, t)) = fixed {
            (est[g], lst[g]) = (est[g].max(t), t);
        }
        self.relax(&mut est, &mut lst)?;
        let fits = fixed.is_none() || (0..n).all(|o| est[o] <= lst[o]);
        fits.then_some((est, lst))
    }

    // TRLC-LINKS: REQ-TC-874
    /// The urgency of each node: its latest start when the nodes of each one-row field
    /// take different rows (an order, not a bound).
    fn urgency(&self) -> Vec<i32> {
        let (mut est, mut lst) = (self.est.clone(), self.lst.clone());
        for _ in 0..3 {
            for class in self.classes() {
                self.spread(&class, &mut est, &mut lst);
            }
            if self.relax(&mut est, &mut lst).is_none() {
                break;
            }
        }
        lst
    }

    // TRLC-LINKS: REQ-TC-874
    /// Longest paths: every edge raises its head's earliest and lowers its tail's latest
    /// start; `None` when they do not settle (a recurrence longer than the II).
    fn relax(&self, est: &mut [i32], lst: &mut [i32]) -> Option<()> {
        let ii = self.rows.ii;
        let w = |e: &Edge| e.lat - e.dist as i32 * ii;
        for _ in 0..=est.len() + 1 {
            let mut changed = false;
            for e in &self.edges {
                let (lo, hi) = (est[e.from] + w(e), lst[e.to] - w(e));
                changed |= lo > est[e.to] || hi < lst[e.from];
                est[e.to] = est[e.to].max(lo);
                lst[e.from] = lst[e.from].min(hi);
            }
            if !changed {
                return Some(());
            }
        }
        None
    }

    // TRLC-LINKS: REQ-TC-874
    /// The nodes that take one row each of one field: ALU ops, multiplies, and the accesses
    /// of the DM bus alone.
    fn classes(&self) -> Vec<Vec<usize>> {
        let r = &self.rows;
        let nodes = || (0..r.cx.g.ops.len()).filter(|&o| r.is_node(o));
        let unit = |o: usize, u: Unit| r.cx.unit(o) == u;
        let dm = |o: &usize| crate::rows::region_of(r.cx, *o).is_some() && r.buses(*o) == [Bus::Dm];
        vec![
            nodes()
                .filter(|&o| unit(o, Unit::Alu) || unit(o, Unit::Sel))
                .collect(),
            nodes().filter(|&o| unit(o, Unit::Mul)).collect(),
            nodes().filter(dm).collect(),
        ]
    }

    // TRLC-LINKS: REQ-TC-874
    /// The nodes of `class` take different rows: in order of their latest starts each is
    /// at least its rows before the next, and likewise forward from their earliest starts.
    fn spread(&self, class: &[usize], est: &mut [i32], lst: &mut [i32]) {
        let rows = |o: usize| 1 + self.rows.lead(o);
        let mut by: Vec<usize> = class.to_vec();
        by.sort_by_key(|&o| (std::cmp::Reverse(lst[o]), o));
        let mut next = i32::MAX;
        for &o in &by {
            lst[o] = lst[o].min(next.saturating_sub(1));
            next = lst[o] - rows(o) + 1;
        }
        by.sort_by_key(|&o| (est[o], o));
        let mut prev = i32::MIN;
        for &o in &by {
            est[o] = est[o].max(prev.saturating_add(rows(o)));
            prev = est[o];
        }
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-875
    /// The order nodes are taken in: the guard's block, then by latest start (the least
    /// first; a load right after its first reader), earliest start and program order; the
    /// serial driver: program order, a load right before its first successor in the
    /// iteration (so loaded values do not wait in registers, REQ-TC-872).
    fn ranks(&self) -> Vec<usize> {
        let r = &self.rows;
        let n = r.cx.g.ops.len();
        let guard = |o: usize| r.cx.unit(o) == Unit::Call;
        let mut order: Vec<usize> = (0..n).collect();
        if !r.p.serial {
            let due = self.urgency();
            let first = |l: usize| {
                r.cx.g.uses[r.cx.g.ops[l].dsts[0]]
                    .iter()
                    .map(|u| due[r.node_of(u.0).0])
                    .min()
            };
            let key = |o: usize| {
                if r.is_load(o) {
                    (first(o).unwrap_or(due[o]), 1)
                } else {
                    (due[o], 0)
                }
            };
            order.sort_by_key(|&o| (!guard(o), key(o), self.est[o], o));
        } else {
            order.sort_by_key(|&o| (self.serial_key(o), o));
        }
        let mut rank = vec![0; n];
        order.iter().enumerate().for_each(|(k, &o)| rank[o] = k);
        rank
    }

    // TRLC-LINKS: REQ-TC-872
    /// The serial driver's place of node `o`: its program position, a load's that of its
    /// first successor in the iteration (taken before it).
    fn serial_key(&self, o: usize) -> (usize, u8) {
        if !self.rows.is_load(o) {
            return (o, 1);
        }
        let next = self.outs[o]
            .iter()
            .map(|&e| self.edges[e])
            .filter(|e| e.dist == 0)
            .map(|e| e.to)
            .min();
        (next.unwrap_or(o), 0)
    }

    // TRLC-LINKS: REQ-TC-874
    /// The last time a part may have.
    pub(super) fn limit(&self) -> i32 {
        self.rows.p.stages.max(1) * self.rows.ii - 1
    }

    // TRLC-LINKS: REQ-TC-874
    /// The window of node `o` from its placed neighbours: earliest and latest time.
    pub(super) fn window(&self, o: usize) -> (i32, i32) {
        let ii = self.rows.ii;
        let t = &self.rows.t;
        let lo = self.ins[o]
            .iter()
            .map(|&e| self.edges[e])
            .filter_map(|e| Some(t[e.from]? + e.lat - e.dist as i32 * ii))
            .fold(self.est[o], i32::max);
        let hi = self.outs[o]
            .iter()
            .map(|&e| self.edges[e])
            .filter_map(|e| Some(t[e.to]? + e.dist as i32 * ii - e.lat))
            .fold(self.lst[o], i32::min);
        (lo, hi)
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-872
    /// The times: every node placed with every edge kept, or `false` (the note says why).
    /// The serial driver takes the nodes in program order, each after the one before; else
    /// (`backward`) the backward pass places what it can, and iterative modulo scheduling
    /// the rest.
    pub fn run(&mut self, backward: bool) -> bool {
        if self.rows.p.serial {
            return self.serial_run();
        }
        if backward {
            self.backward();
        }
        let n = self.rows.cx.g.ops.len();
        let queue: BTreeSet<(usize, usize)> = (0..n)
            .filter(|&o| self.rows.is_node(o) && self.rows.t[o].is_none())
            .map(|o| (self.rank[o], o))
            .collect();
        self.iterate(queue)
    }

    // TRLC-LINKS: REQ-TC-872
    /// The serial driver: the nodes in program order, each at the first row after the one
    /// before that fits; nothing is evicted.
    fn serial_run(&mut self) -> bool {
        let n = self.rows.cx.g.ops.len();
        let mut order: Vec<usize> = (0..n).filter(|&o| self.rows.is_node(o)).collect();
        order.sort_by_key(|&o| self.rank[o]);
        let mut front = 0;
        for o in order {
            let lo = self.window(o).0.max(front + self.refreshes(o, front));
            let Some(t) = (lo..=self.lst[o]).find(|&t| self.rows.fits(o, t)) else {
                self.note = format!("serial: op {o} has no row from {lo}");
                return false;
            };
            self.rows.put(o, t);
            front = t + 1;
        }
        self.note = "a loop-carried edge is broken".into();
        self.edges_hold()
    }

    // TRLC-LINKS: REQ-TC-872
    /// The rows the serial driver leaves free before node `o` (first free row `front`) for
    /// second loads of the values of [`crate::rows::Params::refresh`]: one for each such
    /// value `o` reads whose load and placed reads all lie before the row before `front`,
    /// and one for each placed load of such a value whose word `o` stores while a
    /// statement not placed yet reads the value. The loads of [`Ims::split_loads`] take
    /// them, so the value does not wait in a register across statements that do not read
    /// it, and when its word is stored it waits only from the store on.
    fn refreshes(&self, o: usize, front: i32) -> i32 {
        if self.rows.p.refresh.is_empty() {
            return 0;
        }
        let g = &self.rows.cx.g;
        let ops = (0..g.ops.len()).filter(|&u| self.rows.node_of(u).0 == o);
        let mut loads: BTreeSet<usize> = ops
            .flat_map(|u| g.ops[u].srcs.iter().copied())
            .filter_map(|v| self.stale(v, front))
            .collect();
        let stored = self.ins[o]
            .iter()
            .map(|&e| self.edges[e])
            .filter(|e| !e.data && e.dist == 0)
            .map(|e| e.from)
            .filter(|&l| self.read_after(l, o));
        loads.extend(stored);
        loads.len() as i32
    }

    // TRLC-LINKS: REQ-TC-872
    /// The placed load of `v`, a value of [`crate::rows::Params::refresh`], when its load and
    /// its placed reads all lie before the row before `front`.
    fn stale(&self, v: usize, front: i32) -> Option<usize> {
        let r = &self.rows;
        let l = r.cx.g.prod[v].filter(|&l| self.reloaded(l))?;
        let last = r.cx.g.uses[v]
            .iter()
            .filter(|x| r.t[r.node_of(x.0).0].is_some())
            .map(|&x| self.read_time(x))
            .fold(r.t[l]?, i32::max);
        (front > last + 1).then_some(l)
    }

    // TRLC-LINKS: REQ-TC-872
    /// Whether `l` is a placed load of a value of [`crate::rows::Params::refresh`] that a
    /// node other than `o` and not placed yet reads.
    fn read_after(&self, l: usize, o: usize) -> bool {
        let r = &self.rows;
        let later = |x: &(usize, usize)| {
            let n = r.node_of(x.0).0;
            n != o && r.t[n].is_none()
        };
        self.reloaded(l) && r.t[l].is_some() && r.cx.g.uses[r.cx.g.ops[l].dsts[0]].iter().any(later)
    }

    // TRLC-LINKS: REQ-TC-872
    /// Whether op `l` loads a value of [`crate::rows::Params::refresh`].
    fn reloaded(&self, l: usize) -> bool {
        let r = &self.rows;
        r.is_load(l) && r.p.refresh.contains(&r.cx.g.ops[l].dsts[0])
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-875, REQ-TC-891
    /// The backward pass: the guard's block at its anchor, then from the last row down each
    /// row takes the nodes whose successors in the iteration are placed and whose window
    /// holds the row, the latest window start first (it has the least room left), so each
    /// node is placed with its successors fixed and its window open below. A node whose
    /// window the rows pass is left to [`Ims::iterate`].
    fn backward(&mut self) {
        let n = self.rows.cx.g.ops.len();
        if let Some(a) = self.anchor {
            let g = (0..n).find(|&o| self.rows.cx.unit(o) == Unit::Call);
            g.map(|g| self.rows.put(g, a));
        }
        let mut left: Vec<usize> = (0..n)
            .filter(|&o| self.rows.is_node(o) && self.rows.t[o].is_none())
            .collect();
        for t in (0..=self.limit()).rev() {
            let ready = self.ready_at(&left, t);
            let took: Vec<usize> = ready.into_iter().filter(|&o| self.rows.put(o, t)).collect();
            left.retain(|x| !took.contains(x));
        }
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-891
    /// The nodes of `left` that may take row `t` in the backward pass, in the order they
    /// try it.
    fn ready_at(&self, left: &[usize], t: i32) -> Vec<usize> {
        let mut ready: Vec<(i32, usize)> = left
            .iter()
            .filter(|&&o| self.succs_placed(o))
            .map(|&o| (self.window(o), o))
            .filter(|&((lo, hi), _)| lo <= t && t <= hi)
            .map(|((lo, _), o)| (lo, o))
            .collect();
        ready.sort_by_key(|&(lo, o)| (std::cmp::Reverse(lo), self.rank[o]));
        ready.into_iter().map(|x| x.1).collect()
    }

    // TRLC-LINKS: REQ-TC-874
    /// Whether every successor of node `o` in the iteration is placed.
    pub(super) fn succs_placed(&self, o: usize) -> bool {
        self.outs[o]
            .iter()
            .map(|&e| self.edges[e])
            .filter(|e| e.dist == 0 && e.lat >= 0)
            .all(|e| self.rows.t[e.to].is_some())
    }

    // TRLC-LINKS: REQ-TC-874
    /// Iterative modulo scheduling over the nodes of `queue`: each takes a free row of its
    /// window or evicts the nodes in its way, within the budget.
    pub(super) fn iterate(&mut self, mut queue: BTreeSet<(usize, usize)>) -> bool {
        self.budget = BUDGET * self.rows.cx.g.ops.len() + 200;
        while let Some((_, o)) = queue.pop_first() {
            self.budget -= 1;
            if !self.step(o, &mut queue) {
                return false;
            }
        }
        self.note = "a loop-carried edge is broken".into();
        self.edges_hold()
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-879
    /// One placement of node `o`: a load with placed readers and no row before them delays
    /// them; else the first free row of its window (a load: the last), else a forced row
    /// with the nodes in it evicted. `false`: the budget is spent or the node has no time.
    fn step(&mut self, o: usize, queue: &mut BTreeSet<(usize, usize)>) -> bool {
        let (lo, hi) = self.window(o);
        let top = self.lst[o].min(lo + self.rows.ii - 1);
        let hi = hi.min(top);
        let back = self.read_placed(o);
        if back && self.delayed(o, (lo, hi), queue) {
            return true;
        }
        let free = self.free_row(o, (lo, hi, top), back);
        let t = free.unwrap_or_else(|| self.forced(o, (lo, top)));
        if self.budget == 0 || t > self.lst[o] {
            self.give_up(o, t, queue);
            return false;
        }
        if free.is_some() || self.clear(o, t, queue) {
            self.rows.put(o, t);
            self.evict_late(o, queue);
        } else {
            queue.insert((self.rank[o], o));
        }
        true
    }

    // TRLC-LINKS: REQ-TC-879, REQ-TC-911, REQ-TC-1011
    /// Load `o` with placed readers and no free row in `lo..=hi`: its readers are delayed
    /// and it waits in the queue; `false` when none could be. Under `Params::swing`, an
    /// inverted window (`lo > hi`) or repeatedly evicted load falls through to forced eviction
    /// instead of pumping `est`.
    fn delayed(
        &mut self,
        o: usize,
        (lo, hi): (i32, i32),
        queue: &mut BTreeSet<(usize, usize)>,
    ) -> bool {
        if self.rows.p.swing && (lo > hi || self.evicted[o] >= 2) {
            return false;
        }
        let none = !(lo..=hi).any(|t| self.rows.fits(o, t));
        let moved = none && self.delay_readers(o, queue);
        if moved {
            queue.insert((self.rank[o], o));
        }
        moved
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-879, REQ-TC-912
    /// The first free row of node `o` in `lo..=top`, or (`back`: a load after its readers)
    /// the last in `lo..=hi`. Under `Params::swing`, packable compute ops try partner rows
    /// first so empty compute rows stay open for unpackable ops.
    fn free_row(&self, o: usize, (lo, hi, top): (i32, i32, i32), back: bool) -> Option<i32> {
        if self.rows.p.swing && !back {
            if let Some(t) = swing::wave::partner_fit(&self.rows, o, (lo, hi, top)) {
                return Some(t);
            }
        }
        let fit = |t: &i32| self.rows.fits(o, *t);
        if back {
            (lo..=hi).rev().find(fit)
        } else {
            (lo..=top).find(fit)
        }
    }

    // TRLC-LINKS: REQ-TC-874
    /// The note of a run that stops at node `o` (forced to `t`).
    fn give_up(&mut self, o: usize, t: i32, queue: &BTreeSet<(usize, usize)>) {
        let left: Vec<usize> = queue.iter().map(|x| x.1).collect();
        let kind = &self.rows.cx.g.ops[o].kind;
        let ((lo, hi), budget) = (self.window(o), self.budget);
        self.note = format!(
            "op {o} {kind:?} at {t} (window {lo}..={hi}, budget left {budget}, queued {left:?})"
        );
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-891, REQ-TC-911
    /// The row node `o` is forced into when its window has none free: of the rows from its
    /// earliest start `lo` to `top` (past its window the neighbours whose edges it breaks
    /// are evicted too), the one whose evictions cost least, the earliest on a tie.
    fn forced(&self, o: usize, (lo, top): (i32, i32)) -> i32 {
        (lo..=top.max(lo))
            .min_by_key(|&t| {
                let tie = if self.rows.p.swing {
                    swing::wave::forced_tie(&self.rows, o, t)
                } else {
                    0
                };
                (self.cost(o, t), tie, t)
            })
            .unwrap_or(lo)
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-891
    /// What placing node `o` at `t` costs in evictions: the nodes holding the fields it
    /// needs (a row kept by a hazard rule alone costs as much as a crowded one) and the
    /// placed neighbours whose edges it breaks.
    fn cost(&self, o: usize, t: i32) -> u32 {
        let ws = self.rows.blockers(o, t);
        let rows = match (ws.is_empty(), self.rows.fits(o, t)) {
            (_, true) => 0,
            (true, false) => HAZARD_COST,
            (false, false) => ws.iter().map(|&x| self.evict_cost(x)).sum(),
        };
        let edges: u32 = self
            .broken_at(o, t)
            .iter()
            .map(|&x| self.evict_cost(x))
            .sum();
        rows + edges
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-891
    /// The placed neighbours of node `o` whose edge it would break at `t`.
    pub(super) fn broken_at(&self, o: usize, t: i32) -> Vec<usize> {
        let (tt, ii) = (&self.rows.t, self.rows.ii);
        let at = |x: usize| if x == o { Some(t) } else { tt[x] };
        let broken = |e: &Edge| match (at(e.from), at(e.to)) {
            (Some(a), Some(b)) => b + (e.dist as i32) * ii < a + e.lat,
            _ => false,
        };
        let near = self.ins[o]
            .iter()
            .chain(&self.outs[o])
            .map(|&e| self.edges[e]);
        near.filter(broken)
            .map(|e| if e.from == o { e.to } else { e.from })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-875, REQ-TC-891, REQ-TC-911
    /// The cost of evicting node `x`: more the more often it was evicted (so the same
    /// nodes are not taken out again and again) and when its own window is one row; the
    /// anchored guard's block is never evicted.
    pub(super) fn evict_cost(&self, x: usize) -> u32 {
        if self.anchor.is_some() && self.rows.cx.unit(x) == Unit::Call {
            return GUARD_COST;
        }
        let (lo, hi) = self.window(x);
        let narrow = if hi - lo < 2 { NARROW_COST } else { 0 };
        let packed = if self.rows.p.swing {
            swing::wave::packed_penalty(&self.rows, x)
        } else {
            0
        };
        1 + REVISIT_COST * self.evicted[x] + narrow + packed
    }

    // TRLC-LINKS: REQ-TC-911
    /// Upper bound for delaying placed reader `u` under `Params::swing`: stays within `lst[u]`
    /// and every placed producer's `reach_edges` ceiling (`t[p] - lat`) to prevent pumping loops.
    pub(super) fn delay_cap(&self, u: usize) -> i32 {
        if !self.rows.p.swing {
            return self.lst[u];
        }
        let t = &self.rows.t;
        self.outs[u]
            .iter()
            .map(|&e| self.edges[e])
            .filter(|e| e.dist == 0 && e.lat < 0)
            .filter_map(|e| Some(t[e.to]? - e.lat))
            .fold(self.lst[u], i32::min)
    }

    // TRLC-LINKS: REQ-TC-879
    /// Whether node `o` is a load with a placed reader (it then goes as late as it may).
    pub(super) fn read_placed(&self, o: usize) -> bool {
        let r = &self.rows;
        let placed = |u: &(usize, usize)| r.t[r.node_of(u.0).0].is_some();
        r.is_load(o) && r.cx.g.uses[r.cx.g.ops[o].dsts[0]].iter().any(placed)
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-879, REQ-TC-911, REQ-TC-1011
    /// Load `o` has no bus slot before its readers: the placed ones are taken out and
    /// start one instruction later (the load follows them in the queue); `false`: none
    /// could. Under `Params::swing`, refuses to pump a reader's `est` into a 1-row corner near
    /// `cap` or after repeated evictions, avoiding unrecoverable `window X..=X` livelocks.
    pub(super) fn delay_readers(&mut self, o: usize, queue: &mut BTreeSet<(usize, usize)>) -> bool {
        let g = &self.rows.cx.g;
        let readers: Vec<usize> = g.uses[g.ops[o].dsts[0]]
            .iter()
            .map(|u| self.rows.node_of(u.0).0)
            .collect();
        let mut any = false;
        for u in readers {
            let cap = self.delay_cap(u);
            let ok = |&t: &i32| {
                if self.rows.p.swing {
                    t + 2 < cap && self.evicted[u] < 4
                } else {
                    t < cap
                }
            };
            if let Some(t) = self.rows.t[u].filter(ok) {
                self.rows.take(u);
                self.est[u] = self.est[u].max(t + 1);
                queue.insert((self.rank[u], u));
                any = true;
            }
        }
        any
    }

    // TRLC-LINKS: REQ-TC-879
    /// Move the nodes that only end waits (stores) as early as their operands and the
    /// table allow, earliest first.
    pub fn hoist(&mut self) {
        let n = self.rows.cx.g.ops.len();
        let ends = |o: &usize| {
            self.rows.is_node(*o) && self.rows.cx.unit(*o) == Unit::Mem && !self.rows.is_load(*o)
        };
        let mut order: Vec<usize> = (0..n).filter(ends).collect();
        order.sort_by_key(|&o| (self.rows.t[o], o));
        for o in order {
            let Some(old) = self.rows.t[o] else {
                continue;
            };
            let lo = self.window(o).0;
            self.rows.move_first(o, lo..old);
        }
    }

    // TRLC-LINKS: REQ-TC-874
    /// Whether every edge between placed nodes holds.
    pub(super) fn edges_hold(&self) -> bool {
        let (t, ii) = (&self.rows.t, self.rows.ii);
        self.edges.iter().all(|e| match (t[e.from], t[e.to]) {
            (Some(a), Some(b)) => b + (e.dist as i32) * ii >= a + e.lat,
            _ => true,
        })
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-875, REQ-TC-891
    /// Evict the nodes in the rows node `o` needs at `t`, then (a hazard rule) those beside
    /// them, until it fits; `false` when it still does not or the anchored guard's block is
    /// in the way (the node then tries again).
    pub(super) fn clear(&mut self, o: usize, t: i32, queue: &mut BTreeSet<(usize, usize)>) -> bool {
        let lead = self.rows.lead(o);
        let near = [
            self.rows.blockers(o, t),
            self.rows.owners(t - lead - 2, t + 2),
        ];
        for x in near.into_iter().flatten() {
            if self.rows.fits(o, t) {
                return true;
            }
            if self.evict_cost(x) >= GUARD_COST && self.rows.cx.unit(o) != Unit::Call {
                return false;
            }
            self.evict(x, queue);
        }
        self.rows.fits(o, t)
    }

    // TRLC-LINKS: REQ-TC-874, REQ-TC-891
    /// Take node `x` out and queue it again.
    pub(super) fn evict(&mut self, x: usize, queue: &mut BTreeSet<(usize, usize)>) {
        if self.rows.t[x].is_none() {
            return;
        }
        self.rows.take(x);
        self.evicted[x] += 1;
        queue.insert((self.rank[x], x));
    }

    // TRLC-LINKS: REQ-TC-874
    /// Evict the placed neighbours of node `o` whose edge its new time breaks.
    pub(super) fn evict_late(&mut self, o: usize, queue: &mut BTreeSet<(usize, usize)>) {
        let ii = self.rows.ii;
        let t = &self.rows.t;
        let broken = |e: &Edge| match (t[e.from], t[e.to]) {
            (Some(a), Some(b)) => b + (e.dist as i32) * ii < a + e.lat,
            _ => false,
        };
        let near = self.ins[o]
            .iter()
            .chain(&self.outs[o])
            .map(|&e| self.edges[e]);
        let out: Vec<usize> = near
            .filter(broken)
            .map(|e| if e.from == o { e.to } else { e.from })
            .collect();
        for x in out {
            let fixed = self.anchor.is_some() && self.rows.cx.unit(x) == Unit::Call;
            if self.rows.t[x].is_some() && !fixed {
                self.evict(x, queue);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-879
    /// Move producers as late as their readers and the table allow, latest first: a node
    /// whose results wait for readers and that ends no more waits than it starts.
    pub fn sink(&mut self) {
        let n = self.rows.cx.g.ops.len();
        let mut order: Vec<usize> = (0..n)
            .filter(|&o| self.rows.is_node(o) && self.rows.cx.unit(o) != Unit::Call)
            .collect();
        order.sort_by_key(|&o| (std::cmp::Reverse(self.rows.t[o]), o));
        for o in order {
            let Some(old) = self.rows.t[o].filter(|_| self.sinks(o)) else {
                continue;
            };
            let hi = self.window(o).1;
            self.rows.move_first(o, (old + 1..=hi).rev());
        }
    }

    // TRLC-LINKS: REQ-TC-879
    /// Whether moving node `o` later shortens more waits (its results with readers) than it
    /// lengthens (computed operands it reads last).
    pub(super) fn sinks(&self, o: usize) -> bool {
        let g = &self.rows.cx.g;
        let t = &self.rows.t;
        let opens = g.ops[o]
            .dsts
            .iter()
            .filter(|&&v| !g.uses[v].is_empty())
            .count();
        let last = |v: usize| g.uses[v].iter().all(|u| t[u.0] <= t[o]);
        let computed = |v: usize| g.prod[v].is_some_and(|p| !self.rows.is_load(p));
        let closes = g.ops[o]
            .srcs
            .iter()
            .filter(|&&v| computed(v) && last(v))
            .count();
        opens > 0 && closes <= opens
    }

    // TRLC-LINKS: REQ-TC-879, REQ-TC-912
    /// The load instructions: each load node serves its value's reads; where a read is
    /// further than the gap after the one before and a bus slot is free between them (the
    /// latest one), a second load serves it and the reads after it. Under `Params::swing`,
    /// refreshes deterministic balanced MF orientation hints for `crate::color`.
    pub fn split_loads(&mut self) {
        let n = self.rows.cx.g.ops.len();
        let loads: Vec<usize> = (0..n).filter(|&l| self.rows.is_load(l)).collect();
        for l in loads {
            self.split_load(l);
        }
        if self.rows.p.swing {
            swing::orient::refresh_hints(self);
            let _ = swing::orient::refine_hints_sat(self);
        }
    }

    // TRLC-LINKS: REQ-TC-879
    /// The load instructions of load node `l` (see [`Ims::split_loads`]).
    fn split_load(&mut self, l: usize) {
        let Some(t) = self.rows.t[l] else {
            return;
        };
        let bus = self.rows.bus_at(l, t).unwrap_or(Bus::Dm);
        let mut cur = LoadAt {
            op: l,
            t,
            bus,
            uses: Vec::new(),
        };
        for (rt, u, pos) in self.reads_of(l) {
            if let Some(at) = self.split_at(&cur, rt) {
                self.next_load(&mut cur, at);
            }
            cur.uses.push((u, pos));
        }
        if !cur.uses.is_empty() {
            self.loads.push(cur);
        }
    }

    // TRLC-LINKS: REQ-TC-879
    /// A further load of `cur`'s op at `t` on `bus` serves the next reads; `cur` is done.
    fn next_load(&mut self, cur: &mut LoadAt, (t, bus): (i32, Bus)) {
        let next = LoadAt {
            op: cur.op,
            t,
            bus,
            uses: Vec::new(),
        };
        let done = std::mem::replace(cur, next);
        if !done.uses.is_empty() {
            self.loads.push(done);
        }
    }

    // TRLC-LINKS: REQ-TC-879
    /// The reads of load `l`'s value in time order: time, op, operand position.
    fn reads_of(&self, l: usize) -> Vec<(i32, usize, usize)> {
        let g = &self.rows.cx.g;
        let mut reads: Vec<(i32, usize, usize)> = g.uses[g.ops[l].dsts[0]]
            .iter()
            .map(|&(u, pos)| (self.read_time((u, pos)), u, pos))
            .collect();
        reads.sort_unstable();
        reads
    }

    // TRLC-LINKS: REQ-TC-879
    /// A further load for the read at `rt` after the load `cur`, where the read is further
    /// than the gap after the one before; `None`: the read stays with `cur`.
    fn split_at(&mut self, cur: &LoadAt, rt: i32) -> Option<(i32, Bus)> {
        if self.laid_load(cur.op) {
            return None;
        }
        let end = cur.uses.last().map_or(cur.t, |&x| self.read_time(x));
        let far = rt - end > self.rows.p.gap;
        far.then(|| self.again(cur.op, (end, rt), cur.uses.is_empty()))
            .flatten()
    }

    // TRLC-LINKS: REQ-TC-879, REQ-TC-914
    /// Another load of op `l` for a read at `rt`, after the read at `end`: the latest free
    /// bus slot between them that the load's order edges allow; taken. Under `Params::swing`,
    /// keeps `TAB` loads on PM off `REC` rows (and avoids replacing a clean first load when
    /// `keep_clean` is set).
    fn again(&mut self, l: usize, (end, rt): (i32, i32), keep_clean: bool) -> Option<(i32, Bus)> {
        let r = &self.rows;
        let (g, ii) = (&r.cx.g, r.ii);
        let at = |o: usize| r.t[r.node_of(o).0].map(|t| t + r.node_of(o).1);
        let hi = r.cx.outs[l]
            .iter()
            .map(|&e| g.edges[e])
            .filter(|e| !e.data)
            .filter_map(|e| Some(at(e.to)? + e.dist as i32 * ii - e.lat))
            .fold(rt - r.cx.m.load_lat(), i32::min);
        let (t, bus) = if r.p.swing {
            swing::wave::again_slot(r, (l, keep_clean), (end + 1, hi))?
        } else {
            (end + 1..=hi).rev().find_map(|t| {
                let free = |b: &Bus| r.access(l, t, *b).iter().all(|&x| r.free(l, x));
                Some((t, r.buses(l).into_iter().find(free)?))
            })?
        };
        let claims = self.rows.access(l, t, bus);
        self.rows.hold(l, claims);
        Some((t, bus))
    }

    // TRLC-LINKS: REQ-TC-908
    /// Whether load `l` is of a place the engine lays out under chain-step counting, whose
    /// count has one access per load statement (no further load instructions).
    fn laid_load(&self, l: usize) -> bool {
        let r = &self.rows;
        r.p.chains && crate::rows::region_of(r.cx, l).is_some_and(|g| crate::laid::laid(r.cx, g))
    }

    // TRLC-LINKS: REQ-TC-879
    /// The time operand `(u, pos)` is read.
    pub(crate) fn read_time(&self, (u, pos): (usize, usize)) -> i32 {
        let (node, off) = self.rows.node_of(u);
        self.rows.t[node].unwrap_or(0) + off - early(&self.rows, u, pos)
    }
}
