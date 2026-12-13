// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Register pressure in an attempt's placement (docs/design/ksyn.md section 5.3): computes
//! that only open registers wait until their consumers are near, ops that end a value's life
//! come first, and an op that opens values leaves room for operand loads.

use crate::ir::Unit;
use crate::sched::Attempt;

/// Registers kept free for operand loads by default and by the exit-guard spill round
/// (REQ-TC-845; attempts draw [`crate::sched::Knobs::reserve`]).
pub const RESERVE: i32 = 3;

impl Attempt<'_, '_> {
    // TRLC-LINKS: REQ-TC-844
    /// With [`Knobs::late`], the open ops that wait at `cyc`: computes that open more
    /// computed values than they close and whose results would be held longer than the
    /// knob before their last consumer of the same iteration (through chains, see
    /// [`Attempt::ends`]), unless their deadline is near; when no other op is ready, those
    /// with the least wait go.
    pub(crate) fn waiting(&self, open: &[usize], cyc: i32, dl: &[i32]) -> Vec<usize> {
        if self.k.late < 0 {
            return Vec::new();
        }
        let asap = self.asap(cyc);
        let end = self.ends(&asap);
        let ready = |o: usize| self.earliest(o, true).is_some_and(|t| t <= cyc);
        let mut waits: Vec<(usize, i32)> = open
            .iter()
            .filter(|&&o| dl[o] - cyc > self.k.reach && ready(o))
            .filter(|&&o| self.is_compute(o) && self.net(o) > 0)
            .map(|&o| (o, end[o] - cyc - self.lat(o)))
            .filter(|x| x.1 > self.k.late)
            .collect();
        let other = open
            .iter()
            .any(|&o| ready(o) && waits.iter().all(|x| x.0 != o));
        if !other {
            let least = waits.iter().map(|x| x.1).min().unwrap_or(0);
            waits.retain(|x| x.1 > least);
        }
        waits.into_iter().map(|x| x.0).collect()
    }

    // TRLC-LINKS: REQ-TC-845
    /// With [`Knobs::late`], whether op `o` leaves room in the register file: the computed
    /// values it opens beyond those it closes still leave [`crate::sched::Knobs::reserve`] registers free for
    /// the operand loads of the ops that close the values already held.
    pub(crate) fn room(&self, o: usize) -> bool {
        let g = self.net(o);
        self.k.late < 0 || g <= 0 || self.free_regs() as i32 >= g + self.k.reserve
    }

    // TRLC-LINKS: REQ-TC-844
    /// Computed values `o` opens (results with uses) less those it closes (held values
    /// whose other uses are all placed).
    fn net(&self, o: usize) -> i32 {
        let op = &self.cx.g.ops[o];
        let opens = op.dsts.iter().filter(|&&v| self.left[v] > 0).count() as i32;
        let mut srcs = op.srcs.clone();
        srcs.dedup();
        let closes = srcs.iter().filter(|&&v| self.last_use(v, o)).count() as i32;
        opens - closes
    }

    // TRLC-LINKS: REQ-TC-844
    /// Whether `o` is the last unplaced use of computed value `v` held in a register.
    fn last_use(&self, v: usize, o: usize) -> bool {
        self.live[v].is_some_and(|vi| self.vis[vi].computed)
            && self.cx.g.uses[v]
                .iter()
                .all(|&(u, _)| u == o || !self.time[u].is_empty())
    }

    // TRLC-LINKS: REQ-TC-844
    fn is_compute(&self, o: usize) -> bool {
        matches!(self.cx.unit(o), Unit::Mul | Unit::Alu | Unit::Move)
    }

    // TRLC-LINKS: REQ-TC-844
    /// The result latency of `o` (its least outgoing data edge latency).
    fn lat(&self, o: usize) -> i32 {
        self.cx.outs[o]
            .iter()
            .map(|&e| self.cx.g.edges[e])
            .filter(|e| e.data)
            .map(|e| e.lat)
            .min()
            .unwrap_or(1)
    }

    // TRLC-LINKS: REQ-TC-844
    /// An early start of every op at `cyc`: placed ops at their time, unplaced ones no
    /// earlier than `cyc`, after their same-iteration predecessors (operand loads aside:
    /// they go with their use), and after the unplaced computes they depend on at two a
    /// cycle (the multiplier and the ALU).
    fn asap(&self, cyc: i32) -> Vec<i32> {
        let open = self.open_computes();
        let mut t = vec![cyc; self.cx.g.ops.len()];
        for o in 0..t.len() {
            t[o] = match self.time[o].first() {
                Some(&p) => p,
                None if self.is_load(o) => cyc,
                None => self.start_after(o, cyc + self.work(o, &open) / 2, &t),
            };
        }
        t
    }

    // TRLC-LINKS: REQ-TC-844
    /// Bit set of the unplaced computes.
    fn open_computes(&self) -> Vec<u64> {
        let n = self.cx.g.ops.len();
        let mut open = vec![0u64; n.div_ceil(64)];
        for o in (0..n).filter(|&o| self.time[o].is_empty() && self.is_compute(o)) {
            open[o / 64] |= 1 << (o % 64);
        }
        open
    }

    // TRLC-LINKS: REQ-TC-844
    /// How many of the computes in `open` op `o` depends on (same iteration).
    fn work(&self, o: usize, open: &[u64]) -> i32 {
        let anc = self.cx.anc[o].iter().zip(open);
        anc.map(|(a, b)| (a & b).count_ones() as i32).sum()
    }

    // TRLC-LINKS: REQ-TC-844
    /// The start of `o` no earlier than `t0` after its same-iteration predecessors at the
    /// times `t` (operand loads aside: they go with their use).
    fn start_after(&self, o: usize, t0: i32, t: &[i32]) -> i32 {
        let ins = self.cx.ins[o].iter().map(|&e| self.cx.g.edges[e]);
        let operand_load = |e: &crate::ir::Edge| e.data && self.is_load(e.from);
        ins.filter(|e| e.dist == 0 && e.from < o)
            .filter(|e| !operand_load(e))
            .fold(t0, |x, e| x.max(t[e.from] + e.lat))
    }

    // TRLC-LINKS: REQ-TC-844
    /// For each unplaced op, the earliest time (by `asap`) its result is last read in the
    /// same iteration, following chains: when its last unplaced use `v` combines it with
    /// loaded operands only into one new value, that value's end (the register passes on).
    fn ends(&self, asap: &[i32]) -> Vec<i32> {
        let n = self.cx.g.ops.len();
        let mut end = asap.to_vec();
        for u in (0..n).rev() {
            if !self.time[u].is_empty() || self.is_load(u) {
                continue;
            }
            let outs = self.cx.outs[u].iter().map(|&e| self.cx.g.edges[e]);
            let reads = outs.filter(|e| e.data && e.dist == 0 && self.time[e.to].is_empty());
            end[u] = reads
                .filter(|e| e.to > u)
                .map(|e| {
                    if self.chains(u, e.to) {
                        end[e.to]
                    } else {
                        asap[e.to]
                    }
                })
                .max()
                .unwrap_or(asap[u]);
        }
        end
    }

    // TRLC-LINKS: REQ-TC-844
    /// Whether unplaced compute `v` is the last use of `u`'s results and otherwise reads
    /// only loaded or pinned values, opening one value with uses (so `u`'s register is in
    /// effect held until `v`'s result is read).
    fn chains(&self, u: usize, v: usize) -> bool {
        let g = &self.cx.g;
        if !self.is_compute(v) || !self.last_reader(u, v) {
            return false;
        }
        let opens = g.ops[v].dsts.iter().filter(|&&x| self.left[x] > 0).count();
        let mine = |x: &usize| g.ops[u].dsts.contains(x);
        opens == 1 && g.ops[v].srcs.iter().all(|x| mine(x) || self.loaded(*x))
    }

    // TRLC-LINKS: REQ-TC-844
    /// Whether `v` is the only unplaced reader of `u`'s results.
    fn last_reader(&self, u: usize, v: usize) -> bool {
        let g = &self.cx.g;
        let placed_or_v = |&(w, _): &(usize, usize)| w == v || !self.time[w].is_empty();
        g.ops[u]
            .dsts
            .iter()
            .all(|&x| g.uses[x].iter().all(placed_or_v))
    }

    // TRLC-LINKS: REQ-TC-844
    /// Whether value `x` is loaded or pinned (not computed).
    fn loaded(&self, x: usize) -> bool {
        let held_computed = self.live[x].is_some_and(|vi| self.vis[vi].computed);
        !held_computed && self.cx.g.prod[x].is_none_or(|l| self.is_load(l))
    }

    // TRLC-LINKS: REQ-TC-844
    /// With [`Knobs::late`], whether ready op `o` is the last use of a computed value held
    /// in a register (it joins the candidates outside the program-order window).
    pub(crate) fn frees(&self, o: usize, cyc: i32) -> bool {
        self.k.late >= 0
            && self.cx.g.ops[o].srcs.iter().any(|&v| self.last_use(v, o))
            && self.earliest(o, true).is_some_and(|t| t <= cyc)
    }
}
