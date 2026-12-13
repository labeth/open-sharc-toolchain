// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! A register-pressure-aware order of a SIMD region's instructions (research
//! asm-ref/trk/GAP2.md row A2, run 9: trk's two fused band pairs are two serial chains whose
//! multiplications can pair with each other's additions, but the region has only 16 data
//! registers and no spills, so the chains may interleave only as far as the registers allow).
//!
//! A list schedule over the region's dependences and flag windows ([`super::order`]). A load
//! goes right before the first instruction that needs it (it starts a value's life). Of the
//! instructions that can go next, the schedule takes, in this order of preference: one whose
//! values fit in [`budget`] registers (or one that frees more than it takes when none does),
//! a store, a multifunction partner of the previous computation ([`crate::bundle::comps_pair`]),
//! the one that adds the fewest live values, the one with the longest path to the region's
//! end, the first in program order. The values counted are the region's: its pair inputs from
//! the start (an immediate only from its first reader, where the region broadcasts it,
//! [`super::bdcst`]), each lane 0 definition up to its last reader, or to the end when it is
//! read after the region.
//!
//! The order only changes which of the dependence-respecting orders [`super::order`] emits;
//! every instruction reads the same values, words and flags, so the region computes the same.

use super::order::Sched;
use super::{first_def, is_rv, lane0_ops, used_outside, Pairing, Run};
use crate::mir::{Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// Data registers the region's values may use before the order stops interleaving: 16, less
/// headroom for the allocator (entry copies, a value read in two operand groups).
const BUDGET: usize = 13;

// TRLC-LINKS: REQ-TC-175, REQ-TC-341
/// The pressure budget ([`BUDGET`], `SHARC_CC_SLP_BUDGET` for experiments).
fn budget() -> usize {
    std::env::var("SHARC_CC_SLP_BUDGET")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(BUDGET)
}

/// The values of a region's instructions (lane 0 registers).
struct Values {
    defs: Vec<Option<Reg>>,
    uses: Vec<BTreeSet<Reg>>,
    /// Inputs live from the region's start (not broadcast immediates).
    entry: BTreeSet<Reg>,
    /// Immediates broadcast in the region: live from their first reader.
    deferred: BTreeSet<Reg>,
    /// Definitions read after the region.
    live_end: BTreeSet<Reg>,
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-598
/// The values of region `p`'s instructions `ops`.
fn values(run: &Run, p: &Pairing, ops: &[(usize, usize)]) -> Values {
    let mf = run.mf;
    let defs: Vec<Option<Reg>> = ops
        .iter()
        .map(|(x, _)| first_def(&run.ops[*x]).filter(|r| is_rv(mf, *r)))
        .collect();
    let uses: Vec<BTreeSet<Reg>> = ops
        .iter()
        .map(|(x, _)| {
            let u = run.ops[*x].defs_uses().1;
            u.into_iter().filter(|r| is_rv(mf, *r)).collect()
        })
        .collect();
    let defined: BTreeSet<Reg> = defs.iter().flatten().copied().collect();
    let inputs: BTreeSet<Reg> = uses
        .iter()
        .flatten()
        .copied()
        .filter(|r| !defined.contains(r))
        .collect();
    // Only a shared input (the same register in both lanes) is broadcast; another pair is
    // copied into PEy at the region's start.
    let shared = |r: &Reg| p.inputs.iter().all(|(a, b)| a != r || b == r);
    let imms: BTreeSet<Reg> = immediates(run, &inputs)
        .into_iter()
        .filter(shared)
        .collect();
    let live_end = used_outside(run, p, run.at)
        .into_iter()
        .filter(|r| defined.contains(r))
        .collect();
    Values {
        defs,
        uses,
        entry: inputs.difference(&imms).copied().collect(),
        deferred: imms,
        live_end,
    }
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-598
/// The registers of `inputs` defined once in the function, by an immediate load (the region
/// broadcasts them where they are first read).
fn immediates(run: &Run, inputs: &BTreeSet<Reg>) -> BTreeSet<Reg> {
    let mut count: BTreeMap<Reg, (usize, bool)> = BTreeMap::new();
    for mi in &run.mf.insts {
        for d in mi.defs_uses().0.into_iter().filter(|r| inputs.contains(r)) {
            let e = count.entry(d).or_insert((0, true));
            e.0 += 1;
            e.1 &= matches!(mi, MI::Li(..));
        }
    }
    count
        .into_iter()
        .filter(|(_, (n, li))| *n == 1 && *li)
        .map(|(r, _)| r)
        .collect()
}

/// The live values while the order is built.
struct Live {
    v: Values,
    live: BTreeSet<Reg>,
    /// Readers not yet placed, per register.
    left: BTreeMap<Reg, usize>,
}

impl Live {
    // TRLC-LINKS: REQ-TC-175, REQ-TC-598
    fn new(v: Values) -> Live {
        let mut left = BTreeMap::new();
        for r in v.uses.iter().flatten() {
            *left.entry(*r).or_insert(0) += 1;
        }
        Live {
            live: v.entry.clone(),
            left,
            v,
        }
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-598
    /// The values instruction `i` starts (its definition, a broadcast immediate it reads first).
    fn starts(&self, i: usize) -> usize {
        let d = self.v.defs[i].filter(|r| !self.live.contains(r));
        let imm = self.v.uses[i]
            .iter()
            .filter(|r| self.v.deferred.contains(r) && !self.live.contains(r));
        usize::from(d.is_some()) + imm.count()
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-598
    /// The values whose last reader is instruction `i`.
    fn ends(&self, i: usize) -> usize {
        let last = |r: &&Reg| self.left.get(*r) == Some(&1) && !self.v.live_end.contains(*r);
        self.v.uses[i].iter().filter(last).count()
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-598
    /// Instruction `i` placed.
    fn place(&mut self, i: usize) {
        let started: Vec<Reg> = self.v.uses[i]
            .iter()
            .copied()
            .filter(|r| self.v.deferred.contains(r))
            .chain(self.v.defs[i])
            .collect();
        self.live.extend(started);
        for r in self.v.uses[i].clone() {
            if let Some(n) = self.left.get_mut(&r) {
                *n = n.saturating_sub(1);
            }
            self.retire(r);
        }
        if let Some(d) = self.v.defs[i] {
            self.retire(d);
        }
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-598
    /// Register `r` leaves the live values when no reader is left and it is not read after the
    /// region.
    fn retire(&mut self, r: Reg) {
        let dead = self.left.get(&r).is_none_or(|n| *n == 0);
        if dead && !self.v.live_end.contains(&r) {
            self.live.remove(&r);
        }
    }
}

/// A candidate: the instruction and the loads that go right before it.
type Cand = (usize, Vec<usize>);

/// The sort key of a candidate ([`State::score`]): pass, over budget and growing, the excess,
/// not a store, not a partner, net change, inverted height, program position.
type Key = (usize, bool, i64, bool, bool, i64, usize, usize);

/// The list-scheduling state of [`order`].
struct State<'s> {
    s: Sched,
    l: Live,
    ops: &'s [(usize, usize)],
    run: &'s Run<'s>,
    load: Vec<bool>,
    height: Vec<usize>,
    /// The pass of each instruction ([`passes`]).
    pass: Vec<usize>,
    last: Option<usize>,
    out: Vec<(usize, usize)>,
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-341, REQ-TC-356
/// The pass of each of region `p`'s instructions `ops`: the independent parts of the region
/// (its band pairs, [`super::linked`]) numbered in the program order of their first
/// instructions. The passes run one after another, as the hand-written kernels run theirs:
/// only one pass's values are live at a time, and the multifunction partners come from
/// inside each pass. All 0 with `SHARC_CC_SLP_SERIAL=0`.
fn passes(run: &Run, p: &Pairing, ops: &[(usize, usize)]) -> Vec<usize> {
    if std::env::var("SHARC_CC_SLP_SERIAL").is_ok_and(|v| v == "0") {
        return vec![0; ops.len()];
    }
    let mut sets = super::linked(run, p);
    let root: Vec<usize> = ops.iter().map(|(x, _)| sets.find(*x)).collect();
    let mut first: BTreeMap<usize, usize> = BTreeMap::new();
    for (r, (x, _)) in root.iter().zip(ops) {
        let f = first.entry(*r).or_insert(*x);
        *f = (*f).min(*x);
    }
    let mut by_first: Vec<(usize, usize)> = first.iter().map(|(r, f)| (*f, *r)).collect();
    by_first.sort_unstable();
    let rank: BTreeMap<usize, usize> = by_first
        .iter()
        .enumerate()
        .map(|(k, (_, r))| (*r, k))
        .collect();
    root.iter().map(|r| rank[r]).collect()
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-341
/// Region `p`'s instructions `ops` in the pressure-aware order; `None` if the flag windows
/// leave nothing ready.
pub(super) fn order(run: &Run, p: &Pairing) -> Option<Vec<(usize, usize)>> {
    let ops: Vec<(usize, usize)> = lane0_ops(p).collect();
    let s = Sched::new(run, &ops);
    let height = heights(&s.succ);
    let mut st = State {
        l: Live::new(values(run, p, &ops)),
        load: ops
            .iter()
            .map(|(x, _)| matches!(run.ops[*x], MI::Ld(..)))
            .collect(),
        pass: passes(run, p, &ops),
        ops: &ops,
        run,
        height,
        last: None,
        out: Vec::with_capacity(ops.len()),
        s,
    };
    let b = budget();
    while st.out.len() < ops.len() {
        let (i, loads) = st.pick(b)?;
        for k in loads {
            st.place(k);
        }
        st.place(i);
    }
    Some(st.out)
}

impl State<'_> {
    // TRLC-LINKS: REQ-TC-175, REQ-TC-341
    /// The next instruction (with its loads) by the preferences of the module comment.
    fn pick(&self, b: usize) -> Option<Cand> {
        let cands = self.candidates();
        cands.into_iter().min_by_key(|c| self.score(c, b))
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-341
    /// The instructions other than loads that can go now, after their unplaced loads; every
    /// ready instruction when there is none.
    fn candidates(&self) -> Vec<Cand> {
        let n = self.ops.len();
        let lazy: Vec<Cand> = (0..n)
            .filter(|i| !self.load[*i] && !self.s.done[*i])
            .filter_map(|i| self.with_loads(i).map(|ls| (i, ls)))
            .collect();
        if !lazy.is_empty() {
            return lazy;
        }
        (0..n)
            .filter(|i| self.s.ready(*i))
            .map(|i| (i, Vec::new()))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-175
    /// The unplaced predecessors of `i` if all are ready loads and `i`'s flags let it go.
    fn with_loads(&self, i: usize) -> Option<Vec<usize>> {
        let need: Vec<usize> = self.s.pred[i]
            .iter()
            .copied()
            .filter(|k| !self.s.done[*k])
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let ok = need
            .iter()
            .all(|k| self.load[*k] && self.s.ready(*k) && self.feeds(*k, i));
        (ok && self.s.flags_free(i)).then_some(need)
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-341
    /// Load `k` defines a value `i` reads, or `i` is not a store: a store waits for the
    /// loads of the old words it overwrites to go before their own readers, rather than
    /// taking them along (their values would live from there to those readers).
    fn feeds(&self, k: usize, i: usize) -> bool {
        let store = matches!(self.run.ops[self.ops[i].0], MI::St(..));
        !store || self.l.v.defs[k].is_some_and(|r| self.l.v.uses[i].contains(&r))
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-341
    /// The sort key of candidate `c` (smallest first) under budget `b`.
    fn score(&self, (i, loads): &Cand, b: usize) -> Key {
        let i = *i;
        let starts = self.l.starts(i) + loads.len();
        let net = starts as i64 - self.l.ends(i) as i64;
        let over = self.l.live.len() + starts > b;
        let store = matches!(self.run.ops[self.ops[i].0], MI::St(..));
        let partner = self.last.is_some_and(|l| self.partners(l, i));
        let excess = if over { net } else { 0 };
        let height = usize::MAX - self.height[i];
        let pass = self.pass[i];
        (
            pass,
            over && net > 0,
            excess,
            !store,
            !partner,
            net,
            height,
            i,
        )
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-341
    /// `j` can share a multifunction instruction with `i` and does not depend on it.
    fn partners(&self, i: usize, j: usize) -> bool {
        let (a, b) = (&self.run.ops[self.ops[i].0], &self.run.ops[self.ops[j].0]);
        !self.s.pred[j].contains(&i) && crate::bundle::comps_pair(a, b)
    }

    // TRLC-LINKS: REQ-TC-175
    /// Instruction `i` placed.
    fn place(&mut self, i: usize) {
        self.s.place(i);
        self.l.place(i);
        if super::order::unit_of(&self.run.ops[self.ops[i].0]).is_some() {
            self.last = Some(i);
        }
        self.out.push(self.ops[i]);
    }
}

// TRLC-LINKS: REQ-TC-175
/// The longest path from each instruction to the region's end, in instructions.
fn heights(succ: &[Vec<usize>]) -> Vec<usize> {
    let mut h = vec![0; succ.len()];
    // Successors come later in program order, so one backward pass suffices.
    for i in (0..succ.len()).rev() {
        h[i] = succ[i].iter().map(|s| h[*s] + 1).max().unwrap_or(0);
    }
    h
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `a = x * k` (k an immediate), `b = a + x`, `DM = b`: `x` lives from the start, `k` from
    /// its first reader, `a` to `b`, and `b`, read after the region, to the end.
    fn chain() -> Values {
        let (x, k, a, b) = (Reg::V(1), Reg::V(2), Reg::V(3), Reg::V(4));
        Values {
            defs: vec![Some(a), Some(b), None],
            uses: vec![[x, k].into(), [a, x].into(), [b].into()],
            entry: [x].into(),
            deferred: [k].into(),
            live_end: [b].into(),
        }
    }

    // TRLC-LINKS: REQ-TC-175, REQ-TC-341
    #[test]
    fn values_start_at_their_first_reader_and_end_at_their_last() {
        let mut l = Live::new(chain());
        // The first instruction starts a and k; k has no other reader.
        assert_eq!((l.starts(0), l.ends(0)), (2, 1));
        l.place(0);
        assert_eq!(l.live, [Reg::V(1), Reg::V(3)].into());
        // The second starts b and is the last reader of x and a.
        assert_eq!((l.starts(1), l.ends(1)), (1, 2));
        l.place(1);
        l.place(2);
        // b is read after the region.
        assert_eq!(l.live, [Reg::V(4)].into());
    }

    // TRLC-LINKS: REQ-TC-175
    #[test]
    fn heights_count_the_longest_path_to_the_end() {
        let succ = vec![vec![1, 2], vec![3], vec![], vec![]];
        assert_eq!(heights(&succ), vec![2, 1, 0, 0]);
    }
}
