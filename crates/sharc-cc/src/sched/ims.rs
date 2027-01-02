// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Iterative modulo scheduling (Rau 1994) and greedy packing bounds for hardware loop
//! bodies (docs/architecture.md, docs/sharc-plus.md, PGR 3-34).

use super::deps::{Edge, Key, Op, Res};
use super::flags::FlagRes;
use super::graph::{remembered, Found, Graph, TRIED};
use super::STRICT_GROUPS;
use crate::bundle;
use crate::mir::{Comp, MFunc, Op2, MI};
use std::collections::BTreeSet;

/// Context for modulo scheduling one loop body at initiation interval `ii`.
struct SchedCtx<'a> {
    g: &'a Graph,
    ii: i32,
    /// Keep the operand groups ([`STRICT_GROUPS`]).
    strict: bool,
    /// Prefer slots without a float-multiply-to-fixed stall ([`SchedCtx::fmul_fixed_hazard`]).
    calm: bool,
}

/// The times of a partial schedule, and the operations in each instruction of the kernel (in
/// code order).
struct Times {
    t: Vec<Option<i32>>,
    slots: Vec<Vec<usize>>,
}

impl Times {
    // TRLC-LINKS: REQ-TC-053
    /// `n` operations, none placed, in a kernel of `ii` instructions.
    fn new(n: usize, ii: i32) -> Times {
        Times {
            t: vec![None; n],
            slots: vec![Vec::new(); ii as usize],
        }
    }

    // TRLC-LINKS: REQ-TC-053
    fn slot(&self, c: i32) -> usize {
        c.rem_euclid(self.slots.len() as i32) as usize
    }

    // TRLC-LINKS: REQ-TC-053
    /// The operations in the kernel instruction of cycle `c`.
    fn members(&self, c: i32) -> &[usize] {
        &self.slots[self.slot(c)]
    }

    // TRLC-LINKS: REQ-TC-053
    /// Places `o` at `c`, or takes it out.
    fn put(&mut self, o: usize, c: Option<i32>) {
        if let Some(old) = self.t[o] {
            let k = self.slot(old);
            self.slots[k].retain(|m| *m != o);
        }
        if let Some(new) = c {
            let k = self.slot(new);
            let at = self.slots[k].partition_point(|m| *m < o);
            self.slots[k].insert(at, o);
        }
        self.t[o] = c;
    }
}

// TRLC-LINKS: REQ-TC-053
/// Whether the operations `members` (several) can form one instruction: none exclusive, a
/// shape the bundler forms, and in SIMD loops the multiplier/ALU operand groups
/// (`strict`, bundle::groups_possible: a split bundle there costs a kernel instruction per
/// pass; SISD loops keep the looser test, which on the ports gave the allocator more room).
pub(super) fn share(mf: &MFunc, ops: &[Op], (members, strict): (&[usize], bool)) -> bool {
    if members.iter().any(|m| ops[*m].res == Res::Excl) {
        return false;
    }
    let mis: Vec<&MI> = members.iter().map(|m| &ops[*m].mi).collect();
    if !bundle::shape_ok(mf, &mis) {
        return false;
    }
    let comps: Vec<&MI> = mis
        .into_iter()
        .filter(|m| bundle::packable_comp(m))
        .collect();
    !(strict && matches!(comps[..], [a, b] if !bundle::groups_possible(a, b)))
}

// TRLC-LINKS: REQ-TC-095
/// The target stalls a fixed-point computation right after a float multiply
/// (sharc_isa::machine `FmulToFixed`: the ADSP-2146x, PGR 4-118; not SHARC+).
pub(super) fn fmul_fixed_stalls() -> bool {
    crate::target::machine().stall(sharc_isa::machine::Hazard::FmulToFixed, 1) > 0
}

// TRLC-LINKS: REQ-TC-1333
/// With `SHARC_CC_MUL_DIST=1` (crate::dagdist::mul_dist), on a target where a multiplication
/// stalls after the instruction that wrote both its operands (the ADSP-2146x, PGR 4-111) and
/// whose edges carry no two-cycle results (not with crate::postsched).
pub(super) fn mul_fresh_stalls() -> bool {
    use sharc_isa::machine::Hazard;
    crate::dagdist::mul_dist()
        && !crate::postsched::enabled()
        && crate::target::machine().stall(Hazard::MulOperandsFresh, 1) > 0
}

// TRLC-LINKS: REQ-TC-095
/// `mi` multiplies floats.
pub(super) fn is_fmul(mi: &MI) -> bool {
    matches!(mi, MI::Comp(_, Comp::Op2(Op2::FMul, ..)))
}

// TRLC-LINKS: REQ-TC-095
/// `mi` is a computation reading a fixed-point operand (PGR 4-118): any but the float ALU
/// operations on float operands and the float multiply (`FLOAT` reads a fixed-point one).
pub(super) fn reads_fixed(mi: &MI) -> bool {
    use crate::mir::Op1::*;
    match mi {
        MI::Comp(_, Comp::Op2(o, ..)) => !matches!(
            o,
            Op2::FAdd
                | Op2::FSub
                | Op2::FMin
                | Op2::FMax
                | Op2::FCopysign
                | Op2::FClip
                | Op2::FixBy
                | Op2::TruncBy
                | Op2::Scalb
                | Op2::FMul
        ),
        MI::Comp(_, Comp::Op1(o, ..)) => !matches!(
            o,
            FPass | FNeg | FAbs | Fix | Trunc | Rnd | Recips | Rsqrts | Mant | Logb
        ),
        MI::Comp(_, Comp::FComp(..) | Comp::Dp(..) | Comp::Fixup(..)) => false,
        MI::Comp(..) => true,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-053
/// Whether `e` connects two distinct operations that both belong to `members`.
fn in_member_pair(e: &Edge, members: &[usize]) -> bool {
    e.from != e.to && members.contains(&e.from) && members.contains(&e.to)
}

// TRLC-LINKS: REQ-TC-053
/// Adds same-slot ordering constraints so a rebased access reads its base before its MODIFY.
fn add_rebase_order(
    rebase: impl Fn(usize) -> Option<usize>,
    members: &[usize],
    before: &mut Vec<(usize, usize)>,
) {
    for &m in members {
        if let Some(md) = rebase(m).filter(|md| members.contains(md)) {
            before.push((m, md));
        }
    }
}

// TRLC-LINKS: REQ-TC-053
/// Same-slot ordering constraints that the dependences `edges` put on `members`, or `None`
/// if one with a latency would fall in the same instruction.
fn collect_slot_edges<'e>(
    edges: impl Iterator<Item = &'e Edge>,
    (t, ii): (&[Option<i32>], i32),
    members: &[usize],
) -> Option<Vec<(usize, usize)>> {
    let mut before: Vec<(usize, usize)> = Vec::new();
    for e in edges.filter(|e| in_member_pair(e, members)) {
        if t[e.from]? != t[e.to]? + e.dist * ii {
            continue;
        }
        if e.lat > 0 {
            return None;
        }
        before.push((e.from, e.to));
    }
    Some(before)
}

// TRLC-LINKS: REQ-TC-053
/// Topologically orders `members` respecting `before`, preserving `members` order on ties.
fn topo_order(members: &[usize], before: &[(usize, usize)]) -> Option<Vec<usize>> {
    let mut left: Vec<usize> = members.to_vec();
    let mut order = Vec::new();
    while !left.is_empty() {
        let k = left
            .iter()
            .position(|m| !before.iter().any(|(f, to)| to == m && left.contains(f)))?;
        order.push(left.remove(k));
    }
    Some(order)
}

// TRLC-LINKS: REQ-TC-053
/// Longest same-iteration dependence path from each operation.
fn compute_heights(g: &Graph) -> Vec<i32> {
    let mut height = vec![0i32; g.len()];
    for a in (0..g.len()).rev() {
        for e in g.from[a].iter().filter(|e| e.dist == 0 && e.to > a) {
            height[a] = height[a].max(e.lat + height[e.to]);
        }
    }
    height
}

// TRLC-LINKS: REQ-TC-053
/// Scheduling priority order: descending critical-path height, ties broken by code order
/// (or a seeded order under `-fsearch-seed`).
fn compute_prio(g: &Graph) -> Vec<usize> {
    let height = compute_heights(g);
    let mut prio: Vec<usize> = (0..g.len()).collect();
    prio.sort_by_key(|a| (-height[*a], crate::seed::perturb(*a as u64), *a));
    prio
}

// TRLC-LINKS: REQ-TC-053
/// Shifts scheduled times so the earliest operation starts at 0.
fn normalize_times(t: &[Option<i32>]) -> Vec<i32> {
    let lo = t.iter().map(|x| x.unwrap()).min().unwrap_or(0);
    t.iter().map(|x| x.unwrap() - lo).collect()
}

// TRLC-LINKS: REQ-TC-053
/// One Bellman-Ford relaxation pass over `edges` at initiation interval `ii`.
fn relax_edges<'e>(d: &mut [i64], edges: impl Iterator<Item = &'e Edge>, ii: i32) -> bool {
    let mut changed = false;
    for e in edges {
        let v = d[e.from] + (e.lat - e.dist * ii) as i64;
        if v > d[e.to] {
            d[e.to] = v;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-053
/// Whether every dependence cycle fits in `ii`: no cycle with positive total weight
/// `lat - dist * ii` (Bellman-Ford longest paths; a positive cycle keeps relaxing). This is the
/// recurrence lower bound of the initiation interval, checked before the (much costlier)
/// scheduling attempt.
fn recurrences_fit(g: &Graph, ii: i32) -> bool {
    let mut d = vec![0i64; g.len()];
    (0..=g.len()).any(|_| !relax_edges(&mut d, g.edges(), ii))
}

impl<'a> SchedCtx<'a> {
    // TRLC-LINKS: REQ-TC-053
    /// Whether the operations in the kernel instruction of cycle `c` can share it: a shape
    /// the bundler forms, and an order that respects the anti dependences between instances.
    fn slot_fits(&self, t: &Times, c: i32) -> bool {
        TRIED.with(|n| n.set(n.get() + 1));
        let members = t.members(c);
        if members.len() <= 1 {
            return true;
        }
        if !self.g.room(members, self.strict) {
            return false;
        }
        let edges = members.iter().flat_map(|m| &self.g.from[*m]);
        let Some(mut before) = collect_slot_edges(edges, (&t.t, self.ii), members) else {
            return false;
        };
        add_rebase_order(|m| self.g.nodes[m].rebase, members, &mut before);
        before.is_empty() || topo_order(members, &before).is_some()
    }

    // TRLC-LINKS: REQ-TC-053
    /// Earliest time of `o` its scheduled predecessors allow, if any is scheduled.
    fn earliest(&self, t: &[Option<i32>], o: usize) -> Option<i32> {
        let after = |e: &Edge| t[e.from].map(|tf| tf + e.lat - e.dist * self.ii);
        self.g.to[o].iter().filter_map(after).max()
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-623
    /// Latest time of `o` its scheduled successors allow, if any is scheduled.
    fn latest(&self, t: &[Option<i32>], o: usize) -> Option<i32> {
        let before = |e: &Edge| t[e.to].map(|tt| tt - e.lat + e.dist * self.ii);
        self.g.from[o].iter().filter_map(before).min()
    }

    // TRLC-LINKS: REQ-TC-053
    /// Candidate issue times for operation `o` bounded by already-scheduled neighbours.
    fn op_window(&self, t: &[Option<i32>], o: usize) -> Vec<i32> {
        match (self.earliest(t, o), self.latest(t, o)) {
            (Some(a), Some(b)) => (a..=b.min(a + self.ii - 1)).collect(),
            (Some(a), None) => (a..a + self.ii).collect(),
            (None, Some(b)) => (b - self.ii + 1..=b).rev().collect(),
            (None, None) => (0..self.ii).collect(),
        }
    }

    // TRLC-LINKS: REQ-TC-623
    /// Operations currently scheduled that violate a modulo flag-span reservation with `o`
    /// placed at `t[o] = Some(c)`: no dead writer `k` of group `g` may land in `[tw, tr)`
    /// modulo `ii` for any live span `(g, w, r, dist)`.
    fn flag_conflicts(&self, t: &[Option<i32>], o: usize, c: i32) -> Vec<usize> {
        if self.g.fres.spans.is_empty() {
            return Vec::new();
        }
        let mut bad = Vec::new();
        self.dead_writer_conflicts(t, (o, c), &mut bad);
        self.live_span_conflicts(t, o, &mut bad);
        bad.sort_unstable();
        bad.dedup();
        bad
    }

    // TRLC-LINKS: REQ-TC-623
    /// Whether dead flag writer at time `tk` lands inside live modulo span `[tw, tr + dist*ii)`.
    fn span_hits(&self, tk: i32, (tw, tr, dist): (i32, i32, i32)) -> bool {
        let d = tr + dist * self.ii - tw;
        d > 0 && (d >= self.ii || (tk - tw).rem_euclid(self.ii) < d)
    }

    // TRLC-LINKS: REQ-TC-623, REQ-TC-1562
    /// The span `(tw, tr, dist)` of group `g` as [`Self::span_hits`] takes it: a half of PX
    /// stays reserved through its reader's instruction too (two moves of PX never share one,
    /// so the next writer comes after it), the flags up to their reader.
    fn reserved(g: u8, (tw, tr, dist): (i32, i32, i32)) -> (i32, i32, i32) {
        (tw, tr + i32::from(super::pxweb::is_group(g)), dist)
    }

    // TRLC-LINKS: REQ-TC-623
    /// Live spans violated when dead writer `o` is placed at `c`.
    fn dead_writer_conflicts(&self, t: &[Option<i32>], (o, c): (usize, i32), bad: &mut Vec<usize>) {
        let Some(dgs) = self.g.fres.dead.get(o) else {
            return;
        };
        for &(sg, w, r, dist) in &self.g.fres.spans {
            // A writer of a half of PX is no intruder in its own web (its next pass comes
            // after the web's readers by their dependences).
            if !dgs.contains(&sg) || (w == o && super::pxweb::is_group(sg)) {
                continue;
            }
            let (Some(tw), Some(tr)) = (t[w], t[r]) else {
                continue;
            };
            if self.span_hits(c, Self::reserved(sg, (tw, tr, dist))) {
                bad.extend([w, r]);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-623
    /// Scheduled dead writers violated when endpoint `o` of a live span is placed.
    fn live_span_conflicts(&self, t: &[Option<i32>], o: usize, bad: &mut Vec<usize>) {
        for &(g, w, r, dist) in &self.g.fres.spans {
            if o != w && o != r {
                continue;
            }
            if let (Some(tw), Some(tr)) = (t[w], t[r]) {
                let span = Self::reserved(g, (tw, tr, dist));
                self.collect_hitting_dead(t, ((o, g, w), span), bad);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-623
    fn collect_hitting_dead(
        &self,
        t: &[Option<i32>],
        ((o, g, w), span): ((usize, u8, usize), (i32, i32, i32)),
        bad: &mut Vec<usize>,
    ) {
        let hits = self
            .g
            .fres
            .dead
            .iter()
            .enumerate()
            .filter(|&(k, dgs)| k != o && dgs.contains(&g))
            .filter(|&(k, _)| k != w || !super::pxweb::is_group(g))
            .filter(|&(k, _)| t[k].is_some_and(|tk| self.span_hits(tk, span)))
            .map(|(k, _)| k);
        bad.extend(hits);
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-095
    /// The kernel instruction of the slot of cycle `c`: whether it multiplies floats, and
    /// whether it reads a fixed-point operand (PGR 4-118: not in a multiplier/ALU
    /// instruction with a float multiply, as the simulator and sharc-wcet count it).
    fn slot_kind(&self, t: &Times, c: i32) -> (bool, bool) {
        let ms = t.members(c);
        let fmul = ms.iter().any(|m| self.g.nodes[*m].fmul);
        let fixed = !fmul && ms.iter().any(|m| self.g.nodes[*m].fixed);
        (fmul, fixed)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-095
    /// With `t` placing an operation at `c`: a float multiply in the kernel instruction
    /// before a fixed-point computation, at `c` or next to it (cyclically: the last kernel
    /// instruction precedes the first), on a target where that stalls (the ADSP-2146x, PGR
    /// 4-118; `dk_noise`: one stall a pass from `env * dec` in the last instruction before
    /// the first `LSHIFT`); or [`Self::mul_fresh_hazard`].
    fn fmul_fixed_hazard(&self, t: &Times, c: i32) -> bool {
        if self.mul_fresh_hazard(t, c) {
            return true;
        }
        if !self.g.fixed_stalls {
            return false;
        }
        let (fm_prev, _) = self.slot_kind(t, c - 1);
        let (fm, fx) = self.slot_kind(t, c);
        if fm_prev && fx {
            return true;
        }
        fm && self.slot_kind(t, c + 1).1
    }

    // TRLC-LINKS: REQ-TC-1333
    /// With [`mul_fresh_stalls`] and `t` placing an operation at `c`: a kernel instruction
    /// next to `c`'s (cyclically) or `c`'s own multiplies two registers that the computes of
    /// the instruction before it wrote (PGR 4-111; the latencies of the dependence graph see
    /// one compute at a time, sched::stall_lat).
    fn mul_fresh_hazard(&self, t: &Times, c: i32) -> bool {
        if self.g.fresh.is_empty() {
            return false;
        }
        let bundle = |c: i32| {
            let part = |m: &usize| self.g.fresh[*m].clone();
            MI::Multi(t.members(c).iter().map(part).collect())
        };
        let (before, at, after) = (bundle(c - 1), bundle(c), bundle(c + 1));
        let fresh = |p: &MI, m: &MI| {
            crate::mi_parts(m)
                .iter()
                .any(|y| crate::costsim::mul_fresh_at(p, y, 1) > 0)
        };
        fresh(&before, &at) || fresh(&at, &after)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-095
    /// Whether operation `o` is placed preferring a slot without a float-multiply-to-fixed
    /// stall: a float multiply, while the preference is on. Fixed-point readers are placed
    /// plainly: moving them gained nothing and could bundle an increment with a load that
    /// otherwise folds into its index-register copy (an application's NAM kernel: `I2 = PM(..)` split
    /// into a load and a copy, WCET +1).
    fn stall_prone(&self, o: usize) -> bool {
        let comp = !self.g.fresh.is_empty() && self.g.nodes[o].comp;
        self.calm && (self.g.nodes[o].fmul || comp)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-623
    /// With `t` placing `o` at `c`: a legal instruction there and no flag conflict.
    fn legal_at(&self, t: &Times, (o, c): (usize, i32)) -> bool {
        if !self.slot_fits(t, c) || !self.flag_conflicts(&t.t, o, c).is_empty() {
            return false;
        }
        !self.g.px || self.px_room(&t.t, (o, c))
    }

    // TRLC-LINKS: REQ-TC-1562
    /// Whether a writer `o` of a half of PX placed at `c` leaves room for its web: the
    /// instructions after it that its unplaced readers need (one each, and one for every
    /// unplaced writer of the other half that a reader waits for) hold no writer of the half
    /// from another web. Without this look ahead a store's `PX = Rn` takes the first free
    /// instruction and its memory access finds PX taken by the next load, which eviction
    /// does not undo within its budget. Only a preference of the search: the reservations
    /// ([`Self::flag_conflicts`]) decide what is legal.
    fn px_room(&self, t: &[Option<i32>], (o, c): (usize, i32)) -> bool {
        let px = |s: &&(u8, usize, usize, i32)| super::pxweb::is_group(s.0);
        let mine: Vec<_> = self.g.fres.spans.iter().filter(px).collect();
        let mine: Vec<_> = mine
            .into_iter()
            .filter(|s| s.1 == o && t[s.2].is_none())
            .collect();
        if mine.is_empty() {
            return true;
        }
        let readers: BTreeSet<usize> = mine.iter().map(|s| s.2).collect();
        let feeders: BTreeSet<usize> = self
            .g
            .fres
            .spans
            .iter()
            .filter(px)
            .filter(|s| readers.contains(&s.2) && s.1 != o && t[s.1].is_none())
            .map(|s| s.1)
            .collect();
        let need = (readers.len() + feeders.len()) as i32;
        let taken = |k: usize| {
            let near = |tk: i32| (1..=need).contains(&(tk - c).rem_euclid(self.ii));
            let writes = |g: &u8| mine.iter().any(|s| s.0 == *g);
            k != o && t[k].is_some_and(near) && self.g.fres.dead[k].iter().any(writes)
        };
        need < self.ii && !(0..self.g.len()).any(taken)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-095
    /// The first of `cands` where `fits` holds for `o`, preferring, when `o` is
    /// [`Self::stall_prone`], one without a float-multiply-to-fixed stall next to it (one pass
    /// over the candidates).
    fn pick_calm(
        &self,
        t: &mut Times,
        (o, cands): (usize, &[i32]),
        fits: &dyn Fn(&Times, i32) -> bool,
    ) -> Option<i32> {
        let prone = self.stall_prone(o);
        let saved = t.t[o];
        let mut first = None;
        for &c in cands {
            t.put(o, Some(c));
            if !fits(t, c) {
                continue;
            }
            if !prone || !self.fmul_fixed_hazard(t, c) {
                t.put(o, saved);
                return Some(c);
            }
            first = first.or(Some(c));
        }
        t.put(o, saved);
        first
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-623
    /// Tries to place operation `o` into the first legal slot of its window without eviction,
    /// preferring one without a float-multiply-to-fixed stall ([`Self::fmul_fixed_hazard`]).
    fn try_place_greedy(&self, t: &mut Times, o: usize) -> bool {
        let window = self.op_window(&t.t, o);
        let c = self.pick_calm(t, (o, &window), &|tt, c| self.legal_at(tt, (o, c)));
        t.put(o, c);
        c.is_some()
    }

    // TRLC-LINKS: REQ-TC-053
    /// Iterative modulo scheduling for one II: the time of each operation, or `None`.
    fn schedule(&self) -> Option<Vec<i32>> {
        let n = self.g.len();
        if self.ii < self.g.floor() || !recurrences_fit(self.g, self.ii) {
            return None;
        }
        // For independent conversion chains, scheduling every load first
        // keeps an entire frame live across FLOAT and RND. Try finishing
        // each chain first, filling its free move slots with later loads.
        let chains = self.g.nodes.iter().filter(|o| o.float).count() >= 2;
        let in_order = || self.place_all(0..n);
        if let Some(t) = chains.then(in_order).flatten() {
            return Some(t);
        }
        let prio = compute_prio(self.g);
        self.place_all(prio.iter().copied())
            .or_else(|| self.ims(&prio))
            .or_else(|| self.compute_first(prio))
    }

    // TRLC-LINKS: REQ-TC-053
    /// The times when each of `order` takes the first legal slot of its window, if all fit.
    fn place_all(&self, mut order: impl Iterator<Item = usize>) -> Option<Vec<i32>> {
        let mut t = Times::new(self.g.len(), self.ii);
        order
            .all(|o| self.try_place_greedy(&mut t, o))
            .then(|| normalize_times(&t.t))
    }

    // TRLC-LINKS: REQ-TC-053
    /// A sample load placed too early can keep a carried multiply
    /// from sharing the ALU slot. Try placing the recurrence first.
    fn compute_first(&self, mut order: Vec<usize>) -> Option<Vec<i32>> {
        if self.ii > 3 || self.g.len() > 8 || !self.g.five_stage {
            return None;
        }
        order.sort_by_key(|&i| self.g.nodes[i].mem);
        self.place_all(order.into_iter())
    }

    // TRLC-LINKS: REQ-TC-053
    /// Iterative modulo scheduling with eviction (Rau 1994, section 3): an operation that fits
    /// nowhere in its window is placed anyway and the operations it conflicts with (same
    /// instruction, or violated dependences) are unscheduled again, within a step budget.
    fn ims(&self, prio: &[usize]) -> Option<Vec<i32>> {
        let mut st = ImsState::new(self, prio);
        let mut budget = 10 * self.g.len() + 20;
        while let Some(&o) = prio.iter().find(|o| st.t.t[**o].is_none()) {
            if budget == 0 || !st.place(o) {
                return None;
            }
            budget -= 1;
        }
        Some(normalize_times(&st.t.t))
    }
}

/// Mutable state of iterative modulo scheduling with eviction ([`SchedCtx::ims`]).
struct ImsState<'a> {
    cx: &'a SchedCtx<'a>,
    t: Times,
    last: Vec<Option<i32>>,
    rank: Vec<usize>,
}

impl<'a> ImsState<'a> {
    // TRLC-LINKS: REQ-TC-053
    fn new(cx: &'a SchedCtx<'a>, prio: &[usize]) -> Self {
        let n = cx.g.len();
        let mut rank = vec![0; n];
        for (k, o) in prio.iter().enumerate() {
            rank[*o] = k;
        }
        Self {
            cx,
            t: Times::new(n, cx.ii),
            last: vec![None; n],
            rank,
        }
    }

    // TRLC-LINKS: REQ-TC-623
    /// Whether `o` has any scheduled same-iteration (distance 0) predecessor.
    fn has_same_iter_pred(&self, o: usize) -> bool {
        let placed = |e: &Edge| e.dist == 0 && self.t.t[e.from].is_some();
        self.cx.g.to[o].iter().any(placed)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-623
    /// First conflict-free cycle in `est..est + ii` for operation `o`, if any. When `o` has
    /// no same-iteration scheduled predecessor and has a scheduled successor (e.g. a load
    /// feeding a late compute), scans downward from `lst` to keep its live range short.
    fn find_slot(&mut self, o: usize, est: i32) -> Option<i32> {
        let hi = est + self.cx.ii - 1;
        // No time after it satisfies the scheduled successors.
        let lst = self.cx.latest(&self.t.t, o);
        let last = lst.map_or(hi, |l| l.min(hi));
        let cands: Vec<i32> = if lst.is_some() && !self.has_same_iter_pred(o) {
            (est..=last).rev().collect()
        } else {
            (est..=last).collect()
        };
        let fits = |t: &Times, c: i32| self.cx.legal_at(t, (o, c));
        self.cx.pick_calm(&mut self.t, (o, &cands), &fits)
    }

    // TRLC-LINKS: REQ-TC-053
    /// Chooses a cycle for `o`: conflict-free if available, else advancing past `last[o]`.
    fn pick_time(&mut self, o: usize) -> i32 {
        let est = self.cx.earliest(&self.t.t, o).unwrap_or(0);
        self.find_slot(o, est).unwrap_or(match self.last[o] {
            Some(p) if p >= est => p + 1,
            _ => est,
        })
    }

    // TRLC-LINKS: REQ-TC-053
    /// Unschedules the neighbours of `o` whose dependence is violated with `o` at `c`.
    fn evict_neighbours(&mut self, (o, c): (usize, i32)) {
        let g = self.cx.g;
        let delta = |e: &Edge| e.lat - e.dist * self.cx.ii;
        let early = |e: &&Edge| self.t.t[e.to].is_some_and(|tt| tt < c + delta(e));
        let late = |e: &&Edge| self.t.t[e.from].is_some_and(|tf| c < tf + delta(e));
        let after = g.from[o].iter().filter(early).map(|e| e.to);
        let before = g.to[o].iter().filter(late).map(|e| e.from);
        for v in after.chain(before).collect::<Vec<usize>>() {
            self.t.put(v, None);
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// Unschedules the lowest-priority slot-mates of `o` at cycle `c` until the slot fits.
    fn evict_slot_conflicts(&mut self, o: usize, c: i32) -> bool {
        loop {
            if self.cx.slot_fits(&self.t, c) {
                return true;
            }
            let others = self.t.members(c).iter().copied().filter(|m| *m != o);
            let Some(v) = others.max_by_key(|m| self.rank[*m]) else {
                return false;
            };
            self.t.put(v, None);
        }
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-623
    /// Places `o` and evicts any conflicting neighbours, flag-span violators, or slot-mates.
    fn place(&mut self, o: usize) -> bool {
        let c = self.pick_time(o);
        self.t.put(o, Some(c));
        self.last[o] = Some(c);
        self.evict_neighbours((o, c));
        for v in self.cx.flag_conflicts(&self.t.t, o, c) {
            if v != o {
                self.t.put(v, None);
            }
        }
        self.evict_slot_conflicts(o, c)
    }
}

// TRLC-LINKS: REQ-TC-053
/// Bundling order of `members` in one kernel instruction, or `None` if they cannot share it.
pub(super) fn slot_order(
    mf: &MFunc,
    (ops, edges, ii): (&[Op], &[Edge], i32),
    (t, members): (&[Option<i32>], &[usize]),
) -> Option<Vec<usize>> {
    let strict = STRICT_GROUPS.with(|g| g.get());
    if members.len() > 1 && !share(mf, ops, (members, strict)) {
        return None;
    }
    let mut before = collect_slot_edges(edges.iter(), (t, ii), members)?;
    add_rebase_order(|m| ops[m].rebase.map(|r| r.0), members, &mut before);
    topo_order(members, &before)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-095
/// Whether [`schedule`] tries the float-multiply-to-fixed preference for `ops`: the target
/// stalls there, `ops` hold a float multiply and a fixed-point reader, and
/// `SHARC_CC_FMUL_CALM` is not `0`; or, with [`mul_fresh_stalls`], `ops` multiply (the
/// preference then also avoids fresh multiplier operands, [`SchedCtx::mul_fresh_hazard`]).
pub(super) fn prefers_calm(ops: &[Op]) -> bool {
    let has = |p: fn(&MI) -> bool| ops.iter().any(|o| p(&o.mi));
    let muls = |m: &MI| {
        matches!(
            m,
            MI::Comp(
                _,
                Comp::Op2(Op2::Mul(..) | Op2::FMul, ..) | Comp::MrMul(..) | Comp::MrMac(..)
            )
        )
    };
    if mul_fresh_stalls() && has(muls) {
        return true;
    }
    if std::env::var_os("SHARC_CC_FMUL_CALM").is_some_and(|v| v == "0") || !fmul_fixed_stalls() {
        return false;
    }
    has(is_fmul) && has(reads_fixed)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-623, REQ-TC-095
/// Schedules `g` at initiation interval `ii`, `strict`: within the operand groups. Where a float multiply stalls
/// a following fixed-point computation (the ADSP-2146x), slots avoiding that stall are
/// preferred only while a schedule at `ii` still exists that way; otherwise the plain
/// schedule at `ii` is taken, so the preference never costs a kernel instruction
/// (`faust_string`: the preference alone found no schedule at II 16, only at 17). Bodies
/// without both a float multiply and a fixed-point reader are scheduled plainly;
/// `SHARC_CC_FMUL_CALM=0` turns the preference off.
fn schedule(g: &Graph, ii: i32, strict: bool) -> Option<Vec<i32>> {
    let cx = |calm| SchedCtx {
        g,
        ii,
        strict,
        calm,
    };
    g.calm
        .then(|| cx(true).schedule())
        .flatten()
        .or_else(|| cx(false).schedule())
}

// TRLC-LINKS: REQ-TC-053
/// Number of instructions the body takes when adjacent operations are packed in their
/// original order (what the packer achieves without scheduling).
fn greedy_len(mf: &MFunc, ops: &[Op], edges: &[Edge]) -> i32 {
    greedy_bundles(mf, ops, edges).last().map_or(0, |b| b + 1) as i32
}

// TRLC-LINKS: REQ-TC-053
/// Operation `k` depends, in the same iteration and with a latency, on one of `cur`.
fn depends_on(edges: &[Edge], cur: &[usize], k: usize) -> bool {
    edges
        .iter()
        .filter(|e| e.to == k && e.dist == 0)
        .any(|e| e.lat > 0 && cur.contains(&e.from))
}

// TRLC-LINKS: REQ-TC-053
/// The operations `trial` can form one instruction: no exclusive operation among several,
/// and a shape the bundler can form.
fn fits(mf: &MFunc, ops: &[Op], trial: &[usize]) -> bool {
    let excl = trial.len() > 1 && trial.iter().any(|m| ops[*m].res == Res::Excl);
    let mis: Vec<&MI> = trial.iter().map(|m| &ops[*m].mi).collect();
    !excl && bundle::shape_ok(mf, &mis)
}

// TRLC-LINKS: REQ-TC-053
/// The bundle of each operation when the body is packed in order, a new bundle starting at a
/// dependence, an exclusive operation or a shape the bundler cannot form.
fn greedy_bundles(mf: &MFunc, ops: &[Op], edges: &[Edge]) -> Vec<usize> {
    let mut of = Vec::with_capacity(ops.len());
    let mut cur: Vec<usize> = Vec::new();
    for k in 0..ops.len() {
        let mut trial = cur.clone();
        trial.push(k);
        if cur.is_empty() || (!depends_on(edges, &cur, k) && fits(mf, ops, &trial)) {
            cur = trial;
        } else {
            cur = vec![k];
        }
        let n = of
            .last()
            .map_or(0, |&b: &usize| b + usize::from(cur.len() == 1));
        of.push(n);
    }
    of
}

// TRLC-LINKS: REQ-TC-095
/// Cycles of the in-order packing of [`greedy_bundles`] when every bundle waits for the
/// latencies of its operands (the stalls the hardware would insert).
fn greedy_cycles(mf: &MFunc, ops: &[Op], edges: &[Edge]) -> i32 {
    let of = greedy_bundles(mf, ops, edges);
    let nb = of.last().map_or(0, |b| b + 1);
    let mut start = vec![0i32; nb];
    for b in 1..nb {
        let ready = edges
            .iter()
            .filter(|e| e.dist == 0 && of[e.to] == b && of[e.from] < b)
            .map(|e| start[of[e.from]] + e.lat)
            .max()
            .unwrap_or(0);
        start[b] = ready.max(start[b - 1] + 1);
    }
    start.last().map_or(0, |s| s + 1)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-095
/// The longest kernel worth searching: the in-order body's length. On SHARC+ (two-cycle
/// results, long DAG load latencies) the body's stall cycles count too; the 2146x keeps its
/// bundle count, whose schedules the 2146x output guard holds.
pub(super) fn search_limit(mf: &MFunc, ops: &[Op], edges: &[Edge]) -> i32 {
    if crate::target::cpu().has_dp() {
        greedy_cycles(mf, ops, edges)
    } else {
        greedy_len(mf, ops, edges)
    }
}

// TRLC-LINKS: REQ-TC-1562
/// The shortest kernel the reservations of PX allow (1 without any): a web holds its half
/// of PX for the instruction of its writer and at least one more, that of its reader, so a
/// kernel has two instructions for every web of a half.
pub(super) fn px_floor(fres: &FlagRes) -> i32 {
    let webs = |g: u8| {
        let writers = fres.spans.iter().filter(|s| s.0 == g).map(|s| s.1);
        writers.collect::<BTreeSet<usize>>().len() as i32
    };
    let most = super::pxweb::GROUPS.into_iter().map(webs).max();
    (2 * most.unwrap_or(0)).max(1)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-623
/// The shortest kernel below `limit` with at most `max_stages` stages: (II, times, stages).
/// No length below [`Graph::floor`] is tried.
pub(super) fn search_ii(
    mf: &MFunc,
    (ops, edges, fres): (&[Op], &[Edge], &FlagRes),
    (limit, max_stages): (i32, i32),
) -> Found {
    let strict = STRICT_GROUPS.with(|g| g.get());
    let graph = Graph::new(mf, (ops, edges, fres));
    remembered(graph, (limit, max_stages, strict), |g| {
        (g.floor()..limit).find_map(|ii| {
            let r = schedule(g, ii, strict);
            if std::env::var_os("SHARC_CC_DUMP").is_some() {
                eprintln!("  ii {}: {:?}", ii, r);
            }
            let t = grouped(g, (ii, r?), strict);
            let stages = t.iter().max().unwrap() / ii + 1;
            (stages <= max_stages).then_some((ii, t, stages))
        })
    })
}

// TRLC-LINKS: REQ-TC-1564
/// The shortest schedule of a straight-line run below `limit` instructions: every operation
/// once, in one pass (no time at or after the length), as (length, times). The search
/// starts at the longest dependence path and at the number of moves of PX, none of which
/// shares an instruction with another.
pub(super) fn schedule_run(
    mf: &MFunc,
    (ops, edges, fres): (&[Op], &[Edge], &FlagRes),
    limit: i32,
) -> Option<(i32, Vec<i32>)> {
    let strict = STRICT_GROUPS.with(|g| g.get());
    let g = Graph::new(mf, (ops, edges, fres));
    let path = compute_heights(&g).into_iter().max()? + 1;
    let half = |k: &Key| match k {
        Key::Px(..) => true,
        Key::R(r) => bundle::is_px(*r),
        Key::Flags(_) => false,
    };
    let px = |o: &&Op| o.defs.iter().chain(&o.uses).any(half);
    let moves = ops.iter().filter(px).count() as i32;
    let fits = |ii: i32| {
        let t = schedule(&g, ii, strict)?;
        t.iter().all(|x| *x < ii).then_some((ii, t))
    };
    let (mut lo, mut hi) = (path.max(moves), limit - 1);
    if lo > hi {
        return None;
    }
    let mut best = fits(hi)?;
    while lo < hi {
        let mid = (lo + hi) / 2;
        match fits(mid) {
            Some(b) => (best, hi) = (b, mid),
            None => lo = mid + 1,
        }
    }
    Some(best)
}

// TRLC-LINKS: REQ-TC-424
/// A SISD schedule `t` at `ii` with a multiplier/ALU pair whose operands no allocation can
/// serve (bundle::groups_possible: the packer splits it, one more kernel instruction per
/// pass) is replaced by the schedule with the operand groups enforced, when one exists at the
/// same `ii` (eng_ramp: `F = x * g` and `g = g + dg` in one instruction).
fn grouped(g: &Graph, (ii, t): (i32, Vec<i32>), strict: bool) -> Vec<i32> {
    let splits = |c: i32| {
        let members: Vec<usize> = (0..t.len()).filter(|m| t[*m].rem_euclid(ii) == c).collect();
        g.splits(&members)
    };
    if strict || !(0..ii).any(splits) {
        return t;
    }
    schedule(g, ii, true).unwrap_or(t)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Op1, Reg};
    use sharc_isa::target::Cpu;

    // TRLC-LINKS: REQ-TC-095
    /// Fixed-point readers (PGR 4-118): integer ALU and shifter operations and FLOAT; not
    /// the float ALU operations or the float multiply.
    #[test]
    fn fixed_point_readers() {
        let (a, b, c) = (Reg::R(0), Reg::R(1), Reg::R(2));
        let op2 = |o| MI::Comp(None, Comp::Op2(o, a, b, c));
        let op1 = |o| MI::Comp(None, Comp::Op1(o, a, b));
        let fixed = [op2(Op2::Xor), op1(Op1::LshiftI(13)), op2(Op2::FloatBy)];
        let float = [op2(Op2::FAdd), op1(Op1::Rnd), op2(Op2::FMul)];
        assert!(fixed.iter().all(reads_fixed));
        assert!(!float.iter().any(reads_fixed));
        assert!(is_fmul(&op2(Op2::FMul)) && !is_fmul(&op2(Op2::FAdd)));
    }

    // TRLC-LINKS: REQ-TC-095
    /// The float-multiply-to-fixed stall is avoided on the ADSP-2146x only.
    #[test]
    fn fmul_fixed_stall_per_target() {
        assert!(crate::target::with(Cpu::Adsp2146x, fmul_fixed_stalls));
        assert!(!crate::target::with(Cpu::Adsp2156x, fmul_fixed_stalls));
    }
}
