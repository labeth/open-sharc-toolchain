// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Iterative modulo scheduling (Rau 1994) and greedy packing bounds for hardware loop
//! bodies (docs/architecture.md, docs/sharc-plus.md, PGR 3-34).

use super::deps::{Edge, Key, Op, Res};
use super::flags::FlagRes;
use super::STRICT_GROUPS;
use crate::bundle;
use crate::mir::{Comp, MFunc, Op2, MI};
use std::collections::BTreeSet;

/// Context for modulo scheduling one loop body at initiation interval `ii`.
struct SchedCtx<'a> {
    mf: &'a MFunc,
    ops: &'a [Op],
    edges: &'a [Edge],
    fres: &'a FlagRes,
    ii: i32,
    /// Prefer slots without a float-multiply-to-fixed stall ([`SchedCtx::fmul_fixed_hazard`]).
    calm: bool,
}

// TRLC-LINKS: REQ-TC-053
/// Whether the operations `members` (several) can form one instruction: none exclusive, a
/// shape the bundler forms, and in SIMD loops the multiplier/ALU operand groups
/// (bundle::groups_possible: a split bundle there costs a kernel instruction per pass;
/// SISD loops keep the looser test, which on the ports gave the allocator more room).
fn can_share(mf: &MFunc, ops: &[Op], members: &[usize]) -> bool {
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
    let strict = STRICT_GROUPS.with(|g| g.get());
    !(strict && matches!(comps[..], [a, b] if !bundle::groups_possible(a, b)))
}

// TRLC-LINKS: REQ-TC-095
/// The target stalls a fixed-point computation right after a float multiply
/// (sharc_isa::machine `FmulToFixed`: the ADSP-2146x, PGR 4-118; not SHARC+).
fn fmul_fixed_stalls() -> bool {
    crate::target::machine().stall(sharc_isa::machine::Hazard::FmulToFixed, 1) > 0
}

// TRLC-LINKS: REQ-TC-1333
/// With `SHARC_CC_MUL_DIST=1` (crate::dagdist::mul_dist), on a target where a multiplication
/// stalls after the instruction that wrote both its operands (the ADSP-2146x, PGR 4-111) and
/// whose edges carry no two-cycle results (not with crate::postsched).
fn mul_fresh_stalls() -> bool {
    use sharc_isa::machine::Hazard;
    crate::dagdist::mul_dist()
        && !crate::postsched::enabled()
        && crate::target::machine().stall(Hazard::MulOperandsFresh, 1) > 0
}

// TRLC-LINKS: REQ-TC-095
/// `mi` multiplies floats.
fn is_fmul(mi: &MI) -> bool {
    matches!(mi, MI::Comp(_, Comp::Op2(Op2::FMul, ..)))
}

// TRLC-LINKS: REQ-TC-095
/// `mi` is a computation reading a fixed-point operand (PGR 4-118): any but the float ALU
/// operations on float operands and the float multiply (`FLOAT` reads a fixed-point one).
fn reads_fixed(mi: &MI) -> bool {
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
fn add_rebase_order(ops: &[Op], members: &[usize], before: &mut Vec<(usize, usize)>) {
    for &m in members {
        if let Some((md, _)) = ops[m].rebase.filter(|(md, _)| members.contains(md)) {
            before.push((m, md));
        }
    }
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
fn compute_heights(n: usize, edges: &[Edge]) -> Vec<i32> {
    let mut height = vec![0i32; n];
    for a in (0..n).rev() {
        for e in edges
            .iter()
            .filter(|e| e.from == a && e.dist == 0 && e.to > a)
        {
            height[a] = height[a].max(e.lat + height[e.to]);
        }
    }
    height
}

// TRLC-LINKS: REQ-TC-053
/// Scheduling priority order: descending critical-path height, ties broken by code order
/// (or a seeded order under `-fsearch-seed`).
fn compute_prio(n: usize, edges: &[Edge]) -> Vec<usize> {
    let height = compute_heights(n, edges);
    let mut prio: Vec<usize> = (0..n).collect();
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
fn relax_edges(d: &mut [i64], edges: &[Edge], ii: i32) -> bool {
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
fn recurrences_fit(n: usize, edges: &[Edge], ii: i32) -> bool {
    let mut d = vec![0i64; n];
    (0..=n).any(|_| !relax_edges(&mut d, edges, ii))
}

impl<'a> SchedCtx<'a> {
    // TRLC-LINKS: REQ-TC-053
    /// Operations currently scheduled in the same modulo slot as cycle `c`.
    fn slot_members(&self, t: &[Option<i32>], c: i32) -> Vec<usize> {
        (0..self.ops.len())
            .filter(|m| t[*m].is_some_and(|x| (x - c).rem_euclid(self.ii) == 0))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-053
    /// Same-slot ordering constraints among `members`, or `None` if a positive-latency
    /// dependence would fall in the same instruction.
    fn collect_slot_edges(
        &self,
        t: &[Option<i32>],
        members: &[usize],
    ) -> Option<Vec<(usize, usize)>> {
        let mut before: Vec<(usize, usize)> = Vec::new();
        for e in self.edges {
            if !in_member_pair(e, members) {
                continue;
            }
            if t[e.from]? != t[e.to]? + e.dist * self.ii {
                continue;
            }
            if e.lat > 0 {
                return None;
            }
            before.push((e.from, e.to));
        }
        add_rebase_order(self.ops, members, &mut before);
        Some(before)
    }

    // TRLC-LINKS: REQ-TC-053
    /// Bundling of a set of operations in one instruction: their listed order (respecting the
    /// anti dependences between instances that share it), or `None` if they cannot share it.
    fn slot_order(&self, t: &[Option<i32>], members: &[usize]) -> Option<Vec<usize>> {
        if members.len() > 1 && !can_share(self.mf, self.ops, members) {
            return None;
        }
        let before = self.collect_slot_edges(t, members)?;
        topo_order(members, &before)
    }

    // TRLC-LINKS: REQ-TC-053
    /// Candidate issue times for operation `o` bounded by already-scheduled neighbours.
    fn op_window(&self, t: &[Option<i32>], o: usize) -> Vec<i32> {
        let est = self
            .edges
            .iter()
            .filter(|e| e.to == o && e.from != o)
            .filter_map(|e| t[e.from].map(|tf| tf + e.lat - e.dist * self.ii))
            .max();
        let lst = self
            .edges
            .iter()
            .filter(|e| e.from == o && e.to != o)
            .filter_map(|e| t[e.to].map(|tt| tt - e.lat + e.dist * self.ii))
            .min();
        match (est, lst) {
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
        if self.fres.spans.is_empty() {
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
        let Some(dgs) = self.fres.dead.get(o) else {
            return;
        };
        for &(sg, w, r, dist) in &self.fres.spans {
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
        for &(g, w, r, dist) in &self.fres.spans {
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
    fn slot_kind(&self, t: &[Option<i32>], c: i32) -> (bool, bool) {
        let ms = self.slot_members(t, c);
        let fmul = ms.iter().any(|m| is_fmul(&self.ops[*m].mi));
        let fixed = !fmul && ms.iter().any(|m| reads_fixed(&self.ops[*m].mi));
        (fmul, fixed)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-095
    /// With `t` placing an operation at `c`: a float multiply in the kernel instruction
    /// before a fixed-point computation, at `c` or next to it (cyclically: the last kernel
    /// instruction precedes the first), on a target where that stalls (the ADSP-2146x, PGR
    /// 4-118; `dk_noise`: one stall a pass from `env * dec` in the last instruction before
    /// the first `LSHIFT`); or [`Self::mul_fresh_hazard`].
    fn fmul_fixed_hazard(&self, t: &[Option<i32>], c: i32) -> bool {
        if self.mul_fresh_hazard(t, c) {
            return true;
        }
        if !fmul_fixed_stalls() {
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
    fn mul_fresh_hazard(&self, t: &[Option<i32>], c: i32) -> bool {
        if !mul_fresh_stalls() {
            return false;
        }
        let bundle = |c: i32| {
            let parts: Vec<MI> = self
                .slot_members(t, c)
                .into_iter()
                .map(|m| self.ops[m].mi.clone())
                .collect();
            MI::Multi(parts)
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
        let comp = mul_fresh_stalls() && matches!(self.ops[o].mi, MI::Comp(..));
        self.calm && (is_fmul(&self.ops[o].mi) || comp)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-623
    /// With `t` placing `o` at `c`: a legal instruction there and no flag conflict.
    fn legal_at(&self, t: &[Option<i32>], (o, c): (usize, i32)) -> bool {
        let members = self.slot_members(t, c);
        self.slot_order(t, &members).is_some()
            && self.flag_conflicts(t, o, c).is_empty()
            && self.px_room(t, (o, c))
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
        let mine: Vec<_> = self.fres.spans.iter().filter(px).collect();
        let mine: Vec<_> = mine
            .into_iter()
            .filter(|s| s.1 == o && t[s.2].is_none())
            .collect();
        if mine.is_empty() {
            return true;
        }
        let readers: BTreeSet<usize> = mine.iter().map(|s| s.2).collect();
        let feeders: BTreeSet<usize> = self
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
            k != o && t[k].is_some_and(near) && self.fres.dead[k].iter().any(writes)
        };
        need < self.ii && !(0..self.ops.len()).any(taken)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-095
    /// The first of `cands` where `fits` holds for `o`, preferring, when `o` is
    /// [`Self::stall_prone`], one without a float-multiply-to-fixed stall next to it (one pass
    /// over the candidates).
    fn pick_calm(
        &self,
        t: &mut [Option<i32>],
        (o, cands): (usize, &[i32]),
        fits: &dyn Fn(&[Option<i32>], i32) -> bool,
    ) -> Option<i32> {
        let prone = self.stall_prone(o);
        let saved = t[o];
        let mut first = None;
        for &c in cands {
            t[o] = Some(c);
            if !fits(t, c) {
                continue;
            }
            if !prone || !self.fmul_fixed_hazard(t, c) {
                t[o] = saved;
                return Some(c);
            }
            first = first.or(Some(c));
        }
        t[o] = saved;
        first
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-623
    /// Tries to place operation `o` into the first legal slot of its window without eviction,
    /// preferring one without a float-multiply-to-fixed stall ([`Self::fmul_fixed_hazard`]).
    fn try_place_greedy(&self, t: &mut [Option<i32>], o: usize) -> bool {
        let window = self.op_window(t, o);
        let c = self.pick_calm(t, (o, &window), &|tt, c| self.legal_at(tt, (o, c)));
        t[o] = c;
        c.is_some()
    }

    // TRLC-LINKS: REQ-TC-053
    /// Iterative modulo scheduling for one II: the time of each operation, or `None`.
    fn schedule(&self) -> Option<Vec<i32>> {
        let n = self.ops.len();
        if !recurrences_fit(n, self.edges, self.ii) {
            return None;
        }
        // For independent conversion chains, scheduling every load first
        // keeps an entire frame live across FLOAT and RND. Try finishing
        // each chain first, filling its free move slots with later loads.
        let float =
            |op: &&Op| matches!(op.mi, MI::Comp(None, Comp::Op1(crate::mir::Op1::Float, ..)));
        let chains = self.ops.iter().filter(float).count() >= 2;
        let in_order = || self.place_all(0..n);
        if let Some(t) = chains.then(in_order).flatten() {
            return Some(t);
        }
        let prio = compute_prio(n, self.edges);
        self.place_all(prio.iter().copied())
            .or_else(|| self.ims(&prio))
            .or_else(|| self.compute_first(prio))
    }

    // TRLC-LINKS: REQ-TC-053
    /// The times when each of `order` takes the first legal slot of its window, if all fit.
    fn place_all(&self, mut order: impl Iterator<Item = usize>) -> Option<Vec<i32>> {
        let mut t: Vec<Option<i32>> = vec![None; self.ops.len()];
        order
            .all(|o| self.try_place_greedy(&mut t, o))
            .then(|| normalize_times(&t))
    }

    // TRLC-LINKS: REQ-TC-053
    /// A sample load placed too early can keep a carried multiply
    /// from sharing the ALU slot. Try placing the recurrence first.
    fn compute_first(&self, mut order: Vec<usize>) -> Option<Vec<i32>> {
        if self.ii > 3 || self.ops.len() > 8 || !crate::target::five_stage() {
            return None;
        }
        order.sort_by_key(|&i| self.ops[i].mem.is_some());
        self.place_all(order.into_iter())
    }

    // TRLC-LINKS: REQ-TC-053
    /// Iterative modulo scheduling with eviction (Rau 1994, section 3): an operation that fits
    /// nowhere in its window is placed anyway and the operations it conflicts with (same
    /// instruction, or violated dependences) are unscheduled again, within a step budget.
    fn ims(&self, prio: &[usize]) -> Option<Vec<i32>> {
        let mut st = ImsState::new(self, prio);
        let mut budget = 10 * self.ops.len() + 20;
        while let Some(&o) = prio.iter().find(|o| st.t[**o].is_none()) {
            if budget == 0 || !st.place(o) {
                return None;
            }
            budget -= 1;
        }
        Some(normalize_times(&st.t))
    }
}

/// Mutable state of iterative modulo scheduling with eviction ([`SchedCtx::ims`]).
struct ImsState<'a> {
    cx: &'a SchedCtx<'a>,
    t: Vec<Option<i32>>,
    last: Vec<Option<i32>>,
    rank: Vec<usize>,
}

impl<'a> ImsState<'a> {
    // TRLC-LINKS: REQ-TC-053
    fn new(cx: &'a SchedCtx<'a>, prio: &[usize]) -> Self {
        let n = cx.ops.len();
        let mut rank = vec![0; n];
        for (k, o) in prio.iter().enumerate() {
            rank[*o] = k;
        }
        Self {
            cx,
            t: vec![None; n],
            last: vec![None; n],
            rank,
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// Earliest start time of `o` given its scheduled predecessors (0 if none).
    fn est(&self, o: usize) -> i32 {
        self.cx
            .edges
            .iter()
            .filter(|e| e.to == o && e.from != o)
            .filter_map(|e| self.t[e.from].map(|tf| tf + e.lat - e.dist * self.cx.ii))
            .max()
            .unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-053
    /// Whether placing `o` at `c` satisfies all scheduled successors in `t`.
    fn succ_ok(&self, t: &[Option<i32>], (o, c): (usize, i32)) -> bool {
        self.cx
            .edges
            .iter()
            .filter(|e| e.from == o && e.to != o)
            .all(|e| t[e.to].is_none_or(|tt| tt >= c + e.lat - e.dist * self.cx.ii))
    }

    // TRLC-LINKS: REQ-TC-623
    /// Latest start time of `o` given its scheduled successors, if any.
    fn lst(&self, o: usize) -> Option<i32> {
        self.cx
            .edges
            .iter()
            .filter(|e| e.from == o && e.to != o)
            .filter_map(|e| self.t[e.to].map(|tt| tt - e.lat + e.dist * self.cx.ii))
            .min()
    }

    // TRLC-LINKS: REQ-TC-623
    /// Whether `o` has any scheduled same-iteration (distance 0) predecessor.
    fn has_same_iter_pred(&self, o: usize) -> bool {
        self.cx
            .edges
            .iter()
            .filter(|e| e.to == o && e.dist == 0)
            .any(|e| e.from != o && self.t[e.from].is_some())
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-623
    /// First conflict-free cycle in `est..est + ii` for operation `o`, if any. When `o` has
    /// no same-iteration scheduled predecessor and has a scheduled successor (e.g. a load
    /// feeding a late compute), scans downward from `lst` to keep its live range short.
    fn find_slot(&self, o: usize, est: i32) -> Option<i32> {
        let hi = est + self.cx.ii - 1;
        let cands: Vec<i32> = match self.lst(o) {
            Some(lst) if !self.has_same_iter_pred(o) && lst >= est => {
                (est..=lst.min(hi)).rev().collect()
            }
            _ => (est..=hi).collect(),
        };
        let mut tt = self.t.clone();
        let fits =
            |tt: &[Option<i32>], c: i32| self.succ_ok(tt, (o, c)) && self.cx.legal_at(tt, (o, c));
        self.cx.pick_calm(&mut tt, (o, &cands), &fits)
    }

    // TRLC-LINKS: REQ-TC-053
    /// Chooses a cycle for `o`: conflict-free if available, else advancing past `last[o]`.
    fn pick_time(&self, o: usize) -> i32 {
        let est = self.est(o);
        self.find_slot(o, est).unwrap_or(match self.last[o] {
            Some(p) if p >= est => p + 1,
            _ => est,
        })
    }

    // TRLC-LINKS: REQ-TC-053
    /// Unschedules neighbours of `o` whose dependence edge `e` is violated at time `c`.
    fn evict_edge(&mut self, e: &Edge, (o, c): (usize, i32)) {
        let delta = e.lat - e.dist * self.cx.ii;
        if e.from == o && e.to != o && self.t[e.to].is_some_and(|tt| tt < c + delta) {
            self.t[e.to] = None;
        }
        if e.to == o && e.from != o && self.t[e.from].is_some_and(|tf| c < tf + delta) {
            self.t[e.from] = None;
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// Unschedules the lowest-priority slot-mates of `o` at cycle `c` until the slot fits.
    fn evict_slot_conflicts(&mut self, o: usize, c: i32) -> bool {
        loop {
            let ms = self.cx.slot_members(&self.t, c);
            if self.cx.slot_order(&self.t, &ms).is_some() {
                return true;
            }
            let Some(v) = ms
                .into_iter()
                .filter(|m| *m != o)
                .max_by_key(|m| self.rank[*m])
            else {
                return false;
            };
            self.t[v] = None;
        }
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-623
    /// Places `o` and evicts any conflicting neighbours, flag-span violators, or slot-mates.
    fn place(&mut self, o: usize) -> bool {
        let c = self.pick_time(o);
        self.t[o] = Some(c);
        self.last[o] = Some(c);
        for e in self.cx.edges {
            self.evict_edge(e, (o, c));
        }
        for v in self.cx.flag_conflicts(&self.t, o, c) {
            if v != o {
                self.t[v] = None;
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
    let empty = FlagRes::default();
    SchedCtx {
        mf,
        ops,
        edges,
        fres: &empty,
        ii,
        calm: false,
    }
    .slot_order(t, members)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-095
/// Whether [`schedule`] tries the float-multiply-to-fixed preference for `ops`: the target
/// stalls there, `ops` hold a float multiply and a fixed-point reader, and
/// `SHARC_CC_FMUL_CALM` is not `0`; or, with [`mul_fresh_stalls`], `ops` multiply (the
/// preference then also avoids fresh multiplier operands, [`SchedCtx::mul_fresh_hazard`]).
fn prefers_calm(ops: &[Op]) -> bool {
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
/// Schedules `(ops, edges, fres)` at initiation interval `ii`. Where a float multiply stalls
/// a following fixed-point computation (the ADSP-2146x), slots avoiding that stall are
/// preferred only while a schedule at `ii` still exists that way; otherwise the plain
/// schedule at `ii` is taken, so the preference never costs a kernel instruction
/// (`faust_string`: the preference alone found no schedule at II 16, only at 17). Bodies
/// without both a float multiply and a fixed-point reader are scheduled plainly;
/// `SHARC_CC_FMUL_CALM=0` turns the preference off.
fn schedule(
    mf: &MFunc,
    (ops, edges, fres): (&[Op], &[Edge], &FlagRes),
    ii: i32,
) -> Option<Vec<i32>> {
    let cx = |calm| SchedCtx {
        mf,
        ops,
        edges,
        fres,
        ii,
        calm,
    };
    prefers_calm(ops)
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
fn px_floor(fres: &FlagRes) -> i32 {
    let webs = |g: u8| {
        let writers = fres.spans.iter().filter(|s| s.0 == g).map(|s| s.1);
        writers.collect::<BTreeSet<usize>>().len() as i32
    };
    let most = super::pxweb::GROUPS.into_iter().map(webs).max();
    (2 * most.unwrap_or(0)).max(1)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-623
/// The shortest kernel below `limit` with at most `max_stages` stages: (II, times, stages).
/// No length below [`px_floor`] is tried.
pub(super) fn search_ii(
    mf: &MFunc,
    (ops, edges, fres): (&[Op], &[Edge], &FlagRes),
    (limit, max_stages): (i32, i32),
) -> Option<(i32, Vec<i32>, i32)> {
    (px_floor(fres)..limit).find_map(|ii| {
        let r = schedule(mf, (ops, edges, fres), ii);
        if std::env::var_os("SHARC_CC_DUMP").is_some() {
            eprintln!("  ii {}: {:?}", ii, r);
        }
        let t = grouped(mf, (ops, edges, fres), (ii, r?));
        let stages = t.iter().max().unwrap() / ii + 1;
        (stages <= max_stages).then_some((ii, t, stages))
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
    let path = compute_heights(ops.len(), edges).into_iter().max()? + 1;
    let half = |k: &Key| match k {
        Key::Px(..) => true,
        Key::R(r) => bundle::is_px(*r),
        Key::Flags(_) => false,
    };
    let px = |o: &&Op| o.defs.iter().chain(&o.uses).any(half);
    let moves = ops.iter().filter(px).count() as i32;
    let fits = |ii: i32| {
        let t = schedule(mf, (ops, edges, fres), ii)?;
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
fn grouped(
    mf: &MFunc,
    (ops, edges, fres): (&[Op], &[Edge], &FlagRes),
    (ii, t): (i32, Vec<i32>),
) -> Vec<i32> {
    let strict = STRICT_GROUPS.with(|g| g.get());
    if strict || !(0..ii).any(|c| split_pair(ops, &t, (ii, c))) {
        return t;
    }
    STRICT_GROUPS.with(|g| g.set(true));
    let s = schedule(mf, (ops, edges, fres), ii);
    STRICT_GROUPS.with(|g| g.set(false));
    s.unwrap_or(t)
}

// TRLC-LINKS: REQ-TC-424
/// Kernel instruction `c` of schedule `t` holds a multiplier/ALU pair that no allocation can
/// serve.
fn split_pair(ops: &[Op], t: &[i32], (ii, c): (i32, i32)) -> bool {
    let comps: Vec<&MI> = (0..ops.len())
        .filter(|m| t[*m].rem_euclid(ii) == c && bundle::packable_comp(&ops[*m].mi))
        .map(|m| &ops[m].mi)
        .collect();
    matches!(comps[..], [a, b] if !bundle::groups_possible(a, b))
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
