// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! The pairing half of [`super`]: operations, partners, adapters, dup values and transfers
//! (lane groups: `docs/faust.md`).

use super::super::deps::{BlockDag, FuncMem};
use super::super::match_lanes::Chain;
use super::{Adapter, BlockPlan, LanePair};
use crate::ir::*;
use crate::opt::Root;
use std::collections::{BTreeMap, BTreeSet};

/// Operation pairs one trial may grow.
const BUDGET: usize = 600;
/// Partner candidates tried per operation in the greedy pass, nearest first.
const MAX_CAND: usize = 96;

// TRLC-LINKS: REQ-TC-770
/// A planner knob from the environment (`SIR_LANEPLAN_<name>`), for measurements.
fn knob(name: &str, default: usize) -> usize {
    std::env::var(format!("SIR_LANEPLAN_{name}"))
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}
/// Largest difference of dependence depth between the two operations of a pair (a pair far
/// apart in depth keeps lane 0's operands live until lane 1 catches up).
const SLACK: usize = 12;
/// What a lane transfer costs a trial, in operations (one instruction, and it joins the
/// dependence chains of both lanes).
const XFER_WEIGHT: usize = 4;
/// What a lane-1 result read by an operation outside lane 1 costs a trial (one transfer; the
/// reader may still pair later, so it weighs less than an operand transfer).
const READBACK_WEIGHT: usize = 4;
/// Dup search depth.
const FUEL: usize = 64;

/// What an instruction is to the planner.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// A computation the backend issues as one ALU or multiplier operation.
    Compute,
    Load,
    Store,
    /// Constants, addresses and pointer arithmetic (folded into addressing).
    Addr,
    /// Never paired (calls, volatile accesses, vectors, accumulators).
    Other,
}

/// Lane bits of a value: lane 0 (PEx), lane 1 (PEy).
pub(crate) const L0: u8 = 1;
pub(crate) const L1: u8 = 2;

/// A state word: address root and constant offset.
type Word = (Root, i64);

/// The lane plan under construction.
#[derive(Clone)]
pub(crate) struct Plan {
    /// Partner of each paired instruction, and whether the instruction itself is lane 1.
    pub(crate) partner: Vec<Option<(usize, bool)>>,
    /// Adapter of each pair, at its lane-0 instruction.
    pub(crate) adapter: Vec<Adapter>,
    /// Instructions whose result is computed alike in both lanes.
    pub(crate) dup: Vec<bool>,
    /// Partner word of each paired state word, and whether the word itself is lane 1.
    pub(crate) words: BTreeMap<Word, (Word, bool)>,
    /// Operand pairs (lane 0, lane 1) that need a cross-lane transfer.
    pub(crate) made: BTreeSet<(Value, Value)>,
    /// Operand pairs of two loads that are not one SIMD access: each lane loads its own word
    /// (a masked load per lane, or a broadcast when both read the same value).
    pub(crate) loads: BTreeSet<(Value, Value)>,
}

impl Plan {
    // TRLC-LINKS: REQ-TC-770
    fn new(n: usize) -> Plan {
        Plan {
            partner: vec![None; n],
            adapter: vec![Adapter::Same; n],
            dup: vec![false; n],
            words: BTreeMap::new(),
            made: BTreeSet::new(),
            loads: BTreeSet::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// The instruction that stands for `k` in the merged block (lane 0 of its pair).
    pub(crate) fn rep(&self, k: usize) -> usize {
        match self.partner[k] {
            Some((p, true)) => p,
            _ => k,
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// The pairs (lane 0, lane 1).
    pub(crate) fn pairs(&self) -> Vec<(usize, usize)> {
        let lane0 = |(k, p): (usize, &Option<(usize, bool)>)| match p {
            Some((x, false)) => Some((k, *x)),
            _ => None,
        };
        self.partner.iter().enumerate().filter_map(lane0).collect()
    }

    // TRLC-LINKS: REQ-TC-770
    /// Pad multiplies of the plan.
    pub(crate) fn pads(&self) -> usize {
        self.pairs()
            .iter()
            .filter(|(a, _)| self.adapter[*a] == Adapter::Pad)
            .count()
    }
}

/// The planner's view of one block.
pub(crate) struct Planner<'a> {
    pub(crate) f: &'a Function,
    pub(crate) insts: &'a [Inst],
    pub(crate) dag: &'a BlockDag,
    pub(crate) kind: Vec<Kind>,
    /// Dependence depth of each instruction.
    pub(crate) level: Vec<usize>,
    /// Instructions of the block reading each value.
    pub(crate) users: BTreeMap<Value, Vec<usize>>,
    /// Block parameter -> the value the back edge passes for it (loop-carried).
    carried: BTreeMap<Value, Value>,
    /// State word of each constant-address load and store.
    word: Vec<Option<Word>>,
    /// Branch-arm group of each instruction (0: every pass); pairs stay inside a group.
    group: &'a [usize],
}

// TRLC-LINKS: REQ-TC-770
fn kind_of(f: &Function, i: &Inst) -> Kind {
    let scalar = |t: Option<Type>| t.is_some_and(|t| !matches!(t, Type::V2(_)) && t.words() == 1);
    match i.op {
        _ if i.flags.vol => Kind::Other,
        Opcode::Const | Opcode::Addr | Opcode::Stack | Opcode::PtrAdd => Kind::Addr,
        Opcode::Load if scalar(i.ty) => Kind::Load,
        Opcode::Store if scalar(Some(f.ty(i.args[1]))) => Kind::Store,
        Opcode::Add
        | Opcode::Sub
        | Opcode::Mul
        | Opcode::Neg
        | Opcode::Abs
        | Opcode::Min
        | Opcode::Max
        | Opcode::And
        | Opcode::Or
        | Opcode::Xor
        | Opcode::Not
        | Opcode::Shl
        | Opcode::Shr
        | Opcode::Cmp
        | Opcode::Select
        | Opcode::Conv
        | Opcode::Clip
        | Opcode::Copysign
        | Opcode::Scalb
            if scalar(i.ty) =>
        {
            Kind::Compute
        }
        _ => Kind::Other,
    }
}

// TRLC-LINKS: REQ-TC-770
fn levels(dag: &BlockDag) -> Vec<usize> {
    let mut level = vec![0usize; dag.n];
    for k in 0..dag.n {
        for &s in &dag.succ[k] {
            level[s] = level[s].max(level[k] + 1);
        }
    }
    level
}

// TRLC-LINKS: REQ-TC-770
/// Block parameters of `bi` and the values the loop's back edge (an edge into `bi` from a
/// block that `bi` reaches) passes for them.
fn carried_of(f: &Function, bi: usize) -> BTreeMap<Value, Value> {
    let back = (0..f.blocks.len())
        .filter(|&b| b == bi || super::reaches(f, bi, b))
        .flat_map(|b| super::succs(&f.blocks[b].term).filter(|t| t.block.0 as usize == bi))
        .next();
    let Some(t) = back else {
        return BTreeMap::new();
    };
    let params = &f.blocks[bi].params;
    params.iter().copied().zip(t.args.iter().copied()).collect()
}

impl<'a> Planner<'a> {
    // TRLC-LINKS: REQ-TC-770
    pub(crate) fn new(
        (f, bi): (&'a Function, usize),
        (dag, mem): (&'a BlockDag, &FuncMem),
        group: &'a [usize],
    ) -> Self {
        let insts = &f.blocks[bi].insts;
        let mut users: BTreeMap<Value, Vec<usize>> = BTreeMap::new();
        for (k, i) in insts.iter().enumerate() {
            for a in &i.args {
                users.entry(*a).or_default().push(k);
            }
        }
        let word = insts
            .iter()
            .map(|i| {
                let k = mem.facts.key_of(*i.args.first()?);
                // A word: an address at a constant offset from a base the loop does not
                // change (defined before the loop, not a loop-carried parameter).
                let state = match &k.0 {
                    Root::Val(v) => {
                        !dag.def_pos.contains_key(v) && !f.blocks[bi].params.contains(v)
                    }
                    Root::Sym(_) => true,
                };
                (matches!(i.op, Opcode::Load | Opcode::Store) && state).then_some(k)
            })
            .collect();
        Planner {
            f,
            insts,
            dag,
            kind: insts.iter().map(|i| kind_of(f, i)).collect(),
            level: levels(dag),
            users,
            carried: carried_of(f, bi),
            word,
            group,
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// The instruction of the block defining `v` (none for an invariant or a parameter).
    pub(crate) fn def(&self, v: Value) -> Option<usize> {
        self.dag.def_pos.get(&v).copied()
    }

    // TRLC-LINKS: REQ-TC-770
    /// Whether `v` has the same value on every pass of the loop body: defined outside it, or
    /// by a constant or address computation of invariant inputs.
    pub(crate) fn invariant(&self, v: Value) -> bool {
        match self.def(v) {
            None => !self.carried.contains_key(&v),
            Some(d) => {
                self.kind[d] == Kind::Addr && self.insts[d].args.iter().all(|a| self.invariant(*a))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// Whether `x` and `y` may be one SIMD operation, and how.
    fn fits(&self, x: usize, y: usize) -> Option<Adapter> {
        if !self.alike(x, y) {
            return None;
        }
        if self.insts[x].op == self.insts[y].op {
            return Some(Adapter::Same);
        }
        self.add_sub(x, y)
    }

    // TRLC-LINKS: REQ-TC-770
    /// Whether `x` and `y` are pairable instructions of one kind, group, type and form.
    fn alike(&self, x: usize, y: usize) -> bool {
        let (a, b) = (&self.insts[x], &self.insts[y]);
        let k = self.kind[x];
        let same_place = k == self.kind[y] && self.group[x] == self.group[y];
        let same_form = a.ty == b.ty && a.flags == b.flags && a.imm == b.imm;
        let stored = |i: &Inst| (k == Kind::Store).then(|| self.f.ty(i.args[1]));
        let pairable = matches!(k, Kind::Compute | Kind::Load | Kind::Store);
        if !(same_place && pairable) {
            return false;
        }
        same_form && stored(a) == stored(b)
    }

    // TRLC-LINKS: REQ-TC-770
    /// The adapter of a float add against a float subtract ([`Adapter`]).
    fn add_sub(&self, x: usize, y: usize) -> Option<Adapter> {
        let sub = match (self.insts[x].op, self.insts[y].op) {
            (Opcode::Sub, Opcode::Add) => x,
            (Opcode::Add, Opcode::Sub) => y,
            _ => return None,
        };
        if self.insts[sub].ty != Some(Type::F32) {
            return None;
        }
        if self.folds_sign(sub) {
            Some(Adapter::SignFold)
        } else {
            super::pads_on().then_some(Adapter::Pad)
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// Whether `sub` is `a - c*s` with one use of the product and `c` invariant.
    fn folds_sign(&self, sub: usize) -> bool {
        let m = self.insts[sub].args[1];
        self.def(m).is_some_and(|d| {
            let i = &self.insts[d];
            i.op == Opcode::Mul
                && self.users.get(&m).is_some_and(|u| u.len() == 1)
                && i.args.iter().any(|a| self.invariant(*a))
        })
    }

    // TRLC-LINKS: REQ-TC-770
    /// Whether the words of `x` and `y` can be partners (the layout follows the plan).
    fn words_fit(&self, st: &Plan, x: usize, y: usize) -> bool {
        let (wa, wb) = (&self.word[x], &self.word[y]);
        match (wa, wb) {
            (Some(a), Some(b)) if a == b => false,
            (Some(a), Some(b)) => {
                st.words.get(a).is_none_or(|w| *w == (b.clone(), false))
                    && st.words.get(b).is_none_or(|w| *w == (a.clone(), true))
            }
            _ => true,
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// Whether `v`, read at instruction `at`, can be the same in both lanes for free:
    /// invariant (a lane-pair constant), a dup result, a load of a word nobody pairs
    /// (a broadcast), or an unpaired computation of such values.
    fn can_dup(&self, st: &Plan, v: Value, fuel: &mut usize) -> bool {
        if self.invariant(v) {
            return true;
        }
        if let Some(n) = self.carried.get(&v) {
            return self.def(*n).is_some_and(|d| st.dup[d]);
        }
        match self.def(v) {
            Some(d) if st.dup[d] => true,
            Some(d) => self.can_dup_def(st, d, fuel),
            None => false,
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// [`Planner::can_dup`] of the value instruction `d` defines (not yet a dup).
    fn can_dup_def(&self, st: &Plan, d: usize, fuel: &mut usize) -> bool {
        if st.partner[d].is_some() || *fuel == 0 || self.kind[d] == Kind::Other {
            return false;
        }
        *fuel -= 1;
        match (self.kind[d], &self.word[d]) {
            (Kind::Load, Some(w)) => !st.words.contains_key(w),
            (Kind::Load, None) => false,
            _ => self.insts[d]
                .args
                .iter()
                .all(|a| self.can_dup(st, *a, fuel)),
        }
    }

    // TRLC-LINKS: REQ-TC-770
    fn mark_dup(&self, st: &mut Plan, v: Value) {
        let Some(d) = self
            .def(v)
            .filter(|&d| !st.dup[d] && st.partner[d].is_none())
        else {
            return;
        };
        st.dup[d] = true;
        for a in &self.insts[d].args {
            self.mark_dup(st, *a);
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// How well `u` (lane 0) and `v` (lane 1) pair as one operand: 2 the same value or
    /// partner-able definitions, 1 two invariants, 0 a transfer.
    fn fit(&self, u: Value, v: Value) -> usize {
        if u == v {
            return 2;
        }
        match (self.def(u), self.def(v)) {
            (Some(a), Some(b)) => 2 * usize::from(self.fits(a, b).is_some()),
            _ => usize::from(self.invariant(u) && self.invariant(v)),
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// Operand pairs of the pair `x`, `y` (values only: addresses of loads and stores are
    /// the word pairing's business), commuted where that fits better.
    fn operand_pairs(&self, x: usize, y: usize) -> Vec<(Value, Value)> {
        let (a, b) = (&self.insts[x], &self.insts[y]);
        match self.kind[x] {
            Kind::Load => return Vec::new(),
            Kind::Store => return vec![(a.args[1], b.args[1])],
            _ => {}
        }
        let commutes = |i: &Inst| {
            matches!(
                i.op,
                Opcode::Add
                    | Opcode::Mul
                    | Opcode::Min
                    | Opcode::Max
                    | Opcode::And
                    | Opcode::Or
                    | Opcode::Xor
            )
        };
        if a.args.len() == 2 && commutes(a) && commutes(b) {
            let straight = self.fit(a.args[0], b.args[0]) + self.fit(a.args[1], b.args[1]);
            let swapped = self.fit(a.args[0], b.args[1]) + self.fit(a.args[1], b.args[0]);
            if swapped > straight {
                return vec![(a.args[0], b.args[1]), (a.args[1], b.args[0])];
            }
        }
        a.args.iter().copied().zip(b.args.iter().copied()).collect()
    }

    // TRLC-LINKS: REQ-TC-770
    /// Makes `u`, `v` one operand pair: pairs their definitions, uses a lane-pair constant
    /// for two invariants, a dup value for one value, or books a transfer.
    fn pair_val(&self, st: &mut Plan, (u, v): (Value, Value), grown: &mut Grown) {
        let paired = if u == v {
            self.pair_same(st, u)
        } else {
            self.pair_two(st, (u, v), grown)
        };
        if !paired {
            st.made.insert((u, v));
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// One value read in both lanes: a dup value if it can be, else a transfer (false).
    fn pair_same(&self, st: &mut Plan, u: Value) -> bool {
        let dup = self.can_dup(st, u, &mut FUEL.clone());
        if dup {
            self.mark_dup(st, u);
        }
        dup
    }

    // TRLC-LINKS: REQ-TC-770
    /// Two values: whether they pair without a transfer.
    fn pair_two(&self, st: &mut Plan, (u, v): (Value, Value), grown: &mut Grown) -> bool {
        match (self.def(u), self.def(v)) {
            (Some(du), Some(dv)) => {
                self.grow(st, (du, dv), grown) || self.lane_loads(st, (du, dv), (u, v))
            }
            _ if self.invariant(u) && self.invariant(v) => true,
            _ => match (self.carried.get(&u), self.carried.get(&v)) {
                (Some(nu), Some(nv)) => self.pair_carried(st, (*nu, *nv), grown),
                _ => false,
            },
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// Two loads that could not pair as one access still give the operand pair without a
    /// transfer: each lane loads its own word (one move more than a pair, no transfer).
    fn lane_loads(&self, st: &mut Plan, (du, dv): (usize, usize), uv: (Value, Value)) -> bool {
        let loads = self.kind[du] == Kind::Load && self.kind[dv] == Kind::Load;
        let free = |d: usize| st.partner[d].is_none() && !st.dup[d];
        if loads && free(du) && free(dv) {
            st.loads.insert(uv);
        }
        loads && free(du) && free(dv)
    }

    // TRLC-LINKS: REQ-TC-770
    /// Two loop-carried values pair for free when the values the back edge passes pair.
    fn pair_carried(&self, st: &mut Plan, (nu, nv): (Value, Value), grown: &mut Grown) -> bool {
        match (self.def(nu), self.def(nv)) {
            (Some(du), Some(dv)) => self.grow(st, (du, dv), grown),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// Whether `x` (lane 0) and `y` (lane 1) may be paired in `st` now.
    fn may_pair(&self, st: &Plan, (x, y): (usize, usize)) -> Option<Adapter> {
        let free = |k: usize| st.partner[k].is_none() && !st.dup[k];
        if x == y || !free(x) || !free(y) {
            return None;
        }
        let ad = self.fits(x, y)?;
        let near = self.level[x].abs_diff(self.level[y]) <= knob("SLACK", SLACK);
        (near && self.dag.independent(x, y) && self.words_fit(st, x, y)).then_some(ad)
    }

    // TRLC-LINKS: REQ-TC-770
    /// Pairs `x` with `y` and, through their operands, the operations below them.
    pub(crate) fn grow(&self, st: &mut Plan, (x, y): (usize, usize), grown: &mut Grown) -> bool {
        if let Some((p, lane1)) = st.partner[x] {
            return p == y && !lane1;
        }
        if grown.budget == 0 {
            return false;
        }
        let Some(ad) = self.may_pair(st, (x, y)) else {
            return false;
        };
        grown.budget -= 1;
        st.partner[x] = Some((y, false));
        st.partner[y] = Some((x, true));
        st.adapter[x] = ad;
        if let (Some(a), Some(b)) = (&self.word[x], &self.word[y]) {
            st.words.insert(a.clone(), (b.clone(), false));
            st.words.insert(b.clone(), (a.clone(), true));
        }
        grown.new.push((x, y));
        for uv in self.operand_pairs(x, y) {
            self.pair_val(st, uv, grown);
        }
        true
    }

    // TRLC-LINKS: REQ-TC-770
    /// The plan of the block: the matched chains first (largest first), then every
    /// remaining operation from the last one up takes its best partner.
    pub(crate) fn plan(&self, chains: &[Chain]) -> Plan {
        let mut st = Plan::new(self.insts.len());
        for ch in chains {
            if let Some(t) = self.try_chain(&st, ch) {
                st = t;
            }
        }
        for _ in 0..knob("PASSES", 1) {
            st = self.greedy(st);
        }
        if let Some(ab) = why_pair() {
            self.why(&st, ab);
        }
        st
    }

    // TRLC-LINKS: REQ-TC-770
    /// One greedy pass: every unpaired operation from the last one up takes its best partner.
    fn greedy(&self, mut st: Plan) -> Plan {
        for x in (0..self.insts.len()).rev() {
            let best = self
                .pairable(&st, x)
                .then(|| self.best_partner(&st, x))
                .flatten();
            if let Some(t) = best {
                st = t;
            }
        }
        st
    }

    // TRLC-LINKS: REQ-TC-770
    fn pairable(&self, st: &Plan, x: usize) -> bool {
        st.partner[x].is_none()
            && !st.dup[x]
            && matches!(self.kind[x], Kind::Compute | Kind::Load | Kind::Store)
    }

    // TRLC-LINKS: REQ-TC-770
    /// `st` with the chain `ch` grown from its roots, if that gains.
    fn try_chain(&self, st: &Plan, ch: &Chain) -> Option<Plan> {
        let mut t = st.clone();
        let mut grown = Grown::new();
        for &(a, b) in ch.pairs.iter().rev() {
            if t.partner[a].is_none() && t.partner[b].is_none() {
                self.grow(&mut t, (a, b), &mut grown);
            }
        }
        let gain = self.gain(st, &t, &grown);
        let ok = gain >= 1 && self.acyclic(&t);
        if std::env::var_os("SIR_LANEPLAN_DBG").is_some() {
            eprintln!(
                "laneplan-dbg chain {} pairs (root {:?}): grew {}, xfers {}, gain {gain}, ok {ok}",
                ch.pairs.len(),
                ch.pairs.last(),
                grown.new.len(),
                t.made.len() - st.made.len(),
            );
        }
        ok.then_some(t)
    }

    // TRLC-LINKS: REQ-TC-770
    /// Operations saved by going from `st` to `t` net of transfers and pads.
    fn gain(&self, st: &Plan, t: &Plan, grown: &Grown) -> isize {
        let xfers = t.made.len() - st.made.len();
        let backs = self.readbacks(t).saturating_sub(self.readbacks(st));
        let pads = t.pads() - st.pads() + t.loads.len() - st.loads.len();
        // (a gather or scatter saves no move: it pays only through the transfers it avoids)
        let split = grown.new.iter().filter(|(a, _)| self.is_split(*a)).count();
        let cost = xfers * knob("XW", XFER_WEIGHT) + backs * knob("RW", READBACK_WEIGHT);
        grown.new.len() as isize - (cost + pads + split) as isize
    }

    // TRLC-LINKS: REQ-TC-770
    /// Whether the pair at lane-0 instruction `a` stays one access per lane (a gather or
    /// scatter through computed addresses).
    pub(crate) fn is_split(&self, a: usize) -> bool {
        matches!(self.kind[a], Kind::Load | Kind::Store) && self.word[a].is_none()
    }

    // TRLC-LINKS: REQ-TC-770
    /// The lanes each instruction of `st` leaves its result in ([`L0`], [`L1`]): a pair its
    /// lane, a dup value and an unpaired load both (memory is the same for both PEs), an
    /// unpaired operation PEy when every value it reads is in lane 1 and one only there (a
    /// PEy-solo chain), else PEx.
    pub(crate) fn lanes(&self, st: &Plan) -> Vec<u8> {
        let mut l = vec![L0; self.insts.len()];
        for k in 0..self.insts.len() {
            l[k] = match st.partner[k] {
                Some((_, true)) => L1,
                Some((_, false)) => L0,
                None if st.dup[k] || self.kind[k] == Kind::Load => L0 | L1,
                None => self.solo_lane(k, &l),
            };
        }
        l
    }

    // TRLC-LINKS: REQ-TC-770
    fn solo_lane(&self, k: usize, l: &[u8]) -> u8 {
        let ins: Vec<u8> = self.insts[k]
            .args
            .iter()
            .filter_map(|a| self.def(*a))
            .filter(|&d| self.kind[d] != Kind::Addr)
            .map(|d| l[d])
            .collect();
        let pey = ins.iter().all(|b| b & L1 != 0) && ins.contains(&L1);
        if pey {
            L1
        } else {
            L0
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// Values only in lane 1 that an unpaired PEx operation reads: one read-back each.
    pub(crate) fn readbacks(&self, st: &Plan) -> usize {
        let l = self.lanes(st);
        let reads_back = |d: usize| {
            let Some(v) = self.insts[d].result else {
                return false;
            };
            let users = self.users.get(&v).map_or(&[][..], |u| &u[..]);
            users
                .iter()
                .any(|&u| st.partner[u].is_none() && l[u] & L0 != 0)
        };
        (0..self.insts.len())
            .filter(|&d| l[d] == L1 && reads_back(d))
            .count()
    }

    // TRLC-LINKS: REQ-TC-770
    /// The best pairing of `x` with an earlier operation, by operations saved.
    fn best_partner(&self, st: &Plan, x: usize) -> Option<Plan> {
        let cands = (0..x)
            .rev()
            .filter(|&y| self.pairable(st, y) && self.fits(y, x).is_some())
            .take(knob("CAND", MAX_CAND));
        let mut best: Option<(isize, Plan)> = None;
        let trials = cands.flat_map(|y| [(y, x), (x, y)]);
        for (gain, t) in trials.filter_map(|ab| self.trial(st, ab)) {
            if best.as_ref().is_none_or(|b| gain > b.0) && self.acyclic(&t) {
                best = Some((gain, t));
            }
        }
        best.map(|b| b.1)
    }

    // TRLC-LINKS: REQ-TC-770
    /// `st` with `a` (lane 0) and `b` (lane 1) grown, and its gain, if it gains.
    fn trial(&self, st: &Plan, ab: (usize, usize)) -> Option<(isize, Plan)> {
        let (mut t, mut grown) = (st.clone(), Grown::new());
        if !self.grow(&mut t, ab, &mut grown) {
            return None;
        }
        let gain = self.gain(st, &t, &grown);
        (gain >= 1).then_some((gain, t))
    }

    // TRLC-LINKS: REQ-TC-770
    /// Whether the block with every pair merged into one operation is still a DAG.
    pub(crate) fn acyclic(&self, st: &Plan) -> bool {
        let n = self.insts.len();
        let mut indeg = vec![0usize; n];
        let mut succ = vec![Vec::new(); n];
        let edges = (0..n).flat_map(|k| self.dag.succ[k].iter().map(move |&s| (k, s)));
        let merged = edges.map(|(k, s)| (st.rep(k), st.rep(s)));
        for (a, b) in merged.filter(|(a, b)| a != b) {
            succ[a].push(b);
            indeg[b] += 1;
        }
        let reps = (0..n).filter(|&k| st.rep(k) == k).count();
        let mut work: Vec<usize> = (0..n)
            .filter(|&k| st.rep(k) == k && indeg[k] == 0)
            .collect();
        let mut seen = 0;
        while let Some(r) = work.pop() {
            seen += 1;
            for &s in &succ[r] {
                indeg[s] -= 1;
                work.extend((indeg[s] == 0).then_some(s));
            }
        }
        seen == reps
    }

    // TRLC-LINKS: REQ-TC-770
    /// Prints why `a`, `b` do not pair in `st` (debugging).
    fn why(&self, st: &Plan, (a, b): (usize, usize)) {
        let mut t = st.clone();
        let mut g = Grown::new();
        let ok = self.grow(&mut t, (a, b), &mut g);
        eprintln!(
            "why {a},{b}: may {:?} fits {:?} lv {}/{} indep {} words {} grow {ok} new {:?} made {:?} gain {} acyclic {}",
            self.may_pair(st, (a, b)), self.fits(a, b), self.level[a], self.level[b],
            self.dag.independent(a, b), self.words_fit(st, a, b), g.new,
            t.made.difference(&st.made).collect::<Vec<_>>(), self.gain(st, &t, &g), self.acyclic(&t)
        );
        eprintln!(
            "   readbacks {} loads {:?} split {}",
            self.readbacks(&t),
            t.loads,
            g.new.iter().filter(|(a, _)| self.is_split(*a)).count()
        );
    }

    // TRLC-LINKS: REQ-TC-770
    /// Prints every instruction with its role (debugging, `SIR_LANEPLAN_SOLO=1`).
    pub(crate) fn dump_solo(&self, st: &Plan) {
        let at = |v: &Value| match self.def(*v) {
            Some(d) => format!("{d}:{}", crate::text::inst_str(&self.insts[d])),
            None if self.carried.contains_key(v) => format!("carried {v:?}"),
            None => format!("inv {v:?}"),
        };
        for (u, v) in &st.made {
            eprintln!("  xfer {} || {}", at(u), at(v));
        }
        for (k, i) in self.insts.iter().enumerate() {
            let role = match st.partner[k] {
                Some((p, l1)) => format!("{} {p}", if l1 { "L1" } else { "L0" }),
                None if st.dup[k] => "dup".to_string(),
                None if self.kind[k] == Kind::Compute => "SOLO".to_string(),
                None => "-".to_string(),
            };
            eprintln!(
                "  {k} g{} lv{} {role}: {}",
                self.group[k],
                self.level[k],
                crate::text::inst_str(i)
            );
        }
    }

    // TRLC-LINKS: REQ-TC-770
    /// The plan in the exported form ([`BlockPlan`]).
    pub(crate) fn export(&self, st: &Plan) -> BlockPlan {
        let pairs = st
            .pairs()
            .into_iter()
            .map(|(a, b)| LanePair {
                lane0: self.insts[a].result,
                lane1: self.insts[b].result,
                at: (a, b),
                op: self.insts[a].op,
                adapter: st.adapter[a],
            })
            .collect();
        let dup = (0..self.insts.len())
            .filter(|&k| st.dup[k])
            .filter_map(|k| self.insts[k].result)
            .collect();
        BlockPlan {
            func: self.f.name.clone(),
            block: 0,
            pairs,
            dup,
            words: self.word_pairs(st),
        }
    }

    // TRLC-LINKS: REQ-TC-770
    fn word_pairs(&self, st: &Plan) -> Vec<(u32, i64, i64)> {
        let params = self.f.params();
        st.words
            .iter()
            .filter(|(_, (_, lane1))| !lane1)
            .filter_map(|((ra, oa), ((rb, ob), _))| match ra {
                Root::Val(v) if ra == rb => {
                    Some((params.iter().position(|p| p == v)? as u32, *oa, *ob))
                }
                Root::Val(_) => None,
                Root::Sym(_) => None,
            })
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-770
/// The pair `SIR_LANEPLAN_WHY=a,b` asks about (debugging).
fn why_pair() -> Option<(usize, usize)> {
    let v = std::env::var("SIR_LANEPLAN_WHY").ok()?;
    let (a, b) = v.split_once(',')?;
    Some((a.parse().ok()?, b.parse().ok()?))
}

/// What one trial grew.
pub(crate) struct Grown {
    budget: usize,
    pub(crate) new: Vec<(usize, usize)>,
}

impl Grown {
    // TRLC-LINKS: REQ-TC-770
    fn new() -> Grown {
        Grown {
            budget: BUDGET,
            new: Vec::new(),
        }
    }
}
