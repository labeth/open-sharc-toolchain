// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Frozen values: the hot value of a select or conversion whose condition is a *level*
//! (docs/design/clocking.md section 4.14, REQ-TC-867).
//!
//! A level condition holds for many iterations in a row, so assuming it false makes the
//! guard fire all that time. Instead the integer of the condition is *frozen*: computed
//! where the coefficient words are (before the loop and after every exact iteration) from
//! the mode words as they are there and from a *guess* of every float compare in it, and
//! carried as a word. The hot path reads the word; the guard gets one *flip test* per
//! guessed compare ([`super::table::flip`]), which fires when the compare's truth is not
//! its guess while the compare matters.
//!
//! Any guess is sound (the flip test is proved for a free guess). The guess used is the
//! compare on the state an exact iteration leaves: a side that only changes at an edge as
//! the hot path will read it, a varying side with every value the iteration stored read
//! back from its word.
//!
//! A value computed only from words the hot path does not store, values from before the
//! loop and other frozen values changes at edges only, so a float select of such arms is
//! frozen whole and costs the hot path nothing.

use super::dnf::Conj;
use super::expr::{Dag, Id, Key, Node};
use super::plan::Planner;
use super::table::{self, Coef, Guessed, KTest, ModeConj, ModeDnf, Src};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Most mode words and guessed compares of one frozen integer (its dependence on each
/// compare is found by trying every assignment).
const VARS_MAX: usize = 16;

/// The integer operations a frozen integer may be built from.
const INT_OPS: [Opcode; 10] = [
    Opcode::And,
    Opcode::Or,
    Opcode::Xor,
    Opcode::Not,
    Opcode::Mul,
    Opcode::Add,
    Opcode::Sub,
    Opcode::Select,
    Opcode::Conv,
    Opcode::Cmp,
];

thread_local! {
    /// Whether the plans made on this thread freeze levels; unset: as the environment says.
    static FREEZE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-867
/// Whether level conditions are frozen: rows are forced ([`super::plan::forcing`]: that is
/// where levels are told from edges) and [`with_freeze`] said so, else `SIR_CLOCK_FREEZE=1`.
pub(super) fn freezing() -> bool {
    let env = || std::env::var("SIR_CLOCK_FREEZE").is_ok_and(|v| v == "1");
    super::plan::forcing() && FREEZE.with(|c| c.get()).unwrap_or_else(env)
}

// TRLC-LINKS: REQ-TC-867
/// Runs `f` with the plans of this thread freezing levels (`on`) or not, whatever the
/// environment says.
pub(crate) fn with_freeze<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let prev = FREEZE.with(|c| c.replace(Some(on)));
    let r = f();
    FREEZE.with(|c| c.set(prev));
    r
}

/// The flip tests, in-loop counter deadline pairs, and optional segment budget word
/// returned by [`Planner::flips`].
pub(super) type Flips = (Vec<KTest>, Vec<(Id, Id)>, Option<Id>);

/// A float compare with a guess.
#[derive(Clone, Copy, Debug)]
pub(super) struct Atom {
    pub(super) guess: Id,
    /// The side that is greater when the compare holds and the other one: the hot node,
    /// and the node at an edge of a side that only changes there.
    pub(super) p: (Id, Option<Id>),
    pub(super) q: (Id, Option<Id>),
}

/// What one round of planning froze.
pub(super) struct Frozen {
    /// The rows that are levels: not assumed false.
    pub levels: BTreeSet<Conj>,
    /// Assumptions not made because a row is a level.
    pub denied: usize,
    /// A level was not assumed false and its value could not be frozen either.
    pub failed: bool,
    /// The node every carried word is at an edge, in word order.
    edges: Vec<Id>,
    /// The same by word node.
    edge_of: BTreeMap<Id, Id>,
    /// The guessed compares by their hot node.
    atoms: BTreeMap<Id, Atom>,
    /// The frozen integers, as they are computed at an edge.
    ints: Vec<Id>,
    /// Frozen latches created by [`Planner::latch`]: word key -> `(Word node, ty, true_arm_other)`.
    pub(super) latches: BTreeMap<Key, (Id, Type, bool)>,
    memo: BTreeMap<Id, Option<Id>>,
}

impl Frozen {
    // TRLC-LINKS: REQ-TC-867, REQ-TC-937
    pub(super) fn new(levels: &BTreeSet<Conj>) -> Frozen {
        Frozen {
            levels: levels.clone(),
            denied: 0,
            failed: false,
            edges: Vec::new(),
            edge_of: BTreeMap::new(),
            atoms: BTreeMap::new(),
            ints: Vec::new(),
            latches: BTreeMap::new(),
            memo: BTreeMap::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-867
    /// The carried words as coefficients: each is its edge node whatever the mode words
    /// are.
    pub(super) fn words(&self, dag: &Dag) -> Vec<(Coef, Type)> {
        let always = ModeDnf::from([ModeConj::new()]);
        let word = |e: &Id| Coef {
            cases: vec![(always.clone(), Src::Node(*e))],
            off: 0,
        };
        self.edges.iter().map(|e| (word(e), dag.ty(*e))).collect()
    }
}

// TRLC-LINKS: REQ-TC-867
/// The value of node `n` when the nodes of `env` have the values there: constants and
/// integer operations of them.
fn eval(dag: &Dag, n: Id, (env, memo): (&BTreeMap<Id, u32>, &mut BTreeMap<Id, u32>)) -> u32 {
    if let Some(v) = env.get(&n).or_else(|| memo.get(&n)) {
        return *v;
    }
    let v = match dag.as_op(n) {
        Some((i, _)) if i.op == Opcode::Const => dag.const_of(n).unwrap_or(0) as u32,
        Some((i, kids)) => {
            let i = i.clone();
            let tys: Vec<Type> = kids.iter().map(|k| dag.ty(*k)).collect();
            let kids = kids.to_vec();
            let vals = kids.iter().map(|k| eval(dag, *k, (env, memo)));
            let vals: Vec<crate::interp::Val> = vals.map(crate::interp::Val::W).collect();
            crate::interp::eval_pure(&i, (&vals, &tys), dag.ty(n)).w()
        }
        None => 0,
    };
    memo.insert(n, v);
    v
}

// TRLC-LINKS: REQ-TC-867
/// Per assignment of the first `nm` variables (the mode words) of value table `table`:
/// whether the value depends on the variable with bit `bit` for some assignment of the
/// others.
fn depends(table: &[u32], nm: usize, bit: usize) -> Vec<bool> {
    let mut on = vec![false; 1 << nm];
    for x in (0..table.len()).filter(|x| x & bit == 0) {
        on[x & ((1 << nm) - 1)] |= table[x] != table[x | bit];
    }
    on
}

// TRLC-LINKS: REQ-TC-867
/// The assignments of `modes` (bit `k` of the index: word `k` is not zero) that are in
/// `on`, as a mode condition with the literals left out that do not decide.
fn mode_dnf(modes: &[Id], on: &[bool]) -> ModeDnf {
    let fits = |x: usize, keep: usize, y: usize| (x ^ y) & keep == 0;
    let all = |x: usize, keep: usize| (0..on.len()).all(|y| !fits(x, keep, y) || on[y]);
    // The literals of assignment `x` that decide: one after the other is left out while
    // every assignment the rest admits is in `on`.
    let kept = |x: usize| {
        let drop = |keep: usize, k: usize| match all(x, keep & !(1 << k)) {
            true => keep & !(1 << k),
            false => keep,
        };
        (0..modes.len()).fold(on.len() - 1, drop)
    };
    let conj = |x: usize| -> ModeConj {
        let keep = kept(x);
        let lits = (0..modes.len()).filter(|k| keep >> k & 1 == 1);
        lits.map(|k| (modes[k], x >> k & 1 == 1)).collect()
    };
    (0..on.len()).filter(|x| on[*x]).map(conj).collect()
}

// TRLC-LINKS: REQ-TC-867
/// `SIR_CLOCK_TRACE=2`: the flip obligation `ob` that was not proved, on standard error.
fn unproved(ob: &Function) {
    if std::env::var("SIR_CLOCK_TRACE").is_ok_and(|v| v == "2") {
        eprintln!("clock: flip test not proved:\n{ob}");
    }
}

impl Planner<'_, '_> {
    // TRLC-LINKS: REQ-TC-867, REQ-TC-933
    /// Whether the hot path leaves word `k` as it is: the body never stores it, or its
    /// next value is assumed to be the word (once the hot path is planned: it is not among
    /// the words the hot path stores).
    fn unstored(&self, k: &Key) -> bool {
        if let Some(stored) = &self.stored {
            return !stored.contains(k);
        }
        match self.rates.lf.next.get(k) {
            None => true,
            Some(n) => {
                let prev = self.rates.prev(k);
                prev.is_some() && self.subst.get(n).copied() == prev
            }
        }
    }

    // TRLC-LINKS: REQ-TC-867, REQ-TC-933
    /// Hot node `h` as it is computed at an edge, if it only changes there: constants,
    /// values from before the loop, words the hot path does not store, frozen values (by
    /// their edge nodes) and operations of those that neither trap nor read other memory.
    pub(super) fn as_edge(&mut self, h: Id) -> Option<Id> {
        match self.dag.node(h).clone() {
            Node::Leaf(v) => (!self.header.contains(&v)).then_some(h),
            Node::Prev(k) => self.unstored(&k).then_some(h),
            Node::Word(_) => self.fz.edge_of.get(&h).copied(),
            Node::Op(i, _) if matches!(i.op, Opcode::Load | Opcode::Div | Opcode::Rem) => None,
            Node::Op(i, kids) => {
                let at: Option<Vec<Id>> = kids.iter().map(|k| self.as_edge(*k)).collect();
                at.map(|a| if a == kids { h } else { self.dag.op(&i, a) })
            }
        }
    }

    // TRLC-LINKS: REQ-TC-867
    /// Exact node `n` of an iteration, read back from the state the iteration leaves: a
    /// value it stores is the word's, a word is as it is then. Only a guess is built from
    /// it. `None` when it reads a sample or a value of the header.
    fn back(&mut self, n: Id) -> Option<Id> {
        let lf = self.rates.lf;
        if let Some((k, _)) = lf.next.iter().find(|(_, x)| **x == n) {
            return Some(self.dag.prev(k, lf.word_ty[k]));
        }
        match self.dag.node(n).clone() {
            Node::Leaf(v) => (!self.header.contains(&v)).then_some(n),
            Node::Prev(_) => Some(n),
            Node::Word(_) => None,
            Node::Op(i, _) if matches!(i.op, Opcode::Load | Opcode::Div | Opcode::Rem) => None,
            Node::Op(i, kids) => {
                let at: Option<Vec<Id>> = kids.iter().map(|k| self.back(*k)).collect();
                at.map(|a| if a == kids { n } else { self.dag.op(&i, a) })
            }
        }
    }

    // TRLC-LINKS: REQ-TC-867
    /// The carried word that is edge node `e` at every edge.
    fn word(&mut self, e: Id) -> Id {
        let w = self.dag.word(self.fz.edges.len() as u32, self.dag.ty(e));
        self.fz.edges.push(e);
        self.fz.edge_of.insert(w, e);
        w
    }

    // TRLC-LINKS: REQ-TC-933
    /// The carried word that is edge node `e` at every edge: the one there is, else a new
    /// one.
    pub(super) fn word_of(&mut self, e: Id) -> Id {
        match self.fz.edges.iter().position(|x| *x == e) {
            Some(at) => self.dag.word(at as u32, self.dag.ty(e)),
            None => self.word(e),
        }
    }

    // TRLC-LINKS: REQ-TC-867
    /// The guess of exact float compare `n` (an ordered one): an `i1` node computed at an
    /// edge. The compare is recorded for its flip test.
    fn guess(&mut self, n: Id) -> Option<Id> {
        let (i, args) = self.dag.as_op(n).map(|(i, a)| (i.clone(), a.to_vec()))?;
        let Imm::Cond(c) = i.imm else { return None };
        let swap = match c {
            Cond::Gt | Cond::Ge => false,
            Cond::Lt | Cond::Le => true,
            Cond::Eq | Cond::Ne => return None,
        };
        let h = self.hot(n);
        if let Some(a) = self.fz.atoms.get(&h) {
            return Some(a.guess);
        }
        let hk = self.dag.args_of(h, Opcode::Cmp)?.to_vec();
        let (xe, ye) = (self.as_edge(hk[0]), self.as_edge(hk[1]));
        let gx = xe.or_else(|| self.back(args[0]))?;
        let gy = ye.or_else(|| self.back(args[1]))?;
        let guess = self.dag.op(&i, vec![gx, gy]);
        let (x, y) = ((hk[0], xe), (hk[1], ye));
        let (p, q) = if swap { (y, x) } else { (x, y) };
        self.fz.atoms.insert(h, Atom { guess, p, q });
        Some(guess)
    }

    // TRLC-LINKS: REQ-TC-867
    /// Exact integer node `n` as it is computed at an edge: from mode words the hot path
    /// does not store, constants, guesses of float compares and integer operations. A
    /// part that is zero on the hot path is zero.
    fn frozen_int(&mut self, n: Id) -> Option<Id> {
        if let Some(r) = self.fz.memo.get(&n) {
            return *r;
        }
        let r = match self.subst.get(&n).copied() {
            Some(to) => self.frozen_int(to),
            None => self.frozen_node(n),
        };
        self.fz.memo.insert(n, r);
        r
    }

    // TRLC-LINKS: REQ-TC-867
    /// [`Planner::frozen_int`] of a node no assumption replaces.
    fn frozen_node(&mut self, n: Id) -> Option<Id> {
        match self.dag.node(n).clone() {
            Node::Prev(k) => (self.rates.is_mode(&k) && self.unstored(&k)).then_some(n),
            Node::Op(i, args) => self.frozen_kind(n, (&i, &args)),
            Node::Leaf(_) | Node::Word(_) => None,
        }
    }

    // TRLC-LINKS: REQ-TC-867
    /// [`Planner::frozen_int`] of operation `i` on `args` (node `n`): an integer constant
    /// is itself, a float compare is its guess, an integer operation is frozen operand by
    /// operand; nothing else of floats is an integer.
    fn frozen_kind(&mut self, n: Id, (i, args): (&Inst, &[Id])) -> Option<Id> {
        let ty = self.dag.ty(n);
        let floats = ty == Type::F32 || args.iter().any(|k| self.dag.ty(*k) == Type::F32);
        match i.op {
            Opcode::Const => (ty != Type::F32).then_some(n),
            Opcode::Cmp if floats => self.guess(n),
            _ if floats => None,
            _ => self.frozen_op(n, (i, args)),
        }
    }

    // TRLC-LINKS: REQ-TC-867
    /// [`Planner::frozen_int`] of the integer operation `i` on integers `args` (node `n`).
    fn frozen_op(&mut self, n: Id, (i, args): (&Inst, &[Id])) -> Option<Id> {
        if self.zero(n) {
            return Some(self.dag.konst(self.dag.ty(n), 0));
        }
        let arm = (i.op == Opcode::Select).then(|| self.folded(args));
        if let Some(arm) = arm.flatten() {
            return self.frozen_int(arm);
        }
        if !INT_OPS.contains(&i.op) {
            return None;
        }
        let at: Option<Vec<Id>> = args.iter().map(|k| self.frozen_int(*k)).collect();
        at.map(|a| if a == args { n } else { self.dag.op(i, a) })
    }

    // TRLC-LINKS: REQ-TC-867, REQ-TC-934
    /// The hot value of the select or integer-to-float conversion `i` on exact operands
    /// `args` with its integer frozen: a float select whose arms only change at edges is
    /// one carried word; another select chooses by a carried integer word; a conversion is
    /// the carried converted word. `None` when the integer cannot be frozen.
    pub(super) fn frozen(&mut self, n: Id, i: &Inst, args: &[Id]) -> Option<Id> {
        let ty = i.ty?;
        let int = |dag: &Dag, n: Id| dag.ty(n) != Type::F32;
        match i.op {
            Opcode::Conv if ty == Type::F32 && int(&self.dag, args[0]) => {
                let e = self.frozen_int(args[0])?;
                self.fz.ints.push(e);
                let e = self.dag.op(i, vec![e]);
                Some(self.word(e))
            }
            Opcode::Select => {
                let e = self.frozen_int(args[0])?;
                self.fz.ints.push(e);
                let (a, b) = (self.hot(args[1]), self.hot(args[2]));
                let arms = (self.as_edge(a), self.as_edge(b));
                if let ((Some(ae), Some(be)), Type::F32) = (arms, ty) {
                    let e = self.dag.op(i, vec![e, ae, be]);
                    return Some(self.word(e));
                }
                if let Some(w) = self.latch(n, e, (i, args)) {
                    return Some(w);
                }
                let e = match self.dag.ty(e) {
                    Type::I1 => self
                        .dag
                        .plain((Opcode::Conv, Type::I32), Imm::None, vec![e]),
                    _ => e,
                };
                let w = self.word(e);
                let zero = self.dag.konst(self.dag.ty(e), 0);
                let ne = Imm::Cond(Cond::Ne);
                let c = self.dag.plain((Opcode::Cmp, Type::I1), ne, vec![w, zero]);
                Some(self.dag.op(i, vec![c, a, b]))
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-934, REQ-TC-937
    /// The hot value of select `i` (node `n`) with frozen integer `e` when it is a frozen
    /// latch ([`super::hoist`]): `n` is the next value of a word, one arm is that word as
    /// the iteration finds it and the other changes at edges only. Between two edges the
    /// select is idempotent, so its value from the second hot iteration on is its first
    /// one: the carried word of the select on the word as it is at the edge.
    fn latch(&mut self, n: Id, e: Id, (i, args): (&Inst, &[Id])) -> Option<Id> {
        if !super::hoist::hoisting() {
            return None;
        }
        let next = &self.rates.lf.next;
        let own = |x: Id| match self.dag.node(x) {
            Node::Prev(k) if next.get(k) == Some(&n) => Some(k.clone()),
            _ => None,
        };
        let (arm, key) = match (own(args[1]), own(args[2])) {
            (None, Some(k)) => (1, k),
            (Some(k), None) => (2, k),
            _ => return None,
        };
        let h = self.hot(args[arm]);
        let at = self.as_edge(h)?;
        let mut ops = args.to_vec();
        (ops[0], ops[arm]) = (e, at);
        let edge = self.dag.op(i, ops);
        let w = self.word_of(edge);
        self.fz.latches.insert(key, (w, self.dag.ty(n), arm == 1));
        Some(w)
    }

    // TRLC-LINKS: REQ-TC-867
    /// Per guess node: the mode condition under which a frozen integer depends on it.
    /// Every assignment of the integer's mode words and guesses is tried. `None` when an
    /// integer has more than [`VARS_MAX`] of them.
    fn relevance(&self) -> Option<BTreeMap<Id, ModeDnf>> {
        let guesses: BTreeSet<Id> = self.fz.atoms.values().map(|a| a.guess).collect();
        let mut out: BTreeMap<Id, ModeDnf> = BTreeMap::new();
        for e in &self.fz.ints {
            let (modes, used) = self.vars(*e, &guesses);
            let (nm, nv) = (modes.len(), modes.len() + used.len());
            if nv > VARS_MAX {
                return None;
            }
            let vars: Vec<Id> = modes.iter().chain(&used).copied().collect();
            let value = |x: usize| {
                let env = vars.iter().enumerate();
                let env = env.map(|(k, v)| (*v, (x >> k & 1) as u32)).collect();
                eval(&self.dag, *e, (&env, &mut BTreeMap::new()))
            };
            let table: Vec<u32> = (0..1usize << nv).map(value).collect();
            for (k, g) in used.iter().enumerate() {
                let on = depends(&table, nm, 1usize << (nm + k));
                out.entry(*g).or_default().extend(mode_dnf(&modes, &on));
            }
        }
        Some(out)
    }

    // TRLC-LINKS: REQ-TC-867
    /// The mode words and the nodes of `guesses` that edge node `e` is computed from (a
    /// guess is not looked into).
    fn vars(&self, e: Id, guesses: &BTreeSet<Id>) -> (Vec<Id>, Vec<Id>) {
        let (mut modes, mut used) = (BTreeSet::new(), BTreeSet::new());
        let (mut seen, mut work) = (BTreeSet::new(), vec![e]);
        while let Some(n) = work.pop() {
            if !seen.insert(n) {
                continue;
            }
            if guesses.contains(&n) {
                used.insert(n);
            } else if matches!(self.dag.node(n), Node::Prev(_)) {
                modes.insert(n);
            } else {
                work.extend_from_slice(self.dag.kids(n));
            }
        }
        (modes.into_iter().collect(), used.into_iter().collect())
    }

    // TRLC-LINKS: REQ-TC-867
    /// Compare `cmp` with guess `a`, which matters under `on`, with the edge nodes of its
    /// flip test: the sign word and the product of the side that changes at edges only.
    fn guessed(&mut self, cmp: Id, a: &Atom, on: &ModeDnf) -> Guessed {
        let f32 = |dag: &mut Dag, b: u32| dag.konst(Type::F32, i64::from(b));
        let one = f32(&mut self.dag, 0x3F80_0000);
        let minus = f32(&mut self.dag, 0xBF80_0000);
        let sel = (Opcode::Select, Type::F32);
        let sign = self.dag.plain(sel, Imm::None, vec![a.guess, one, minus]);
        let mul = (Opcode::Mul, Type::F32);
        let level = a.p.1.or(a.q.1);
        let level = level.map(|e| self.dag.plain(mul, Imm::None, vec![sign, e]));
        Guessed {
            cmp,
            guess: a.guess,
            on: on.clone(),
            p: a.p,
            q: a.q,
            sign,
            level,
        }
    }

    // TRLC-LINKS: REQ-TC-935
    /// Tries to cover guessed compare `cmp` (relevant under `on`) with a counter deadline
    /// instead of a flip test: returns the edge node `J_i` when it qualifies and its
    /// obligation is discharged, else `None` (it keeps its flip test).
    fn try_deadline(
        &mut self,
        (cmp, a): (Id, &Atom),
        on: &ModeDnf,
        counters: &BTreeMap<Id, Id>,
    ) -> Option<Id> {
        let (c_prev, p_edge, kind) = super::deadline::qualify(&self.dag, (cmp, a), counters)?;
        let ob = super::deadline::obligation(kind);
        if !table::proved(&ob) {
            super::deadline::unproved(&ob);
            return None;
        }
        Some(super::deadline::edge_steps(
            &mut self.dag,
            (c_prev, p_edge, a.guess, on),
            kind,
        ))
    }

    // TRLC-LINKS: REQ-TC-937
    /// The minimum of the per-compare quiet horizons `js`: `J* = min_i J_i`.
    fn min_horizon(&mut self, js: &[Id]) -> Id {
        let mut j_star = js[0];
        for &j in &js[1..] {
            j_star = self
                .dag
                .plain((Opcode::Min, Type::I32), Imm::None, vec![j_star, j]);
        }
        j_star
    }

    // TRLC-LINKS: REQ-TC-935, REQ-TC-937
    /// Carried deadline words `(step, Word(K_k))` for every stepping counter in `counters`,
    /// where `K_k = (c_k + 1) + min_i J_i` is computed at each edge.
    fn deadline_words(&mut self, counters: &BTreeMap<Id, Id>, js: &[Id]) -> Vec<(Id, Id)> {
        let j_star = self.min_horizon(js);
        let mut out = Vec::with_capacity(counters.len());
        for &step in counters.keys() {
            let k_edge = self
                .dag
                .plain((Opcode::Add, Type::I32), Imm::None, vec![step, j_star]);
            let word = self.word_of(k_edge);
            out.push((step, word));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-867
    /// Proves the flip test for guessed compare `cmp` (relevant under `on`): returns
    /// `Ok(Some(t))` when a flip test is needed and proved, `Ok(None)` when no varying
    /// side requires a flip test, or `Err(())` when the flip obligation is not discharged.
    fn prove_flip(&mut self, (cmp, a): (Id, &Atom), on: &ModeDnf) -> Result<Option<KTest>, ()> {
        let g = self.guessed(cmp, a, on);
        let Some(t) = table::flip(&g) else {
            return Ok(None);
        };
        let ob = table::flip_obligation(&self.dag, &g, &t);
        if !table::proved(&ob) {
            unproved(&ob);
            return Err(());
        }
        Ok(Some(t))
    }

    // TRLC-LINKS: REQ-TC-935, REQ-TC-937
    /// Turns quiet horizons `js` into either a carried segment budget word (when
    /// `use_budget`) or in-loop counter deadline pairs `(step, Word(K_k))`.
    fn horizon_words(
        &mut self,
        counters: &BTreeMap<Id, Id>,
        js: &[Id],
        use_budget: bool,
    ) -> (Vec<(Id, Id)>, Option<Id>) {
        if js.is_empty() {
            return (Vec::new(), None);
        }
        if use_budget {
            let j_star = self.min_horizon(js);
            return (Vec::new(), Some(self.word_of(j_star)));
        }
        (self.deadline_words(counters, js), None)
    }

    // TRLC-LINKS: REQ-TC-935, REQ-TC-937
    /// Stepping counters eligible for deadline/budget replacement when enabled.
    fn deadline_counters(&self, stores: &BTreeMap<Key, Id>, use_budget: bool) -> BTreeMap<Id, Id> {
        if super::deadline::enabled() || use_budget {
            super::deadline::stepping_counters(&self.dag, stores)
        } else {
            BTreeMap::new()
        }
    }

    // TRLC-LINKS: REQ-TC-867, REQ-TC-935, REQ-TC-937
    /// The proved flip tests of the guessed compares that a frozen integer depends on and
    /// that have a varying side, together with either the in-loop counter deadline pairs
    /// `(step, Word)` or (with `SIR_CLOCK_LAZY=1` and proved budget obligations) the carried
    /// segment budget word `Word(J*)`. `None` when a level could not be frozen, or a test is
    /// not proved: nothing may then be frozen.
    pub(super) fn flips(&mut self, stores: &BTreeMap<Key, Id>) -> Option<Flips> {
        if self.fz.failed {
            return None;
        }
        let on = self.relevance()?;
        let use_budget = super::lazy::enabled() && super::lazy::budget_proved();
        let counters = self.deadline_counters(stores, use_budget);
        let (mut out, mut js) = (Vec::new(), Vec::new());
        for (cmp, a) in self.fz.atoms.clone() {
            let Some(on) = on.get(&a.guess).filter(|d| !d.is_empty()) else {
                continue;
            };
            if let Some(j) = self.try_deadline((cmp, &a), on, &counters) {
                js.push(j);
            } else {
                out.extend(self.prove_flip((cmp, &a), on).ok()?);
            }
        }
        let (deadline, budget) = self.horizon_words(&counters, &js, use_budget);
        Some((out, deadline, budget))
    }
}
