// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Rates of the state words of a lifted loop and their exact change conditions
//! (docs/design/clocking.md section 2.2, rules X1 and X4 of the round-2 design).
//!
//! - *shadow*: a word the body never reads as the iteration found it, whose final value is
//!   another word's (Faust's `x[0]` beside `x[1]`): only its value after the loop matters;
//! - *counter*: an integer word with `next = k * (prev + 1)`, `k` a 0/1 value;
//! - *held*: a word whose next value is a select chain that ends in the word itself, or a
//!   0/1 mode word; its change condition is a [`Dnf`];
//! - *tick*: everything else.

use super::dnf::{Atom, Dnf};
use super::expr::{Id, Key, Node};
use super::lift::Lifted;
use crate::ir::*;
use crate::opt::Root;
use std::collections::{BTreeMap, BTreeSet};

/// The rate of a stored private word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Rate {
    /// Its value after the loop is that of the word `.0`.
    Shadow(Key),
    /// Steps to the node `step` unless `reset` holds.
    Counter {
        reset: Dnf,
        step: Id,
    },
    /// Unchanged unless the condition holds.
    Held(Dnf),
    Tick,
}

/// Rates and the condition calculus of one lifted loop.
pub(crate) struct Rates<'a> {
    pub lf: &'a Lifted,
    /// Words with a `range 0 1` fact.
    flags: BTreeSet<Key>,
    /// The words that are counters, with their step nodes.
    counters: BTreeMap<Key, Id>,
    nz_memo: BTreeMap<Id, Dnf>,
    pub word: BTreeMap<Key, Rate>,
}

// TRLC-LINKS: REQ-TC-791
/// The words of `f`'s parameter objects that a `range 0 1` fact covers.
fn flag_words(f: &Function) -> BTreeSet<Key> {
    if crate::facts::fact_off("range") {
        return BTreeSet::new();
    }
    let params = &f.blocks[0].params;
    let of = |r: &Region| match (&r.obj, r.kind) {
        (ObjRef::Param(k), RegionKind::Range { lo: 0, hi: 1 }) => {
            let p = *params.get(*k as usize)?;
            Some((r.off..r.off + r.words).map(move |w| (Root::Val(p), i64::from(w))))
        }
        _ => None,
    };
    f.attrs.regions.iter().filter_map(of).flatten().collect()
}

impl<'a> Rates<'a> {
    // TRLC-LINKS: REQ-TC-791
    /// Classifies every stored word of `lf`.
    pub(crate) fn new(f: &Function, lf: &'a Lifted) -> Rates<'a> {
        let mut r = Rates {
            lf,
            flags: flag_words(f),
            counters: BTreeMap::new(),
            nz_memo: BTreeMap::new(),
            word: BTreeMap::new(),
        };
        r.counters = lf
            .next
            .iter()
            .filter_map(|(k, n)| Some((k.clone(), r.counter_step(k, *n)?)))
            .collect();
        let shadows = r.shadows();
        for (k, n) in &lf.next {
            let rate = match shadows.get(k) {
                Some(home) => Rate::Shadow(home.clone()),
                None => r.rate(k, *n),
            };
            r.word.insert(k.clone(), rate);
        }
        r
    }

    // TRLC-LINKS: REQ-TC-791
    /// The node of word `k` as the iteration finds it, if the body reads the word.
    pub(crate) fn prev(&self, k: &Key) -> Option<Id> {
        let dag = &self.lf.dag;
        (0..dag.len() as Id).find(|n| matches!(dag.node(*n), Node::Prev(x) if x == k))
    }

    // TRLC-LINKS: REQ-TC-791
    /// Whether node `n` is an integer that is 0 or 1.
    pub(crate) fn is01(&self, n: Id) -> bool {
        let dag = &self.lf.dag;
        if dag.ty(n) == Type::I1 {
            return true;
        }
        if let Node::Prev(k) = dag.node(n) {
            return self.flags.contains(k);
        }
        match dag.as_op(n) {
            Some((i, _)) if i.op == Opcode::Const => matches!(dag.const_of(n), Some(0 | 1)),
            Some((i, a)) => self.is01_op(i.op, a),
            None => false,
        }
    }

    // TRLC-LINKS: REQ-TC-791
    /// [`Rates::is01`] of an operation `op` on `a`.
    fn is01_op(&self, op: Opcode, a: &[Id]) -> bool {
        let dag = &self.lf.dag;
        let flags = |ks: &[usize]| ks.iter().all(|k| self.is01(a[*k]));
        match op {
            Opcode::Conv => dag.ty(a[0]) == Type::I1,
            Opcode::Select => flags(&[1, 2]),
            Opcode::Mul | Opcode::And | Opcode::Or => flags(&[0, 1]),
            Opcode::Sub => dag.const_of(a[0]) == Some(1) && flags(&[1]),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-791
    /// `prev + 1` when `next` of integer word `k` is `flag * (prev + 1)`.
    fn counter_step(&self, k: &Key, next: Id) -> Option<Id> {
        let dag = &self.lf.dag;
        let int = matches!(dag.ty(next), Type::I32 | Type::U32);
        let m = dag.args_of(next, Opcode::Mul).filter(|_| int)?;
        let step = |s: Id| {
            let a = dag.args_of(s, Opcode::Add)?;
            let old_plus_one = |(p, c): (Id, Id)| {
                dag.const_of(c) == Some(1) && matches!(dag.node(p), Node::Prev(x) if x == k)
            };
            [(a[0], a[1]), (a[1], a[0])]
                .into_iter()
                .any(old_plus_one)
                .then_some(s)
        };
        let pick = |(flag, s): (Id, Id)| step(s).filter(|_| self.is01(flag));
        pick((m[0], m[1])).or_else(|| pick((m[1], m[0])))
    }

    // TRLC-LINKS: REQ-TC-791
    /// The words whose own old value no equation reads and whose next value is another
    /// word's, with that word (the first in key order that is not itself such a word, or
    /// the first of a group of them).
    fn shadows(&self) -> BTreeMap<Key, Key> {
        let lf = self.lf;
        let mut roots: Vec<Id> = lf.next.values().chain(&lf.carried).copied().collect();
        roots.extend(lf.outs.iter().flat_map(|o| [o.addr, o.val]));
        let read: BTreeSet<Key> = lf
            .dag
            .cone(&roots)
            .into_iter()
            .filter_map(|n| match lf.dag.node(n) {
                Node::Prev(k) => Some(k.clone()),
                _ => None,
            })
            .collect();
        let unread = |k: &Key| !read.contains(k);
        let mut out = BTreeMap::new();
        for (k, n) in lf.next.iter().filter(|(k, _)| unread(k)) {
            let same = |(o, m): &(&Key, &Id)| *m == n && *o != k;
            let read_home = lf.next.iter().find(|x| same(x) && !unread(x.0));
            let first = lf.next.iter().find(|x| same(x) && x.0 < k);
            if let Some((home, _)) = read_home.or(first) {
                out.insert(k.clone(), home.clone());
            }
        }
        out
    }

    // TRLC-LINKS: REQ-TC-791
    /// The rate of word `k` with next value `next` (not a shadow).
    fn rate(&mut self, k: &Key, next: Id) -> Rate {
        if let Some(step) = self.counters.get(k).copied() {
            let flag = self.lf.dag.kids(next).iter().copied().find(|a| *a != step);
            let reset = flag.and_then(|c| self.nz(c).not());
            return reset.map_or(Rate::Tick, |reset| Rate::Counter { reset, step });
        }
        let Some(prev) = self.prev(k) else {
            return Rate::Tick;
        };
        // The select chain's condition is the smaller one; a mode word's exact change
        // condition is used where the chain's has a conjunction no guard row can cover.
        let chain = self.ends_in(next, prev).then(|| self.chg(next, prev));
        let chain = chain.flatten().filter(|c| !c.is_always());
        match chain {
            Some(c) if c.guardable() => Rate::Held(c),
            c => self
                .mode_change(k, (next, prev))
                .or(c)
                .map_or(Rate::Tick, Rate::Held),
        }
    }

    // TRLC-LINKS: REQ-TC-791
    /// Whether some arm of the select chain `n` is the node `prev`.
    fn ends_in(&self, n: Id, prev: Id) -> bool {
        let arms = self.lf.dag.args_of(n, Opcode::Select);
        n == prev || arms.is_some_and(|a| self.ends_in(a[1], prev) || self.ends_in(a[2], prev))
    }

    // TRLC-LINKS: REQ-TC-791
    /// Whether `k` is a mode word: a stored 0/1 word that is not a counter.
    pub(crate) fn is_mode(&self, k: &Key) -> bool {
        self.flags.contains(k) && self.lf.next.contains_key(k) && !self.counters.contains_key(k)
    }

    // TRLC-LINKS: REQ-TC-791
    /// The condition under which mode word `k` changes: `nz(next) != nz(prev)`.
    fn mode_change(&mut self, k: &Key, (next, prev): (Id, Id)) -> Option<Dnf> {
        if !self.is_mode(k) || !self.is01(next) {
            return None;
        }
        let (n, p) = (self.nz(next), Dnf::lit(Atom::Mode(prev), true));
        let rise = n.and(&p.not()?)?;
        let fall = n.not()?.and(&p)?;
        rise.or(&fall)
    }

    // TRLC-LINKS: REQ-TC-791
    /// The condition under which the select chain `n` is not the node `prev`; `None`
    /// when it is too large.
    fn chg(&mut self, n: Id, prev: Id) -> Option<Dnf> {
        if n == prev {
            return Some(Dnf::never());
        }
        let Some(a) = self.lf.dag.args_of(n, Opcode::Select).map(<[Id]>::to_vec) else {
            return Some(Dnf::always());
        };
        let c = self.nz(a[0]);
        let (x, y) = (self.chg(a[1], prev)?, self.chg(a[2], prev)?);
        c.and(&x)?.or(&c.not()?.and(&y)?)
    }

    // TRLC-LINKS: REQ-TC-791
    /// The condition under which integer node `n` is not zero.
    pub(crate) fn nz(&mut self, n: Id) -> Dnf {
        if let Some(d) = self.nz_memo.get(&n) {
            return d.clone();
        }
        let d = self
            .nz_rule(n)
            .unwrap_or_else(|| Dnf::lit(Atom::Opaque(n), true));
        self.nz_memo.insert(n, d.clone());
        d
    }

    // TRLC-LINKS: REQ-TC-791
    /// [`Rates::nz`] by the structure of `n`; `None`: opaque.
    fn nz_rule(&mut self, n: Id) -> Option<Dnf> {
        if let Node::Prev(k) = self.lf.dag.node(n) {
            return self.is_mode(k).then(|| Dnf::lit(Atom::Mode(n), true));
        }
        let (i, a) = self.lf.dag.as_op(n)?;
        let (op, imm, a) = (i.op, i.imm.clone(), a.to_vec());
        match op {
            Opcode::Const => Some(Dnf::of(self.lf.dag.const_of(n)? != 0)),
            Opcode::Cmp => self.nz_cmp(n, &imm, &a),
            Opcode::Select => {
                let c = self.nz(a[0]);
                let (x, y) = (self.nz(a[1]), self.nz(a[2]));
                c.and(&x)?.or(&c.not()?.and(&y)?)
            }
            _ => self.nz_arith(op, &a),
        }
    }

    // TRLC-LINKS: REQ-TC-791
    /// [`Rates::nz`] of integer arithmetic on 0/1 values: products are conjunctions, `|` is
    /// a disjunction, `1 - x` a negation, a converted `i1` is itself.
    fn nz_arith(&mut self, op: Opcode, a: &[Id]) -> Option<Dnf> {
        let flag = |r: &Rates, k: usize| a.get(k).is_some_and(|x| r.is01(*x));
        match op {
            Opcode::And | Opcode::Mul if flag(self, 0) && flag(self, 1) => {
                self.nz(a[0]).and(&self.nz(a[1]))
            }
            Opcode::Or => self.nz(a[0]).or(&self.nz(a[1])),
            Opcode::Sub if self.lf.dag.const_of(a[0]) == Some(1) && flag(self, 1) => {
                self.nz(a[1]).not()
            }
            Opcode::Conv if self.lf.dag.ty(a[0]) == Type::I1 => Some(self.nz(a[0])),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-791
    /// [`Rates::nz`] of a compare: a float compare is an atom, an integer compare with zero
    /// is its operand's condition.
    fn nz_cmp(&mut self, n: Id, imm: &Imm, a: &[Id]) -> Option<Dnf> {
        let dag = &self.lf.dag;
        if dag.ty(a[0]) == Type::F32 {
            return Some(Dnf::lit(Atom::Cmp(n), true));
        }
        let Imm::Cond(c) = imm else {
            return None;
        };
        let (x, zero) = match (dag.const_of(a[0]), dag.const_of(a[1])) {
            (_, Some(0)) => (a[0], true),
            (Some(0), _) => (a[1], true),
            _ => (a[0], false),
        };
        match c {
            Cond::Ne if zero => Some(self.nz(x)),
            Cond::Eq if zero => self.nz(x).not(),
            _ => None,
        }
    }
}
