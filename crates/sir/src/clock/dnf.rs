// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Conditions of the clocking pass in disjunctive normal form over literals
//! (docs/design/clocking.md section 2.2).

use super::expr::Id;
use std::collections::BTreeSet;

/// What a literal tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Atom {
    /// A 0/1 mode word, as the iteration finds it, is 1 (the node is the word).
    Mode(Id),
    /// A float compare node is true.
    Cmp(Id),
    /// An integer node is non-zero (nothing more is known).
    Opaque(Id),
}

/// An atom or its negation (`false`).
pub(crate) type Lit = (Atom, bool);

/// A conjunction of literals; the empty one is true.
pub(crate) type Conj = BTreeSet<Lit>;

/// Most conjunctions of a condition; larger ones are given up (the caller keeps the
/// condition opaque).
const DNF_MAX: usize = 48;

/// A disjunction of conjunctions; the empty one is false.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub(crate) struct Dnf(pub BTreeSet<Conj>);

impl Dnf {
    // TRLC-LINKS: REQ-TC-791
    pub(crate) fn never() -> Dnf {
        Dnf::default()
    }

    // TRLC-LINKS: REQ-TC-791
    pub(crate) fn always() -> Dnf {
        Dnf(BTreeSet::from([Conj::new()]))
    }

    // TRLC-LINKS: REQ-TC-791
    pub(crate) fn lit(a: Atom, pos: bool) -> Dnf {
        Dnf(BTreeSet::from([Conj::from([(a, pos)])]))
    }

    // TRLC-LINKS: REQ-TC-791
    pub(crate) fn of(b: bool) -> Dnf {
        if b {
            Dnf::always()
        } else {
            Dnf::never()
        }
    }

    // TRLC-LINKS: REQ-TC-791
    pub(crate) fn is_never(&self) -> bool {
        self.0.is_empty()
    }

    // TRLC-LINKS: REQ-TC-791
    pub(crate) fn is_always(&self) -> bool {
        self.0.iter().any(|c| c.is_empty())
    }

    // TRLC-LINKS: REQ-TC-792
    /// Whether every conjunction can have a guard row: it has a mode literal and a positive
    /// float compare.
    pub(crate) fn guardable(&self) -> bool {
        let mode = |c: &Conj| c.iter().any(|(a, _)| matches!(a, Atom::Mode(_)));
        let cmp = |c: &Conj| c.iter().any(|l| matches!(l, (Atom::Cmp(_), true)));
        self.0.iter().all(|c| mode(c) && cmp(c))
    }

    // TRLC-LINKS: REQ-TC-791
    /// Without contradictory conjunctions and conjunctions that another one implies;
    /// `None` above the size limit.
    fn norm(cs: BTreeSet<Conj>) -> Option<Dnf> {
        let sound = |c: &Conj| !c.iter().any(|(a, p)| c.contains(&(*a, !p)));
        let cs: BTreeSet<Conj> = cs.into_iter().filter(sound).collect();
        let minimal = |c: &&Conj| !cs.iter().any(|o| o.len() < c.len() && o.is_subset(c));
        let out: BTreeSet<Conj> = cs.iter().filter(minimal).cloned().collect();
        (out.len() <= DNF_MAX).then_some(Dnf(out))
    }

    // TRLC-LINKS: REQ-TC-791
    pub(crate) fn or(&self, o: &Dnf) -> Option<Dnf> {
        Dnf::norm(self.0.union(&o.0).cloned().collect())
    }

    // TRLC-LINKS: REQ-TC-791
    pub(crate) fn and(&self, o: &Dnf) -> Option<Dnf> {
        if self.0.len() * o.0.len() > DNF_MAX * DNF_MAX {
            return None;
        }
        let pairs = self.0.iter().flat_map(|x| o.0.iter().map(move |y| (x, y)));
        Dnf::norm(pairs.map(|(x, y)| x.union(y).copied().collect()).collect())
    }

    // TRLC-LINKS: REQ-TC-791
    pub(crate) fn not(&self) -> Option<Dnf> {
        let mut acc = Dnf::always();
        for c in &self.0 {
            let flipped: BTreeSet<Conj> = c.iter().map(|(a, p)| Conj::from([(*a, !p)])).collect();
            acc = acc.and(&Dnf(flipped))?;
        }
        Some(acc)
    }
}
