// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The residual of a clocked iteration (docs/design/clocking.md section 4.8, REQ-TC-839).
//!
//! The exact iteration as two parts: H, the hot iteration with every store it does, and R,
//! what is left to do on the memory H leaves so that the result is the exact iteration's.
//! R writes the words, other stores and carried values whose exact value is not the hot
//! one. What it computes them from is either still there (constants, outside values,
//! coefficient words, words H does not store, hot values in the words H stored them to),
//! or it is a word as the iteration found it that H has overwritten: such a word has to be
//! saved for R before H's store (a frame word of the call).
//!
//! Two ways to cut are counted. *Recompute*: R computes every operation its values need
//! from memory. *Hand over*: an operation H computes too is not computed again; the first
//! such values on the way down from R's own operations are handed over (kept in a
//! register or a frame word) unless memory has them.

use super::expr::{Id, Key, Node};
use super::lift::Lifted;
use super::plan::Plan;
use std::collections::{BTreeMap, BTreeSet};

/// What the residual of one clocked loop takes (the sizes of a design, not a rewrite).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ResidualReport {
    /// Private words the exact iteration stores, and those of them the hot path stores.
    pub exact_words: usize,
    pub hot_words: usize,
    /// Offsets of the words R writes: the exact value is not the hot value (or the hot path
    /// does not store the word).
    pub writes: Vec<i64>,
    /// Those of them the hot path stores too (R reads the hot value before it writes).
    pub rewrites: usize,
    /// Other stores (streams) and carried values whose exact value is not the hot one.
    pub outs: usize,
    pub carried: usize,
    /// Recompute: operations R computes that the hot path does not, and that it does too.
    pub own_ops: usize,
    pub shared_ops: usize,
    /// Recompute: offsets of the words R reads as the iteration found them although H
    /// stores them (frame words), and the hot values it reads back from H's words.
    pub frame: Vec<i64>,
    pub reread: usize,
    /// Hand over: hot values R's own operations read that memory does not hold after H.
    pub handed: usize,
}

/// The walk from R's roots.
struct Walk<'a> {
    plan: &'a Plan,
    /// Hot values in memory after H.
    stored: BTreeSet<Id>,
    /// What the hot path computes.
    hot: BTreeSet<Id>,
    seen: BTreeSet<Id>,
    r: ResidualReport,
    frame: BTreeSet<i64>,
}

impl Walk<'_> {
    // TRLC-LINKS: REQ-TC-839
    /// Whether H leaves the value of node `n` in memory (or it needs no memory).
    fn there(&self, n: Id) -> bool {
        match self.plan.dag.node(n) {
            Node::Leaf(_) | Node::Word(_) => true,
            Node::Prev(k) => self.stored.contains(&n) || !self.overwritten(k, n),
            Node::Op(..) => self.stored.contains(&n) || self.plan.dag.kids(n).is_empty(),
        }
    }

    // TRLC-LINKS: REQ-TC-839
    /// Whether H stores another value than `prev` (the word as found) to word `k`.
    fn overwritten(&self, k: &Key, prev: Id) -> bool {
        self.plan.stores.get(k).is_some_and(|v| *v != prev)
    }

    // TRLC-LINKS: REQ-TC-839
    /// Counts what computing node `n` from the memory after H takes.
    fn recompute(&mut self, n: Id) {
        if !self.seen.insert(n) {
            return;
        }
        let node = self.plan.dag.node(n).clone();
        match node {
            // Another word may hold it (a shift), else it is a frame word.
            Node::Prev(_) if self.stored.contains(&n) => self.r.reread += 1,
            Node::Prev(k) if self.overwritten(&k, n) => {
                self.frame.insert(k.1);
            }
            Node::Op(..) if self.stored.contains(&n) => self.r.reread += 1,
            Node::Op(_, kids) if !kids.is_empty() => {
                match self.hot.contains(&n) {
                    true => self.r.shared_ops += 1,
                    false => self.r.own_ops += 1,
                }
                kids.iter().for_each(|k| self.recompute(*k));
            }
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-839
    /// The values handed over when R computes only its own operations from `roots` on.
    fn handed(&self, roots: &[Id]) -> usize {
        let (mut seen, mut over) = (BTreeSet::new(), BTreeSet::new());
        let mut work = roots.to_vec();
        while let Some(n) = work.pop() {
            if !seen.insert(n) || self.there(n) {
                continue;
            }
            match self.hot.contains(&n) || matches!(self.plan.dag.node(n), Node::Prev(_)) {
                true => drop(over.insert(n)),
                false => work.extend_from_slice(self.plan.dag.kids(n)),
            }
        }
        over.len()
    }
}

// TRLC-LINKS: REQ-TC-839
/// The residual of the loop of `lf` with plan `plan`.
pub(crate) fn report(lf: &Lifted, plan: &Plan) -> ResidualReport {
    let differs = |(k, v): (&Key, &Id)| (plan.stores.get(k) != Some(v)).then_some((k.1, *v));
    let words: Vec<(i64, Id)> = lf.next.iter().filter_map(differs).collect();
    let outs = lf.outs.iter().zip(&plan.outs);
    let outs: Vec<[Id; 2]> = outs
        .filter(|(e, h)| (e.addr, e.val) != **h)
        .map(|(e, _)| [e.addr, e.val])
        .collect();
    let carried = lf.carried.iter().zip(&plan.carried);
    let carried: Vec<Id> = carried.filter(|(e, h)| e != h).map(|(e, _)| *e).collect();
    let mut roots: Vec<Id> = words.iter().map(|w| w.1).collect();
    roots.extend(outs.iter().flatten());
    roots.extend(&carried);
    let mut hot_roots: Vec<Id> = plan.stores.values().copied().collect();
    hot_roots.extend(plan.outs.iter().flat_map(|o| [o.0, o.1]));
    hot_roots.extend(plan.carried.iter().chain(&plan.test_vals));
    let by_word: BTreeMap<&Key, &Id> = plan.stores.iter().collect();
    let mut w = Walk {
        plan,
        stored: by_word.values().map(|v| **v).collect(),
        hot: plan.dag.cone(&hot_roots).into_iter().collect(),
        seen: BTreeSet::new(),
        r: ResidualReport {
            exact_words: lf.next.len(),
            hot_words: plan.stores.len(),
            writes: words.iter().map(|w| w.0).collect(),
            rewrites: lf
                .next
                .iter()
                .filter(|(k, v)| plan.stores.get(k).is_some_and(|h| h != *v))
                .count(),
            outs: outs.len(),
            carried: carried.len(),
            ..ResidualReport::default()
        },
        frame: BTreeSet::new(),
    };
    roots.iter().for_each(|n| w.recompute(*n));
    w.r.handed = w.handed(&roots);
    w.r.frame = w.frame.iter().copied().collect();
    w.r
}
