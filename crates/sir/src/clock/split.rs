// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The split of an exact iteration into a part computed ahead and the rest
//! (docs/design/clocking.md sections 4.6 and 4.7, REQ-TC-835).
//!
//! With lane pairs across iterations a block of N samples runs as `A(0)`, the kernel for
//! N - 1 iterations and `C(N - 1)`, and a fired guard runs `C(k)` and `A(k + 1)`: A is the
//! leading units' part of an iteration (it stores their words and hands values to C in
//! frame words), C the exact iteration without it. That is the exact program only if
//! "A, then C on the memory A left" computes what the exact iteration computes. The
//! obligation here states that on the lifted equations, for any state words and outside
//! values; without a part ahead it holds by identity (both sides are the same nodes).

use super::expr::{Dag, Id, Key, Node};
use super::lift::Lifted;
use super::table::{self, Ob, Sink};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// The part of an iteration that is computed ahead (A).
#[derive(Clone, Debug, Default)]
pub(crate) struct Split {
    /// The words A stores, with the nodes of the values it stores.
    pub stores: BTreeMap<Key, Id>,
    /// The nodes whose values A hands to C in frame words (C does not compute them).
    pub frame: BTreeSet<Id>,
}

// TRLC-LINKS: REQ-TC-835
/// Whether the nodes `a` and `b` differ as words.
fn differs(ob: &mut Ob, (a, b): (Id, Id)) -> Value {
    let (mut x, mut y) = (ob.node(a), ob.node(b));
    if ob.node_ty(a) == Type::F32 {
        x = ob.push((Opcode::Bitcast, Type::I32), Imm::None, vec![x]);
        y = ob.push((Opcode::Bitcast, Type::I32), Imm::None, vec![y]);
    }
    ob.push((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Ne), vec![x, y])
}

impl Split {
    // TRLC-LINKS: REQ-TC-835
    /// Node `n` as C computes it after A ran: a frame value is A's (the node itself); a
    /// word A stored is read as A left it; everything else is computed from that.
    fn after(&self, dag: &mut Dag, n: Id, memo: &mut BTreeMap<Id, Id>) -> Id {
        if self.frame.contains(&n) {
            return n;
        }
        if let Some(m) = memo.get(&n) {
            return *m;
        }
        let m = match dag.node(n).clone() {
            Node::Prev(k) => self.stores.get(&k).copied().unwrap_or(n),
            Node::Op(i, kids) => {
                let kids = kids.iter().map(|k| self.after(dag, *k, memo)).collect();
                let i = Inst {
                    ty: Some(dag.ty(n)),
                    ..i
                };
                dag.op(&i, kids)
            }
            Node::Leaf(_) | Node::Word(_) => n,
        };
        memo.insert(n, m);
        m
    }

    // TRLC-LINKS: REQ-TC-835
    /// What the exact iteration of `lf` leaves (every stored word, every other store's
    /// address and value, the carried values) beside what "A then C" leaves, where the
    /// two are not the same node; with the equations both are nodes of.
    fn differences(&self, lf: &Lifted) -> (Dag, Vec<(Id, Id)>) {
        let mut dag = lf.dag.clone();
        let mut memo = BTreeMap::new();
        let mut pairs = Vec::new();
        for (k, next) in &lf.next {
            let got = match self.stores.get(k) {
                Some(stored) => *stored,
                None => self.after(&mut dag, *next, &mut memo),
            };
            pairs.push((*next, got));
        }
        let outs = lf.outs.iter().flat_map(|o| [o.addr, o.val]);
        for n in outs.chain(lf.carried.iter().copied()) {
            pairs.push((n, self.after(&mut dag, n, &mut memo)));
        }
        pairs.retain(|(a, b)| a != b);
        (dag, pairs)
    }

    // TRLC-LINKS: REQ-TC-835
    /// The obligation "A then C leaves a word, an output or a carried value that the exact
    /// iteration does not", for any state words, loaded samples and outside values;
    /// `None` when both sides are the same equations.
    pub(crate) fn obligation(&self, lf: &Lifted) -> Option<Function> {
        let (dag, pairs) = self.differences(lf);
        if pairs.is_empty() {
            return None;
        }
        let mut ob = Ob::new(&dag);
        // A value loaded through another pointer is any value, the same on both sides.
        let roots: Vec<Id> = pairs.iter().flat_map(|(a, b)| [*a, *b]).collect();
        for n in dag.cone(&roots) {
            if dag.args_of(n, Opcode::Load).is_some() {
                ob.free(n);
            }
        }
        let differ: Vec<Value> = pairs.iter().map(|p| differs(&mut ob, *p)).collect();
        let any = |a, b| ob.push((Opcode::Or, Type::I1), Imm::None, vec![a, b]);
        let bad = differ.into_iter().reduce(any)?;
        Some(ob.finish(bad))
    }

    // TRLC-LINKS: REQ-TC-835
    /// Whether "A then C" is the exact iteration of `lf`: by identity, or by a discharged
    /// obligation.
    pub(crate) fn holds(&self, lf: &Lifted) -> bool {
        match self.obligation(lf) {
            Some(ob) => table::proved(&ob),
            None => true,
        }
    }

    // TRLC-LINKS: REQ-TC-835
    /// The split whose part ahead stores the words of `lf` at the offsets `words` with
    /// their exact next values; C takes those values from A (it reads the stored word
    /// where the exact iteration has the value) and computes everything else.
    pub(crate) fn storing(lf: &Lifted, words: &[i64]) -> Split {
        let stores = lf.next.iter().filter(|(k, _)| words.contains(&k.1));
        let stores: BTreeMap<Key, Id> = stores.map(|(k, n)| (k.clone(), *n)).collect();
        Split {
            frame: stores.values().copied().collect(),
            stores,
        }
    }
}
