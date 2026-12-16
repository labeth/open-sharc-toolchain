// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The equation store of the clocking pass: hash-consed nodes for the values of one loop
//! iteration (docs/design/clocking.md section 2).
//!
//! A node is a value defined outside the body, a memory word as the iteration finds it, or a
//! pure operation on nodes. Equal nodes have equal ids, and an operand's id is always below
//! its user's, so increasing id order is a topological order.

use crate::ir::*;
use crate::opt::Root;
use std::collections::BTreeMap;

/// A node id of a [`Dag`].
pub(crate) type Id = u32;

/// A memory word: root and constant word offset of its address.
pub(crate) type Key = (Root, i64);

/// One node of the equation store.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Node {
    /// A value defined outside the loop body (an invariant, or a value of the header).
    Leaf(Value),
    /// The word as the iteration finds it.
    Prev(Key),
    /// A carried coefficient word of the difference tests (its index over all tests): a
    /// value the hot path reads and only the cold path changes.
    Word(u32),
    /// A pure operation: the instruction without result and operands, and its operand nodes.
    Op(Inst, Vec<Id>),
}

/// The ordered form of a node, for the index.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum NodeKey {
    Leaf(Value),
    Prev(Key),
    Word(u32),
    Op(String, Vec<Id>),
}

/// Hash-consed nodes with their types.
#[derive(Clone, Debug, Default)]
pub(crate) struct Dag {
    nodes: Vec<Node>,
    types: Vec<Type>,
    index: BTreeMap<NodeKey, Id>,
}

impl Dag {
    // TRLC-LINKS: REQ-TC-790
    /// The id of `node` (of type `ty`), added if new.
    fn intern(&mut self, key: NodeKey, node: Node, ty: Type) -> Id {
        if let Some(id) = self.index.get(&key) {
            return *id;
        }
        let id = self.nodes.len() as Id;
        self.nodes.push(node);
        self.types.push(ty);
        self.index.insert(key, id);
        id
    }

    // TRLC-LINKS: REQ-TC-790
    /// The node of a value defined outside the body.
    pub(crate) fn leaf(&mut self, v: Value, ty: Type) -> Id {
        self.intern(NodeKey::Leaf(v), Node::Leaf(v), ty)
    }

    // TRLC-LINKS: REQ-TC-790
    /// The node of word `k` as the iteration finds it.
    pub(crate) fn prev(&mut self, k: &Key, ty: Type) -> Id {
        self.intern(NodeKey::Prev(k.clone()), Node::Prev(k.clone()), ty)
    }

    // TRLC-LINKS: REQ-TC-1005
    /// The node of word `k` as the iteration finds it, if the store has one.
    pub(crate) fn find_prev(&self, k: &Key) -> Option<Id> {
        self.index.get(&NodeKey::Prev(k.clone())).copied()
    }

    // TRLC-LINKS: REQ-TC-796
    /// The node of carried word `ix`, of type `ty` (a coefficient word is a float).
    pub(crate) fn word(&mut self, ix: u32, ty: Type) -> Id {
        self.intern(NodeKey::Word(ix), Node::Word(ix), ty)
    }

    // TRLC-LINKS: REQ-TC-790
    /// The node of the pure instruction `i` applied to `args` (the result and operands of
    /// `i` itself are ignored).
    pub(crate) fn op(&mut self, i: &Inst, args: Vec<Id>) -> Id {
        let shape = Inst {
            result: None,
            args: Vec::new(),
            ..i.clone()
        };
        let text = format!(
            "{:?} {:?} {:?} {:?}",
            shape.op, shape.ty, shape.flags, shape.imm
        );
        let ty = shape.ty.expect("clock: a pure operation has a result type");
        self.intern(NodeKey::Op(text, args.clone()), Node::Op(shape, args), ty)
    }

    // TRLC-LINKS: REQ-TC-790
    /// A plain operation `op` of type `ty` on `args`.
    pub(crate) fn plain(&mut self, (op, ty): (Opcode, Type), imm: Imm, args: Vec<Id>) -> Id {
        let i = Inst {
            result: None,
            ty: Some(ty),
            op,
            flags: Flags::default(),
            imm,
            args: Vec::new(),
        };
        self.op(&i, args)
    }

    // TRLC-LINKS: REQ-TC-790
    /// The integer constant `n` of type `ty`.
    pub(crate) fn konst(&mut self, ty: Type, n: i64) -> Id {
        self.plain((Opcode::Const, ty), Imm::Int(n), Vec::new())
    }

    // TRLC-LINKS: REQ-TC-790
    pub(crate) fn node(&self, id: Id) -> &Node {
        &self.nodes[id as usize]
    }

    // TRLC-LINKS: REQ-TC-790
    pub(crate) fn ty(&self, id: Id) -> Type {
        self.types[id as usize]
    }

    // TRLC-LINKS: REQ-TC-790
    /// Number of nodes.
    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }

    // TRLC-LINKS: REQ-TC-790
    /// Opcode and operands of an operation node.
    pub(crate) fn as_op(&self, id: Id) -> Option<(&Inst, &[Id])> {
        match self.node(id) {
            Node::Op(i, a) => Some((i, a.as_slice())),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-790
    /// The operands of `id` if it is an operation `op`.
    pub(crate) fn args_of(&self, id: Id, op: Opcode) -> Option<&[Id]> {
        self.as_op(id).filter(|(i, _)| i.op == op).map(|(_, a)| a)
    }

    // TRLC-LINKS: REQ-TC-790
    /// The value of an integer constant node.
    pub(crate) fn const_of(&self, id: Id) -> Option<i64> {
        match self.as_op(id) {
            Some((i, _)) if i.op == Opcode::Const => match i.imm {
                Imm::Int(n) => Some(n),
                _ => None,
            },
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-790
    /// The operand nodes of `id` (none for leaves and words).
    pub(crate) fn kids(&self, id: Id) -> &[Id] {
        self.as_op(id).map_or(&[], |(_, a)| a)
    }

    // TRLC-LINKS: REQ-TC-790
    /// The nodes `roots` are computed from, themselves included, in increasing id order.
    pub(crate) fn cone(&self, roots: &[Id]) -> Vec<Id> {
        let mut seen = vec![false; self.len()];
        let mut work: Vec<Id> = roots.to_vec();
        while let Some(n) = work.pop() {
            if !std::mem::replace(&mut seen[n as usize], true) {
                work.extend_from_slice(self.kids(n));
            }
        }
        (0..self.len() as Id)
            .filter(|n| seen[*n as usize])
            .collect()
    }

    // TRLC-LINKS: REQ-TC-864
    /// Node `n` one iteration later, in terms of this iteration: every word is its value
    /// in `next` (a word not there keeps its value). `None` when `n` reads something whose
    /// later value is not known: a leaf that is not `fixed`, a coefficient word, a load
    /// of other memory.
    pub(crate) fn later(
        &mut self,
        n: Id,
        next: &BTreeMap<Key, Id>,
        fixed: &dyn Fn(Value) -> bool,
    ) -> Option<Id> {
        self.later_in(n, (next, fixed), &mut BTreeMap::new())
    }

    // TRLC-LINKS: REQ-TC-864
    fn later_in(
        &mut self,
        n: Id,
        how: (&BTreeMap<Key, Id>, &dyn Fn(Value) -> bool),
        memo: &mut BTreeMap<Id, Option<Id>>,
    ) -> Option<Id> {
        if let Some(r) = memo.get(&n) {
            return *r;
        }
        let r = match self.node(n).clone() {
            Node::Leaf(v) => how.1(v).then_some(n),
            Node::Prev(k) => Some(how.0.get(&k).copied().unwrap_or(n)),
            Node::Word(_) => None,
            Node::Op(i, _) if i.op == Opcode::Load => None,
            Node::Op(i, args) => {
                let later: Option<Vec<Id>> =
                    args.iter().map(|a| self.later_in(*a, how, memo)).collect();
                later.map(|a| if a == args { n } else { self.op(&i, a) })
            }
        };
        memo.insert(n, r);
        r
    }

    // TRLC-LINKS: REQ-TC-790
    /// Node `id` as text, operands to depth `depth` (for traces).
    pub(crate) fn show(&self, id: Id, depth: u32) -> String {
        match self.node(id) {
            Node::Leaf(v) => format!("%{}", v.0),
            Node::Prev(k) => format!("w{}", k.1),
            Node::Word(ix) => format!("c{ix}"),
            Node::Op(i, _) if i.op == Opcode::Const => format!("{:?}", i.imm),
            Node::Op(i, a) if depth == 0 => format!("n{id}:{}/{}", i.op.name(), a.len()),
            Node::Op(i, a) => {
                let kids: Vec<String> = a.iter().map(|k| self.show(*k, depth - 1)).collect();
                let cond = match &i.imm {
                    Imm::Cond(c) => format!(".{}", c.name()),
                    _ => String::new(),
                };
                format!("{}{cond}({})", i.op.name(), kids.join(", "))
            }
        }
    }
}
