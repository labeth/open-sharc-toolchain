// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Lifting one iteration of a loop to equations (docs/design/clocking.md sections 2 and 2.1).
//!
//! The body of a qualifying innermost loop is acyclic. It is evaluated block by block in
//! reverse postorder on nodes of a [`Dag`]: a load of a private word (a word at a constant
//! offset of a non-escaping `noalias` parameter object) is the last value stored to it on
//! the path, or the word as the iteration found it; a join gives each block parameter and
//! each word a select chain over the conditions that distinguish its incoming edges. The
//! result is the value of every stored private word at the end of the iteration, the
//! arguments of the back edge, and the other stores in order.
//!
//! A loop declines (`None`) when the body has a call other than `call.nomem`, a volatile
//! access, a switch, a store through another pointer under a condition, a load through
//! another pointer under a condition or after such a store, a word used with two types, or
//! an access that the `noalias` facts do not separate from the private words.

use super::expr::{Dag, Id, Key};
use crate::ir::*;
use crate::loopcopy::Loop;
use crate::noalias::NoAlias;
use crate::opt::{AddrFacts, Root};
use std::collections::{BTreeMap, BTreeSet};

/// A branch condition and the edge's side of it.
pub(crate) type Lit = (Id, bool);

/// Most distinct conditions among the edges of one join.
const JOIN_CONDS_MAX: usize = 10;

/// A store through a pointer that is not a private word, done by every iteration.
#[derive(Clone, Debug)]
pub(crate) struct Out {
    /// The store instruction (flags), without operands.
    pub store: Inst,
    pub addr: Id,
    pub val: Id,
}

/// One iteration of a loop as equations.
#[derive(Clone, Debug)]
pub(crate) struct Lifted {
    pub dag: Dag,
    pub l: Loop,
    /// The body's first block (the header's target inside the loop).
    pub entry: usize,
    /// The node of every value the body defines.
    pub node_of: BTreeMap<Value, Id>,
    /// The private words the body stores: their value when the iteration ends.
    pub next: BTreeMap<Key, Id>,
    /// The type of every private word the body accesses.
    pub word_ty: BTreeMap<Key, Type>,
    /// An address of a private word that is defined outside the body, where one exists.
    pub addr: BTreeMap<Key, Value>,
    /// The arguments of the back edge, per header parameter.
    pub carried: Vec<Id>,
    /// The other stores, in program order.
    pub outs: Vec<Out>,
}

/// The lifter's state at a point of a path: the private words stored so far and the
/// conditions under which the point is reached.
#[derive(Clone, Debug, Default)]
struct Path {
    mem: BTreeMap<Key, Id>,
    cond: Vec<Lit>,
}

/// One edge into a block: the path at its source's end with the edge's condition, and
/// the nodes of its arguments.
struct Edge {
    path: Path,
    args: Vec<Id>,
}

struct Lifter<'a> {
    f: &'a Function,
    l: &'a Loop,
    facts: AddrFacts,
    na: NoAlias,
    /// Values defined in the body.
    inside: BTreeSet<Value>,
    /// The constants of the function (they are constant nodes wherever they are defined).
    consts: BTreeMap<Value, Inst>,
    out: Lifted,
    /// The path at the end of each evaluated block.
    done: BTreeMap<usize, Path>,
    /// Roots of the accesses that are not private words.
    others: BTreeSet<Root>,
    stored_other: bool,
}

// TRLC-LINKS: REQ-TC-790
/// The equations of loop `l` of `f`, if it qualifies.
pub(crate) fn lift(f: &Function, l: &Loop) -> Option<Lifted> {
    let entry = body_entry(f, l)?;
    let mut lf = Lifter::new(f, l, entry);
    let order: Vec<usize> = f
        .rpo()
        .into_iter()
        .map(|b| b.0 as usize)
        .filter(|b| l.body.contains(b) && *b != l.header)
        .collect();
    for b in &order {
        lf.block(*b)?;
    }
    lf.finish()
}

// TRLC-LINKS: REQ-TC-790
/// The header's target inside the loop, when the header only tests and leaves on the other
/// edge.
fn body_entry(f: &Function, l: &Loop) -> Option<usize> {
    crate::latch::ran_parts(f, l)?;
    let Term::CondBr(_, t, e) = &f.blocks[l.header].term else {
        return None;
    };
    let inside = [t, e]
        .into_iter()
        .find(|x| l.body.contains(&(x.block.0 as usize)))?;
    (l.exit.0 == l.header && inside.block.0 as usize != l.header).then_some(inside.block.0 as usize)
}

impl<'a> Lifter<'a> {
    // TRLC-LINKS: REQ-TC-790
    fn new(f: &'a Function, l: &'a Loop, entry: usize) -> Lifter<'a> {
        let blocks = l.body.iter().filter(|b| **b != l.header);
        let inside = blocks
            .flat_map(|b| {
                let blk = &f.blocks[*b];
                let defs = blk.insts.iter().filter_map(|i| i.result);
                blk.params.iter().copied().chain(defs)
            })
            .collect();
        let all = f.blocks.iter().flat_map(|b| b.insts.iter());
        let consts = all
            .filter(|i| i.op == Opcode::Const)
            .filter_map(|i| Some((i.result?, i.clone())))
            .collect();
        Lifter {
            f,
            l,
            consts,
            facts: AddrFacts::new(f),
            na: NoAlias::of(f),
            inside,
            out: Lifted {
                dag: Dag::default(),
                l: l.clone(),
                entry,
                node_of: BTreeMap::new(),
                next: BTreeMap::new(),
                word_ty: BTreeMap::new(),
                addr: BTreeMap::new(),
                carried: Vec::new(),
                outs: Vec::new(),
            },
            done: BTreeMap::new(),
            others: BTreeSet::new(),
            stored_other: false,
        }
    }

    // TRLC-LINKS: REQ-TC-790
    /// The node of operand `v`: its equation, or a leaf for a value from outside the body.
    fn node(&mut self, v: Value) -> Id {
        match (self.out.node_of.get(&v), self.consts.get(&v)) {
            (Some(n), _) => *n,
            (None, Some(c)) => self.out.dag.op(c, Vec::new()),
            (None, None) => self.out.dag.leaf(v, self.f.ty(v)),
        }
    }

    // TRLC-LINKS: REQ-TC-790
    /// Whether `k` is a private word.
    fn private(&self, k: &Key) -> bool {
        self.na.separates(k, 1, &Root::Sym(String::new()))
    }

    // TRLC-LINKS: REQ-TC-790
    /// Evaluates block `b`: its parameters and entry path from its incoming edges, then
    /// its instructions.
    fn block(&mut self, b: usize) -> Option<()> {
        let mut path = self.enter(b)?;
        let f = self.f;
        for i in &f.blocks[b].insts {
            self.inst(i, &mut path)?;
        }
        if matches!(
            f.blocks[b].term,
            Term::Switch(..) | Term::Ret(_) | Term::Unreachable
        ) {
            return None;
        }
        self.done.insert(b, path);
        Some(())
    }

    // TRLC-LINKS: REQ-TC-790
    /// The edges into `b` from evaluated blocks (for the entry block: the header's).
    fn edges(&mut self, b: usize) -> Vec<Edge> {
        let srcs: Vec<usize> = self.l.body.iter().copied().collect();
        let mut es = Vec::new();
        for p in srcs {
            let Some(base) = self.end_of(p) else { continue };
            let mut into = self.leaving(p);
            into.retain(|(_, t)| t.block.0 as usize == b);
            es.extend(into.iter().map(|(lit, t)| self.edge(&base, (*lit, t))));
        }
        es
    }

    // TRLC-LINKS: REQ-TC-790
    /// The path at the end of block `p` (empty for the header), if it was evaluated.
    fn end_of(&self, p: usize) -> Option<Path> {
        if p == self.l.header {
            return Some(Path::default());
        }
        self.done.get(&p).cloned()
    }

    // TRLC-LINKS: REQ-TC-790
    /// The edges out of block `p`: each target with the literal its edge adds (none for a
    /// plain branch and for the header's test).
    fn leaving(&mut self, p: usize) -> Vec<(Option<Lit>, Target)> {
        let f = self.f;
        match &f.blocks[p].term {
            Term::Br(t) => vec![(None, t.clone())],
            Term::CondBr(_, t, e) if p == self.l.header => {
                vec![(None, t.clone()), (None, e.clone())]
            }
            Term::CondBr(c, t, e) => {
                let n = self.node(*c);
                vec![(Some((n, true)), t.clone()), (Some((n, false)), e.clone())]
            }
            _ => Vec::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-790
    /// The edge that extends path `base` by `lit` and carries `t`'s arguments.
    fn edge(&mut self, base: &Path, (lit, t): (Option<Lit>, &Target)) -> Edge {
        let mut path = base.clone();
        path.cond.extend(lit);
        path.cond.sort_unstable();
        path.cond.dedup();
        let args = t.args.iter().map(|a| self.node(*a)).collect();
        Edge { path, args }
    }

    // TRLC-LINKS: REQ-TC-790
    /// The path at the start of `b`, with `b`'s parameters bound.
    fn enter(&mut self, b: usize) -> Option<Path> {
        let es = self.edges(b);
        let first = es.first()?;
        let common: Vec<Lit> = first
            .path
            .cond
            .iter()
            .copied()
            .filter(|l| es.iter().all(|e| e.path.cond.contains(l)))
            .collect();
        let rest: Vec<Vec<Lit>> = es
            .iter()
            .map(|e| {
                let keep = |l: &&Lit| !common.contains(l);
                e.path.cond.iter().filter(keep).copied().collect()
            })
            .collect();
        if !exhaustive(&rest) {
            return None;
        }
        let params = self.f.blocks[b].params.clone();
        for (k, p) in params.iter().enumerate() {
            let vals: Vec<Id> = es.iter().map(|e| e.args[k]).collect();
            let n = self.merge(&vals, &rest);
            self.out.node_of.insert(*p, n);
        }
        let mem = self.merge_mem(&es, &rest)?;
        Some(Path { mem, cond: common })
    }

    // TRLC-LINKS: REQ-TC-790
    /// The words stored on any of the edges `es`, each with its value at the join.
    fn merge_mem(&mut self, es: &[Edge], rest: &[Vec<Lit>]) -> Option<BTreeMap<Key, Id>> {
        let keys: BTreeSet<Key> = es.iter().flat_map(|e| e.path.mem.keys().cloned()).collect();
        let mut mem = BTreeMap::new();
        for k in keys {
            let ty = *self.out.word_ty.get(&k)?;
            let old = self.out.dag.prev(&k, ty);
            let vals: Vec<Id> = es
                .iter()
                .map(|e| e.path.mem.get(&k).copied().unwrap_or(old))
                .collect();
            mem.insert(k, self.merge(&vals, rest));
        }
        Some(mem)
    }

    // TRLC-LINKS: REQ-TC-790
    /// The value that is `vals[j]` on the edge with the conditions `rest[j]`.
    fn merge(&mut self, vals: &[Id], rest: &[Vec<Lit>]) -> Id {
        let last = vals.len() - 1;
        let mut acc = vals[last];
        for j in (0..last).rev() {
            if vals[j] != acc {
                acc = self.pick(&rest[j], vals[j], acc);
            }
        }
        acc
    }

    // TRLC-LINKS: REQ-TC-790
    /// `a` when all of `lits` hold, else `b`.
    fn pick(&mut self, lits: &[Lit], a: Id, b: Id) -> Id {
        let ty = self.out.dag.ty(a);
        let sel = (Opcode::Select, ty);
        match lits {
            [(c, true)] => self.out.dag.plain(sel, Imm::None, vec![*c, a, b]),
            [(c, false)] => self.out.dag.plain(sel, Imm::None, vec![*c, b, a]),
            _ => {
                let c = self.all(lits);
                self.out.dag.plain(sel, Imm::None, vec![c, a, b])
            }
        }
    }

    // TRLC-LINKS: REQ-TC-790
    /// The conjunction of `lits` as an `i1` node.
    fn all(&mut self, lits: &[Lit]) -> Id {
        let dag = &mut self.out.dag;
        let (zero, one) = (dag.konst(Type::I1, 0), dag.konst(Type::I1, 1));
        let mut acc = one;
        for (c, pos) in lits {
            let lit = if *pos {
                *c
            } else {
                dag.plain((Opcode::Select, Type::I1), Imm::None, vec![*c, zero, one])
            };
            acc = if acc == one {
                lit
            } else {
                dag.plain((Opcode::And, Type::I1), Imm::None, vec![acc, lit])
            };
        }
        acc
    }

    // TRLC-LINKS: REQ-TC-790
    /// Evaluates instruction `i` on `path`.
    fn inst(&mut self, i: &Inst, path: &mut Path) -> Option<()> {
        let fixed = matches!(i.op, Opcode::Stack | Opcode::CallInd | Opcode::Intrin);
        match i.op {
            Opcode::Load => self.load(i, path),
            Opcode::Store => self.store(i, path),
            Opcode::Call if i.flags.nomem => self.pure(i),
            _ if fixed || i.op.has_side_effects() => None,
            _ => self.pure(i),
        }
    }

    // TRLC-LINKS: REQ-TC-790
    /// A pure instruction: its node.
    fn pure(&mut self, i: &Inst) -> Option<()> {
        let r = i.result?;
        i.ty?;
        let args = i.args.iter().map(|a| self.node(*a)).collect();
        let n = self.out.dag.op(i, args);
        self.out.node_of.insert(r, n);
        Some(())
    }

    // TRLC-LINKS: REQ-TC-790
    /// Notes the type and an outside address of private word `k`; `None` on a second type
    /// or a type of more than one word.
    fn word(&mut self, k: &Key, (addr, ty): (Value, Type)) -> Option<()> {
        if ty.words() != 1 || matches!(ty, Type::Ptr(_) | Type::Circ(_)) {
            return None;
        }
        if !self.inside.contains(&addr) {
            self.out.addr.entry(k.clone()).or_insert(addr);
        }
        (*self.out.word_ty.entry(k.clone()).or_insert(ty) == ty).then_some(())
    }

    // TRLC-LINKS: REQ-TC-790
    fn load(&mut self, i: &Inst, path: &mut Path) -> Option<()> {
        let (r, ty, a) = (i.result?, i.ty?, *i.args.first()?);
        if i.flags.vol {
            return None;
        }
        let k = self.facts.key_of(a);
        let n = if self.private(&k) {
            self.word(&k, (a, ty))?;
            match path.mem.get(&k) {
                Some(n) => *n,
                None => self.out.dag.prev(&k, ty),
            }
        } else {
            if self.stored_other || !path.cond.is_empty() {
                return None;
            }
            self.others.insert(k.0);
            let an = self.node(a);
            self.out.dag.op(i, vec![an])
        };
        self.out.node_of.insert(r, n);
        Some(())
    }

    // TRLC-LINKS: REQ-TC-790
    fn store(&mut self, i: &Inst, path: &mut Path) -> Option<()> {
        let (a, v) = (*i.args.first()?, *i.args.get(1)?);
        if i.flags.vol {
            return None;
        }
        let k = self.facts.key_of(a);
        let vn = self.node(v);
        if self.private(&k) {
            self.word(&k, (a, self.f.ty(v)))?;
            path.mem.insert(k, vn);
            return Some(());
        }
        if !path.cond.is_empty() {
            return None;
        }
        self.others.insert(k.0);
        self.stored_other = true;
        let addr = self.node(a);
        let store = Inst {
            args: Vec::new(),
            ..i.clone()
        };
        self.out.outs.push(Out {
            store,
            addr,
            val: vn,
        });
        Some(())
    }

    // TRLC-LINKS: REQ-TC-790
    /// The result, when the one latch is reached by every iteration and no other access can
    /// touch a private word.
    fn finish(mut self) -> Option<Lifted> {
        let f = self.f;
        let header = Block(self.l.header as u32);
        let back_edge = |b: &usize| {
            f.blocks[*b]
                .term
                .targets()
                .iter()
                .any(|t| t.block == header)
        };
        let latches: Vec<usize> = self.done.keys().copied().filter(back_edge).collect();
        let [latch] = latches[..] else {
            return None;
        };
        let Term::Br(back) = &f.blocks[latch].term else {
            return None;
        };
        let path = &self.done[&latch];
        if !path.cond.is_empty() {
            return None;
        }
        let (mem, args) = (path.mem.clone(), back.args.clone());
        self.out.carried = args.iter().map(|a| self.node(*a)).collect();
        self.out.next = mem;
        let apart = self
            .out
            .word_ty
            .keys()
            .all(|k| self.others.iter().all(|r| self.na.separates(k, 1, r)));
        apart.then_some(self.out)
    }
}

// TRLC-LINKS: REQ-TC-790
/// Whether every assignment of the conditions satisfies one of the conjunctions `rest`
/// (the edges of a join cover every way to reach it).
fn exhaustive(rest: &[Vec<Lit>]) -> bool {
    let conds: BTreeSet<Id> = rest.iter().flatten().map(|l| l.0).collect();
    let conds: Vec<Id> = conds.into_iter().collect();
    if conds.len() > JOIN_CONDS_MAX {
        return false;
    }
    (0u32..1 << conds.len()).all(|bits| {
        let holds = |l: &Lit| {
            let k = conds.iter().position(|c| *c == l.0).unwrap_or(0);
            (bits >> k & 1 == 1) == l.1
        };
        rest.iter().any(|r| r.iter().all(holds))
    })
}
