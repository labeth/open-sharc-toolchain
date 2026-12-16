// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Lane classes of a clocked loop's hot equations (docs/design/clocking.md section 4.3,
//! REQ-TC-798): the first stage of the kernel description producer.
//!
//! The words the hot path stores form a dependence graph (a word's next value reads other
//! words as the iteration finds them). Its strongly connected components are the
//! *recursion cores*. Every operation of the hot values belongs to one **unit**: the core
//! whose next values need it first, a *shared* unit when several independent cores need it,
//! or a *tail* when no core does (outputs, test variables). Two units are in one **class**
//! when they are the same term graph up to constants, their own words and a consistent
//! renaming of what they read from outside (anti-unification against the class's first
//! unit, operand order kept, so pairing changes no operation). Units of a class are
//! **paired** into the two lanes of a SIMD kernel; a constant position becomes a table
//! entry with one value per lane, a word position a pair of words that the kernel reads as
//! neighbours.
//!
//! Nothing here changes the program: the result describes the equations.

use super::expr::{Dag, Id, Key, Node};
use super::plan::Plan;
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Most words of a core whose orders are tried when two cores are matched.
const PERMUTED_MAX: usize = 5;

/// What a unit is built around.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Kind {
    /// A recursion core (its index): the words of one strongly connected component.
    Core(usize),
    /// Operations that several independent cores (indices) need.
    Shared(Vec<usize>),
    /// Operations no core needs, by the tail values (outputs and difference tests, numbered
    /// in the order of the hot values) that need them: one tail value's own operations, or
    /// operations several share.
    Tail(Vec<usize>),
}

/// A unit: operations (increasing node order) that are scheduled as one lane.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Unit {
    pub kind: Kind,
    pub ops: Vec<Id>,
    /// The nodes the match starts from: next values of a core's words in word order, else
    /// the operations used outside the unit.
    pub roots: Vec<Id>,
    /// Per root of a core: the node of its word as the iteration finds it, if anything
    /// reads it.
    pub words: Vec<Option<Id>>,
}

/// Units, their classes and the lane pairs.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Lanes {
    pub units: Vec<Unit>,
    /// Per unit: the first unit of its class, and the map from that unit's nodes
    /// (operations, constants, words, outside values) to this unit's.
    pub class: Vec<(usize, BTreeMap<Id, Id>)>,
    /// Lane x unit and its lane y partner.
    pub pairs: Vec<(usize, Option<usize>)>,
    /// Lane x units of skew pairs ([`Lanes::skewed`]): they run iteration n + 1 while
    /// their partners and every other unit run n.
    pub ahead: BTreeSet<usize>,
}

/// The hot equations with what the unit builder needs to know about nodes.
struct Eqs<'a> {
    dag: &'a Dag,
    /// Words the hot path stores, with the core each belongs to.
    core_of: BTreeMap<Key, usize>,
    /// Per operation node: its unit.
    unit_of: BTreeMap<Id, usize>,
}

// TRLC-LINKS: REQ-TC-798
/// Whether `n` is an operation a kernel computes (not a constant).
fn computed(dag: &Dag, n: Id) -> bool {
    dag.as_op(n).is_some_and(|(i, _)| i.op != Opcode::Const)
}

// TRLC-LINKS: REQ-TC-832
/// Whether `n` is an operation of a unit: computed, and no stream read or its address (a
/// unit reads a stream sample as an outside value, so a filter on the input is of the
/// class of the same filter on a computed value).
fn unit_op(dag: &Dag, n: Id) -> bool {
    let access = |i: &Inst| matches!(i.op, Opcode::Load | Opcode::PtrAdd);
    computed(dag, n) && !dag.as_op(n).is_some_and(|(i, _)| access(i))
}

/// The words the hot path stores, numbered in key order.
struct Words {
    ix: BTreeMap<Key, usize>,
    /// Per word: its hot next value.
    next: Vec<Id>,
}

impl Words {
    // TRLC-LINKS: REQ-TC-798
    fn new(plan: &Plan) -> Words {
        let ix = plan.stores.keys().cloned().zip(0..).collect();
        let next = plan.stores.values().copied().collect();
        Words { ix, next }
    }

    // TRLC-LINKS: REQ-TC-798
    /// The stored words `roots` are computed from, as the iteration finds them.
    fn read(&self, dag: &Dag, roots: &[Id]) -> BTreeSet<usize> {
        let read = |n: Id| match dag.node(n) {
            Node::Prev(k) => self.ix.get(k).copied(),
            _ => None,
        };
        dag.cone(roots).into_iter().filter_map(read).collect()
    }

    // TRLC-LINKS: REQ-TC-798
    /// The next values of `words`.
    fn nexts(&self, words: &[usize]) -> Vec<Id> {
        words.iter().map(|w| self.next[*w]).collect()
    }
}

/// Tarjan's algorithm over words; components come out dependences first.
struct Scc<'a> {
    deps: &'a [BTreeSet<usize>],
    index: BTreeMap<usize, usize>,
    low: BTreeMap<usize, usize>,
    stack: Vec<usize>,
    on: BTreeSet<usize>,
    out: Vec<Vec<usize>>,
}

impl Scc<'_> {
    // TRLC-LINKS: REQ-TC-798
    fn visit(&mut self, v: usize) {
        let at = self.index.len();
        self.index.insert(v, at);
        self.low.insert(v, at);
        self.stack.push(v);
        self.on.insert(v);
        let deps = self.deps;
        for w in &deps[v] {
            if !self.index.contains_key(w) {
                self.visit(*w);
                self.lower(v, self.low[w]);
            } else if self.on.contains(w) {
                self.lower(v, self.index[w]);
            }
        }
        if self.low[&v] == self.index[&v] {
            self.pop_component(v);
        }
    }

    // TRLC-LINKS: REQ-TC-798
    fn lower(&mut self, v: usize, to: usize) {
        let l = self.low.get_mut(&v).expect("visited");
        *l = (*l).min(to);
    }

    // TRLC-LINKS: REQ-TC-798
    fn pop_component(&mut self, v: usize) {
        let mut c = Vec::new();
        while let Some(w) = self.stack.pop() {
            self.on.remove(&w);
            c.push(w);
            if w == v {
                break;
            }
        }
        c.sort_unstable();
        self.out.push(c);
    }
}

// TRLC-LINKS: REQ-TC-798
/// The recursion cores of the stored words: components of "next value reads", dependences
/// first.
fn cores(dag: &Dag, words: &Words) -> Vec<Vec<usize>> {
    let deps: Vec<BTreeSet<usize>> = words.next.iter().map(|n| words.read(dag, &[*n])).collect();
    let mut s = Scc {
        deps: &deps,
        index: BTreeMap::new(),
        low: BTreeMap::new(),
        stack: Vec::new(),
        on: BTreeSet::new(),
        out: Vec::new(),
    };
    for k in 0..deps.len() {
        if !s.index.contains_key(&k) {
            s.visit(k);
        }
    }
    s.out
}

// TRLC-LINKS: REQ-TC-798
/// The nodes the hot path computes besides the back edge and the addresses: stored values,
/// output values and the variables of the difference tests.
fn hot_values(plan: &Plan) -> Vec<Id> {
    let mut roots: Vec<Id> = plan.stores.values().copied().collect();
    roots.extend(plan.outs.iter().map(|(_, v)| *v));
    roots.extend(&plan.test_vals);
    roots
}

/// The cores with the core of every word.
struct Cores {
    words: Words,
    cores: Vec<Vec<usize>>,
    of_word: Vec<usize>,
}

impl Cores {
    // TRLC-LINKS: REQ-TC-798
    fn new(plan: &Plan) -> Cores {
        let words = Words::new(plan);
        let cores = cores(&plan.dag, &words);
        let mut of_word = vec![0; words.next.len()];
        for (c, ws) in cores.iter().enumerate() {
            for w in ws {
                of_word[*w] = c;
            }
        }
        Cores {
            words,
            cores,
            of_word,
        }
    }

    // TRLC-LINKS: REQ-TC-798
    /// The cores `roots` read words of.
    fn read(&self, dag: &Dag, roots: &[Id]) -> BTreeSet<usize> {
        let ws = self.words.read(dag, roots);
        ws.into_iter().map(|w| self.of_word[w]).collect()
    }

    // TRLC-LINKS: REQ-TC-798
    /// Per core: the cores it reads, itself included (transitively; cores are in
    /// dependence order).
    fn reach(&self, dag: &Dag) -> Vec<BTreeSet<usize>> {
        let mut reach: Vec<BTreeSet<usize>> = Vec::new();
        for (c, ws) in self.cores.iter().enumerate() {
            let read = self.read(dag, &self.words.nexts(ws));
            let below = read.iter().filter(|d| **d != c);
            let mut r: BTreeSet<usize> = below.flat_map(|d| reach[*d].iter().copied()).collect();
            r.insert(c);
            reach.push(r);
        }
        reach
    }

    // TRLC-LINKS: REQ-TC-798
    /// Per node of the cores' next values: the cores that need it.
    fn needs(&self, dag: &Dag) -> BTreeMap<Id, BTreeSet<usize>> {
        let mut needs: BTreeMap<Id, BTreeSet<usize>> = BTreeMap::new();
        for (c, ws) in self.cores.iter().enumerate() {
            for n in dag.cone(&self.words.nexts(ws)) {
                needs.entry(n).or_default().insert(c);
            }
        }
        needs
    }
}

// TRLC-LINKS: REQ-TC-798
/// The members of `set` that read no other member.
fn least(set: &BTreeSet<usize>, reach: &[BTreeSet<usize>]) -> Vec<usize> {
    let below = |c: usize| set.iter().any(|d| *d != c && reach[c].contains(d));
    set.iter().copied().filter(|c| !below(*c)).collect()
}

// TRLC-LINKS: REQ-TC-798
/// Per operation no core needs: the tail values (hot values that are no core's, numbered
/// in their order) that need it.
fn tail_needs(plan: &Plan, needs: &BTreeMap<Id, BTreeSet<usize>>) -> BTreeMap<Id, Vec<usize>> {
    let dag = &plan.dag;
    let mut roots: Vec<Id> = hot_values(plan);
    roots.retain(|r| !needs.contains_key(r));
    let first = |k: usize, r: &Id| roots[..k].iter().all(|q| q != r);
    let distinct = roots.iter().enumerate().filter(|(k, r)| first(*k, r));
    let mut tails: BTreeMap<Id, Vec<usize>> = BTreeMap::new();
    for (k, (_, r)) in distinct.enumerate() {
        let own = dag.cone(&[*r]);
        for n in own.into_iter().filter(|n| !needs.contains_key(n)) {
            tails.entry(n).or_default().push(k);
        }
    }
    tails
}

// TRLC-LINKS: REQ-TC-798
/// The unit kind of every operation of the hot values.
fn owners(plan: &Plan, cs: &Cores) -> BTreeMap<Id, Kind> {
    let dag = &plan.dag;
    let reach = cs.reach(dag);
    let needs = cs.needs(dag);
    let tails = tail_needs(plan, &needs);
    let kind = |n: Id| match needs.get(&n).map(|set| least(set, &reach)) {
        Some(first) if first.len() == 1 => Kind::Core(first[0]),
        Some(many) => Kind::Shared(many),
        None => Kind::Tail(tails.get(&n).cloned().unwrap_or_default()),
    };
    let ops = dag.cone(&hot_values(plan));
    let ops = ops.into_iter().filter(|n| unit_op(dag, *n));
    ops.map(|n| (n, kind(n))).collect()
}

// TRLC-LINKS: REQ-TC-798
/// The units of the hot values of `plan`: every core (dependence order), then the shared
/// units and tails that have operations; and the core of every stored word.
fn units(plan: &Plan) -> (Vec<Unit>, BTreeMap<Key, usize>) {
    let cs = Cores::new(plan);
    let kinds = owners(plan, &cs);
    let mut ops: BTreeMap<Kind, Vec<Id>> = BTreeMap::new();
    for (n, k) in &kinds {
        ops.entry(k.clone()).or_default().push(*n);
    }
    let mut units: Vec<Unit> = Vec::new();
    let keys: Vec<&Key> = cs.words.ix.keys().collect();
    let dag = &plan.dag;
    let word_node = |n: Id| match dag.node(n) {
        Node::Prev(k) => Some((k.clone(), n)),
        _ => None,
    };
    let prev: BTreeMap<Key, Id> = (0..dag.len() as Id).filter_map(word_node).collect();
    for (c, ws) in cs.cores.iter().enumerate() {
        let kind = Kind::Core(c);
        let roots = cs.words.nexts(ws);
        let ops = ops.remove(&kind).unwrap_or_default();
        let words = ws.iter().map(|w| prev.get(keys[*w]).copied()).collect();
        units.push(Unit {
            kind,
            ops,
            roots,
            words,
        });
    }
    for (kind, ops) in ops {
        units.push(Unit {
            kind,
            ops,
            roots: Vec::new(),
            words: Vec::new(),
        });
    }
    let core_of = cs.words.ix.iter().map(|(k, w)| (k.clone(), cs.of_word[*w]));
    (units, core_of.collect())
}

// TRLC-LINKS: REQ-TC-798
/// Sets the roots of the units that are no cores: operations used by another unit or by
/// nothing in their own.
fn outer_roots(dag: &Dag, units: &mut [Unit], unit_of: &BTreeMap<Id, usize>) {
    let uses = unit_of
        .iter()
        .flat_map(|(n, u)| dag.kids(*n).iter().map(move |k| (*k, *u)));
    let (inside, outside): (Vec<_>, Vec<_>) = uses.partition(|(k, u)| unit_of.get(k) == Some(u));
    let inside: BTreeSet<Id> = inside.into_iter().map(|x| x.0).collect();
    let outside: BTreeSet<Id> = outside.into_iter().map(|x| x.0).collect();
    let root = |n: &&Id| outside.contains(n) || !inside.contains(n);
    for u in units
        .iter_mut()
        .filter(|u| !matches!(u.kind, Kind::Core(..)))
    {
        u.roots = u.ops.iter().filter(root).copied().collect();
    }
}

/// What a node is to a unit when two units are matched.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Role {
    /// An operation of the unit.
    Inner,
    /// A constant, a value from before the loop or a word the hot path never stores: a
    /// table entry.
    Fixed,
    /// A word of the unit's own core.
    Own,
    /// An operation or a word of another unit.
    Outer,
}

impl Eqs<'_> {
    // TRLC-LINKS: REQ-TC-798
    fn role(&self, n: Id, unit: usize) -> Role {
        match self.dag.node(n) {
            Node::Op(..) if self.unit_of.get(&n) == Some(&unit) => Role::Inner,
            Node::Op(..) if computed(self.dag, n) => Role::Outer,
            Node::Prev(k) => match self.core_of.get(k) {
                Some(c) if *c == unit => Role::Own,
                Some(_) => Role::Outer,
                None => Role::Fixed,
            },
            _ => Role::Fixed,
        }
    }
}

/// An anti-unification in progress: reference nodes to candidate nodes, one to one.
struct Match<'a> {
    eqs: &'a Eqs<'a>,
    /// (reference unit, candidate unit).
    units: (usize, usize),
    to: BTreeMap<Id, Id>,
    from: BTreeMap<Id, Id>,
}

impl Match<'_> {
    // TRLC-LINKS: REQ-TC-798
    /// Binds reference node `a` to candidate node `b`; false when either is bound
    /// otherwise.
    fn bind(&mut self, a: Id, b: Id) -> bool {
        match (self.to.get(&a), self.from.get(&b)) {
            (Some(x), _) => *x == b,
            (None, Some(_)) => false,
            (None, None) => {
                self.to.insert(a, b);
                self.from.insert(b, a);
                true
            }
        }
    }

    // TRLC-LINKS: REQ-TC-798
    /// Whether unit `b`, its roots in `order`, is unit `a`: the roots match, every
    /// operation of `a` has its partner, and so have the words.
    fn whole(&mut self, (a, b): (&Unit, &Unit), order: &[Id]) -> bool {
        let roots = a.roots.iter().zip(order).all(|(x, y)| self.same(*x, *y));
        let ops = roots && a.ops.iter().all(|n| self.to.contains_key(n));
        ops && self.bind_words((a, b), order)
    }

    // TRLC-LINKS: REQ-TC-798
    /// Binds the words of core `a` to the words of core `b` whose next values matched
    /// (`order`: the roots of `b` in the order of `a`'s), so that a word no operation of
    /// its own unit reads has its partner too. False when a word is bound otherwise.
    /// Cores with one next value for two words are left as the operations bound them.
    fn bind_words(&mut self, (a, b): (&Unit, &Unit), order: &[Id]) -> bool {
        let word = |u: &Unit, r: &Id| u.roots.iter().position(|x| x == r).and_then(|i| u.words[i]);
        let unique = |u: &Unit| u.roots.iter().collect::<BTreeSet<_>>().len() == u.roots.len();
        if a.words.is_empty() || !unique(a) || !unique(b) {
            return true;
        }
        a.roots
            .iter()
            .zip(order)
            .all(|(x, y)| match (word(a, x), word(b, y)) {
                (Some(p), Some(q)) => self.bind(p, q),
                _ => true,
            })
    }

    // TRLC-LINKS: REQ-TC-798
    /// Whether candidate term `b` is reference term `a` up to constants, own words and a
    /// one-to-one renaming of outside values: same operations, same operand order.
    fn same(&mut self, a: Id, b: Id) -> bool {
        let dag = self.eqs.dag;
        let (ra, rb) = (
            self.eqs.role(a, self.units.0),
            self.eqs.role(b, self.units.1),
        );
        if ra != rb || dag.ty(a) != dag.ty(b) {
            return false;
        }
        match ra {
            // Constants need no one-to-one map: a table entry holds any two values.
            Role::Fixed => true,
            Role::Own | Role::Outer => self.bind(a, b),
            Role::Inner => self.same_op(a, b),
        }
    }

    // TRLC-LINKS: REQ-TC-798
    /// [`Match::same`] for two operations of the units.
    fn same_op(&mut self, a: Id, b: Id) -> bool {
        if let Some(x) = self.to.get(&a) {
            return *x == b;
        }
        let dag = self.eqs.dag;
        let (Some((ia, ka)), Some((ib, kb))) = (dag.as_op(a), dag.as_op(b)) else {
            return false;
        };
        let alike = (ia.op, &ia.imm, ia.flags, ka.len()) == (ib.op, &ib.imm, ib.flags, kb.len());
        alike && self.bind(a, b) && ka.iter().zip(kb).all(|(x, y)| self.same(*x, *y))
    }
}

// TRLC-LINKS: REQ-TC-798
/// The orders of `roots` that are tried against a reference: every one for few roots.
fn orders(roots: &[Id]) -> Vec<Vec<Id>> {
    if roots.len() > PERMUTED_MAX {
        return vec![roots.to_vec()];
    }
    let mut out = vec![Vec::new()];
    for _ in 0..roots.len() {
        let grow = |p: &Vec<Id>| {
            let rest = roots.iter().filter(|r| !p.contains(r));
            rest.map(|r| [p.as_slice(), &[*r]].concat())
                .collect::<Vec<_>>()
        };
        out = out.iter().flat_map(grow).collect();
    }
    out
}

// TRLC-LINKS: REQ-TC-798
/// The node map that makes unit `v` the reference unit `u`, if they are one term graph.
fn unify(eqs: &Eqs, units: &[Unit], (u, v): (usize, usize)) -> Option<BTreeMap<Id, Id>> {
    let (a, b) = (&units[u], &units[v]);
    let same_kind = std::mem::discriminant(&a.kind) == std::mem::discriminant(&b.kind);
    if !same_kind || a.ops.len() != b.ops.len() || a.roots.len() != b.roots.len() {
        return None;
    }
    for order in orders(&b.roots) {
        let mut m = Match {
            eqs,
            units: (u, v),
            to: BTreeMap::new(),
            from: BTreeMap::new(),
        };
        if m.whole((a, b), &order) {
            return Some(m.to);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-798
/// The class of every unit: the first unit it unifies with (itself when none before it
/// does), with the node map.
fn classes(eqs: &Eqs, units: &[Unit]) -> Vec<(usize, BTreeMap<Id, Id>)> {
    let mut class: Vec<(usize, BTreeMap<Id, Id>)> = Vec::new();
    for v in 0..units.len() {
        let refs: Vec<usize> = (0..v).filter(|u| class[*u].0 == *u).collect();
        let hit = refs
            .into_iter()
            .find_map(|u| unify(eqs, units, (u, v)).map(|m| (u, m)));
        class.push(hit.unwrap_or((v, BTreeMap::new())));
    }
    class
}

/// How a lane pair reads one outside value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Feed {
    /// The same node for both lanes: a broadcast.
    Same,
    /// The two lanes of an earlier pair, in order.
    Aligned,
    /// The two lanes of an earlier pair, exchanged.
    Crossed,
    /// Anything else: the pair is assembled from two values.
    Gathered,
}

impl Lanes {
    // TRLC-LINKS: REQ-TC-798
    /// Where node `n` of a lane y unit sits: (pair index, lane, the node of the class
    /// reference it stands for).
    fn seat(&self, eqs: &Eqs, n: Id) -> Option<(usize, bool, Id)> {
        let unit = match eqs.dag.node(n) {
            Node::Prev(k) => *eqs.core_of.get(k)?,
            _ => *eqs.unit_of.get(&n)?,
        };
        let pair = self
            .pairs
            .iter()
            .position(|(x, y)| *x == unit || *y == Some(unit))?;
        let (_, map) = &self.class[unit];
        let role = map.iter().find(|(_, b)| **b == n).map_or(n, |(a, _)| *a);
        Some((pair, self.pairs[pair].0 != unit, role))
    }

    // TRLC-LINKS: REQ-TC-798
    /// How a pair of units `(x, y)` of one class would read its outside values.
    pub(crate) fn feeds(
        &self,
        eqs_units: (&Dag, &BTreeMap<Key, usize>),
        (x, y): (usize, usize),
    ) -> Vec<Feed> {
        let eqs = self.eqs(eqs_units);
        let reference = self.class[x].0;
        let nodes = self.lane_nodes((x, y));
        let outer = nodes
            .iter()
            .filter(|(r, _, _)| eqs.role(*r, reference) == Role::Outer);
        outer.map(|(_, a, b)| self.feed(&eqs, (*a, *b))).collect()
    }

    // TRLC-LINKS: REQ-TC-798
    /// How a pair reads the outside value that is node `a` for lane x and `b` for lane y.
    fn feed(&self, eqs: &Eqs, (a, b): (Id, Id)) -> Feed {
        let (sa, sb) = (self.seat(eqs, a), self.seat(eqs, b));
        if a == b {
            // One lane of a pair for both lanes is no broadcast.
            let paired = sa.is_some_and(|(p, _, _)| self.pairs[p].1.is_some());
            return if paired { Feed::Gathered } else { Feed::Same };
        }
        match (sa, sb) {
            (Some((p, false, r)), Some((q, true, s))) if (p, r) == (q, s) => Feed::Aligned,
            (Some((p, true, r)), Some((q, false, s))) if (p, r) == (q, s) => Feed::Crossed,
            _ => Feed::Gathered,
        }
    }

    // TRLC-LINKS: REQ-TC-798
    /// Every matched node of the class of `x` and `y` (units of one class) as (node of
    /// the class reference, lane x's node, lane y's node).
    pub(crate) fn lane_nodes(&self, (x, y): (usize, usize)) -> Vec<(Id, Id, Id)> {
        let (to_x, to_y) = (&self.class[x].1, &self.class[y].1);
        let keys: BTreeSet<Id> = to_x.keys().chain(to_y.keys()).copied().collect();
        let of = |m: &BTreeMap<Id, Id>, r: Id| m.get(&r).copied().unwrap_or(r);
        keys.into_iter()
            .map(|r| (r, of(to_x, r), of(to_y, r)))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-798
    fn eqs<'a>(&self, (dag, core_of): (&'a Dag, &BTreeMap<Key, usize>)) -> Eqs<'a> {
        let mut unit_of = BTreeMap::new();
        for (u, unit) in self.units.iter().enumerate() {
            unit_of.extend(unit.ops.iter().map(|n| (*n, u)));
        }
        Eqs {
            dag,
            core_of: core_of.clone(),
            unit_of,
        }
    }

    // TRLC-LINKS: REQ-TC-798
    /// Per unit: the units whose values of the same iteration it is computed from,
    /// transitively. Two such units cannot be the lanes of one pair.
    fn unit_reach(&self, eqs: &Eqs) -> Vec<BTreeSet<usize>> {
        let direct = |u: &Unit| {
            let kids = u.ops.iter().flat_map(|n| eqs.dag.kids(*n));
            kids.filter_map(|k| eqs.unit_of.get(k).copied()).collect()
        };
        let mut reach: Vec<BTreeSet<usize>> = self.units.iter().map(direct).collect();
        loop {
            let wider: Vec<BTreeSet<usize>> = reach
                .iter()
                .map(|r| r.iter().flat_map(|v| reach[*v].iter().copied()).collect())
                .collect();
            let mut grew = false;
            for (r, w) in reach.iter_mut().zip(wider) {
                let before = r.len();
                r.extend(w);
                grew |= r.len() != before;
            }
            if !grew {
                return reach;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-798
    /// The units whose operations or words unit `u` reads.
    fn producers(&self, eqs: &Eqs, u: usize) -> BTreeSet<usize> {
        let kids = self.units[u].ops.iter().flat_map(|n| eqs.dag.kids(*n));
        let of = |k: &Id| match eqs.dag.node(*k) {
            Node::Prev(key) => eqs.core_of.get(key).copied(),
            _ => eqs.unit_of.get(k).copied(),
        };
        kids.filter_map(of).filter(|v| *v != u).collect()
    }

    // TRLC-LINKS: REQ-TC-798
    /// Whether `x` and `y` may be the lanes of one pair: one class, neither computed from
    /// the other in the same iteration.
    fn mates(&self, reach: &[BTreeSet<usize>], (x, y): (usize, usize)) -> bool {
        let class = x != y && self.class[x].0 == self.class[y].0;
        let apart = !reach[x].contains(&y) && !reach[y].contains(&x);
        class && apart
    }

    // TRLC-LINKS: REQ-TC-798
    /// The best pair of `free` units given the pairs made so far (`self.pairs`): first
    /// one whose producers are settled (paired, or without a possible partner), then the
    /// most outside values read as one register (a broadcast or an earlier pair in lane
    /// order), then the most own words that are neighbours in memory already, then unit
    /// order. Either unit may be lane x.
    fn best_pair(
        &self,
        eqs_units: (&Dag, &BTreeMap<Key, usize>),
        (free, reach): (&BTreeSet<usize>, &[BTreeSet<usize>]),
    ) -> Option<(usize, usize)> {
        let eqs = self.eqs(eqs_units);
        let open = |u: usize| free.contains(&u) && free.iter().any(|v| self.mates(reach, (u, *v)));
        let settled = |u: usize| !self.producers(&eqs, u).into_iter().any(open);
        let score = |(x, y): (usize, usize)| {
            let fs = self.feeds(eqs_units, (x, y));
            let good = |f: &&Feed| matches!(f, Feed::Same | Feed::Aligned);
            let near = neighbours(self, eqs_units, (x, y));
            let near = near.iter().filter(|(a, b)| *b == *a + 1).count();
            (
                settled(x) && settled(y),
                fs.iter().filter(good).count(),
                near,
            )
        };
        let all = free.iter().flat_map(|x| free.iter().map(move |y| (*x, *y)));
        let scored = all.filter(|p| self.mates(reach, *p)).map(|p| (score(p), p));
        // The first of the best (`max_by_key` would take the last).
        let best = scored.fold(None, |b: Option<(_, (usize, usize))>, c| match b {
            Some(b) if b.0 >= c.0 => Some(b),
            _ => Some(c),
        });
        best.map(|b| b.1)
    }

    // TRLC-LINKS: REQ-TC-831
    /// Whether the pair `(x, y)` runs as two lanes on the instance as it is laid out: its
    /// own words are neighbours in memory (lane y's follows lane x's) and no outside value
    /// has to be gathered from two registers.
    fn runs(&self, eqs_units: (&Dag, &BTreeMap<Key, usize>), pair: (usize, usize)) -> bool {
        let near = neighbours(self, eqs_units, pair);
        let fs = self.feeds(eqs_units, pair);
        near.iter().all(|(a, b)| *b == *a + 1) && !fs.contains(&Feed::Gathered)
    }

    // TRLC-LINKS: REQ-TC-831
    /// The lanes with every pair that does not run ([`Lanes::runs`]) split into two single
    /// units, until all that are left run (a split can leave a reader without its pair).
    pub(crate) fn settled(mut self, eqs_units: (&Dag, &BTreeMap<Key, usize>)) -> Lanes {
        loop {
            let bad =
                |p: &(usize, Option<usize>)| p.1.is_some_and(|y| !self.runs(eqs_units, (p.0, y)));
            let Some(k) = self.pairs.iter().position(bad) else {
                return self;
            };
            let (x, y) = self.pairs[k];
            self.pairs[k] = (x, None);
            self.pairs.extend(y.map(|y| (y, None)));
            self.pairs.sort_unstable();
        }
    }

    // TRLC-LINKS: REQ-TC-832
    /// Whether unit `u` may run one iteration ahead of the others: it is computed from
    /// stream samples, constants, its own words and words the loop never stores only (no
    /// value of the same iteration, no word of another unit), and from no coefficient
    /// word, so its hot values are the exact ones whatever the guard of an iteration says.
    fn leads(&self, eqs: &Eqs, reach: &[BTreeSet<usize>], u: usize) -> bool {
        let unit = &self.units[u];
        let core = matches!(unit.kind, Kind::Core(..)) && !unit.ops.is_empty();
        let cone = eqs.dag.cone(&unit.ops);
        let frozen = |n: &Id| matches!(eqs.dag.node(*n), Node::Word(_));
        let alone = reach[u].iter().all(|v| *v == u) && self.producers(eqs, u).is_empty();
        core && alone && !cone.iter().any(frozen)
    }

    // TRLC-LINKS: REQ-TC-832
    /// The lanes with single units paired across iterations (skew pairs): a single unit
    /// that may lead ([`Lanes::leads`]) is lane x, one iteration ahead, of the first single
    /// unit of its class that is computed from it, which is lane y. Every statement still
    /// computes the operations of its iteration in their order, so the values are the
    /// hot values; only the iteration a lane works on differs.
    pub(crate) fn skewed(mut self, eqs_units: (&Dag, &BTreeMap<Key, usize>)) -> Lanes {
        let eqs = self.eqs(eqs_units);
        let reach = self.unit_reach(&eqs);
        loop {
            let single = self.pairs.iter().filter(|p| p.1.is_none()).map(|p| p.0);
            let single: Vec<usize> = single.collect();
            let follower = |a: usize| {
                let of = |b: &&usize| {
                    **b != a && self.class[**b].0 == self.class[a].0 && reach[**b].contains(&a)
                };
                single.iter().find(of).map(|b| (a, *b))
            };
            let leaders = single.iter().filter(|a| self.leads(&eqs, &reach, **a));
            let Some((a, b)) = leaders.filter_map(|a| follower(*a)).next() else {
                return self;
            };
            self.pairs.retain(|p| p.0 != a && p.0 != b);
            self.pairs.push((a, Some(b)));
            self.pairs.sort_unstable();
            self.ahead.insert(a);
        }
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// All units that run one iteration ahead when skew is active: every leading core in
    /// `self.ahead`, extended to a fixed point with single non-core units (carrying no test,
    /// output, deadline or coefficient word) whose operands lie solely in the ahead set,
    /// streams and fixed values, and which feed a skew partner or shrink the crossing cut.
    pub(crate) fn ahead_closure(
        &self,
        plan: &Plan,
        core_of: &BTreeMap<Key, usize>,
    ) -> BTreeSet<usize> {
        let mut ahead = self.ahead.clone();
        if ahead.is_empty() {
            return ahead;
        }
        let ctx = AheadCtx {
            plan,
            eqs: self.eqs((&plan.dag, core_of)),
            forbidden: non_ahead_roots(plan),
            partner_inputs: self.skew_partner_inputs(&plan.dag),
        };
        let singles: Vec<usize> = self
            .pairs
            .iter()
            .filter(|(u, y)| y.is_none() && !matches!(self.units[*u].kind, Kind::Core(..)))
            .map(|(u, _)| *u)
            .collect();
        while self.grow_ahead(&ctx, &singles, &mut ahead) {}
        ahead
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Adds every eligible single non-core unit in `singles` to `ahead`, returning whether
    /// `ahead` grew.
    fn grow_ahead(
        &self,
        ctx: &AheadCtx<'_>,
        singles: &[usize],
        ahead: &mut BTreeSet<usize>,
    ) -> bool {
        let mut grew = false;
        for &u in singles {
            if !ahead.contains(&u) && self.can_join_ahead(ctx, ahead, u) {
                ahead.insert(u);
                grew = true;
            }
        }
        grew
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Cone of operand nodes feeding every skew pair's partner unit (lane y in `self.pairs`).
    fn skew_partner_inputs(&self, dag: &Dag) -> BTreeSet<Id> {
        let roots: Vec<Id> = self
            .pairs
            .iter()
            .filter(|(a, _)| self.ahead.contains(a))
            .filter_map(|(_, b)| *b)
            .flat_map(|b| self.units[b].ops.iter().flat_map(|n| dag.kids(*n)))
            .copied()
            .collect();
        dag.cone(&roots).into_iter().collect()
    }

    // TRLC-LINKS: REQ-TC-832, REQ-TC-985
    /// Whether single non-core unit `u` may join the ahead set `ahead`: pure over `ahead`,
    /// streams and fixed values, touching no `forbidden` root or coefficient word, reading
    /// at least one ahead value, and feeding a skew partner (or shrinking the crossing cut).
    fn can_join_ahead(&self, ctx: &AheadCtx<'_>, ahead: &BTreeSet<usize>, u: usize) -> bool {
        let ops = &self.units[u].ops;
        if ops.is_empty() || ops.iter().any(|n| ctx.forbidden.contains(n)) {
            return false;
        }
        if ctx
            .eqs
            .dag
            .cone(ops)
            .iter()
            .any(|n| matches!(ctx.eqs.dag.node(*n), Node::Word(_)))
        {
            return false;
        }
        let Some(reads_ahead) = ops_read_ahead(ctx, ahead, (u, ops)) else {
            return false;
        };
        reads_ahead && ops.iter().any(|n| ctx.partner_inputs.contains(n))
    }

    // TRLC-LINKS: REQ-TC-832
    /// The statements a kernel of these lanes computes on the ALU: one per operation of a
    /// lane x unit that is no multiplication.
    pub(crate) fn alu(&self, dag: &Dag) -> usize {
        let alu = |n: &&Id| dag.as_op(**n).is_some_and(|(i, _)| i.op != Opcode::Mul);
        let ops = self.pairs.iter().flat_map(|p| &self.units[p.0].ops);
        ops.filter(alu).count()
    }

    // TRLC-LINKS: REQ-TC-798
    /// Pairs the units of each class: the best pair ([`Lanes::best_pair`]) until none is
    /// left; the other units stay single lanes.
    fn pair_up(&mut self, eqs_units: (&Dag, &BTreeMap<Key, usize>)) {
        let reach = self.unit_reach(&self.eqs(eqs_units));
        let mut free: BTreeSet<usize> = (0..self.units.len()).collect();
        while let Some((x, y)) = self.best_pair(eqs_units, (&free, &reach)) {
            free.remove(&x);
            free.remove(&y);
            self.pairs.push((x, Some(y)));
        }
        self.pairs.extend(free.into_iter().map(|x| (x, None)));
        self.pairs.sort_unstable();
    }
}

/// Context shared while growing [`Lanes::ahead_closure`].
struct AheadCtx<'a> {
    plan: &'a Plan,
    eqs: Eqs<'a>,
    forbidden: BTreeSet<Id>,
    partner_inputs: BTreeSet<Id>,
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Checks every operand of `ops` in unit `u`: returns `None` if an operand disqualifies `u`
/// from joining `ahead`, else whether at least one operand reads `ahead`.
fn ops_read_ahead(
    ctx: &AheadCtx<'_>,
    ahead: &BTreeSet<usize>,
    (u, ops): (usize, &[Id]),
) -> Option<bool> {
    let mut reads_ahead = false;
    for &n in ops {
        reads_ahead |= op_kids_read_ahead(ctx, ahead, (u, n))?;
    }
    Some(reads_ahead)
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Checks every operand of operation `n` in unit `u` against `ahead`.
fn op_kids_read_ahead(
    ctx: &AheadCtx<'_>,
    ahead: &BTreeSet<usize>,
    (u, n): (usize, Id),
) -> Option<bool> {
    let mut reads_ahead = false;
    for &k in ctx.eqs.dag.kids(n) {
        reads_ahead |= ahead_kid_state(ctx, ahead, (u, k))?;
    }
    Some(reads_ahead)
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Classifies one operand `k` of an operation in unit `u`: `None` if disallowed, `Some(true)`
/// if it reads `ahead`, `Some(false)` if it is internal, fixed, or a stream/leaf.
fn ahead_kid_state(
    ctx: &AheadCtx<'_>,
    ahead: &BTreeSet<usize>,
    (u, k): (usize, Id),
) -> Option<bool> {
    match ctx.eqs.dag.node(k) {
        Node::Op(..) => ahead_op_state(ctx, ahead, (u, k)),
        Node::Prev(key) => ahead_prev_state(ctx, ahead, key),
        Node::Leaf(_) => Some(false),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Classifies a `Node::Op` operand `k` of an operation in unit `u` for ahead eligibility.
fn ahead_op_state(
    ctx: &AheadCtx<'_>,
    ahead: &BTreeSet<usize>,
    (u, k): (usize, Id),
) -> Option<bool> {
    if ctx.eqs.unit_of.get(&k) == Some(&u) {
        return Some(false);
    }
    if ctx.eqs.unit_of.get(&k).is_some_and(|v| ahead.contains(v)) {
        return Some(true);
    }
    (!unit_op(ctx.eqs.dag, k)).then_some(false)
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Classifies a `Node::Prev(key)` operand for ahead-closure eligibility.
fn ahead_prev_state(ctx: &AheadCtx<'_>, ahead: &BTreeSet<usize>, key: &Key) -> Option<bool> {
    match ctx.eqs.core_of.get(key) {
        Some(c) if ahead.contains(c) => Some(true),
        None if !ctx.plan.is_hot_stored(key) => Some(false),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-832, REQ-TC-985
/// Hot roots that must stay in iteration k (C): outputs, tests, deadlines, budgets and
/// carried values.
fn non_ahead_roots(plan: &Plan) -> BTreeSet<Id> {
    plan.test_vals
        .iter()
        .copied()
        .chain(plan.outs.iter().flat_map(|(a, v)| [*a, *v]))
        .chain(plan.deadline.iter().flat_map(|(n, w)| [*n, *w]))
        .chain(plan.budget)
        .chain(plan.carried.iter().copied())
        .collect()
}

/// The lane plan of a loop in numbers (for traces, tests and the producer's decision).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LaneReport {
    /// Operations of the hot values.
    pub ops: usize,
    /// Units: recursion cores, then shared units and tails.
    pub units: usize,
    /// Units per class, largest first.
    pub classes: Vec<usize>,
    /// Lane pairs, and the operations one SIMD instruction computes for both.
    pub pairs: usize,
    pub paired_ops: usize,
    /// Operations of units without a partner.
    pub lone_ops: usize,
    /// Word offsets a kernel reads as neighbours (lane x, lane y), in pair order.
    pub neighbours: Vec<(i64, i64)>,
    /// Table entries: constant positions of the pairs (one value per lane).
    pub table: usize,
    /// Outside values of the pairs: broadcast, aligned, crossed, gathered.
    pub feeds: [usize; 4],
    /// The guard of a lane kernel when its obligation is discharged: the difference tests
    /// each lane folds ([`super::fold`]), for the pairs that run on the instance as it is.
    pub fold: Option<super::fold::Fold>,
    /// ALU statements of the units (the fold not counted): with the pairs that run on the
    /// instance as it is, and with the skew pairs added.
    pub alu: usize,
    pub skew_alu: usize,
    /// Skew pairs: (the unit one iteration ahead, its partner).
    pub skew: Vec<(usize, usize)>,
}

// TRLC-LINKS: REQ-TC-798
/// The units, classes and pairs of the hot values of `plan`.
pub(crate) fn lanes(plan: &Plan) -> (Lanes, BTreeMap<Key, usize>) {
    let (mut units, core_of) = units(plan);
    let mut unit_of = BTreeMap::new();
    for (u, unit) in units.iter().enumerate() {
        unit_of.extend(unit.ops.iter().map(|n| (*n, u)));
    }
    outer_roots(&plan.dag, &mut units, &unit_of);
    let eqs = Eqs {
        dag: &plan.dag,
        core_of: core_of.clone(),
        unit_of,
    };
    let class = classes(&eqs, &units);
    let mut lanes = Lanes {
        units,
        class,
        pairs: Vec::new(),
        ahead: BTreeSet::new(),
    };
    lanes.pair_up((&plan.dag, &core_of));
    (lanes, core_of)
}

// TRLC-LINKS: REQ-TC-798
/// The units of `plan` as text, one line each (`SIR_CLOCK_TRACE=3`): kind, class, lane
/// partner, operations, and how a pair reads its outside values.
pub(crate) fn dump(plan: &Plan) -> String {
    let (lanes, core_of) = lanes(plan);
    let dag = &plan.dag;
    let mut out = String::new();
    for (x, y) in &lanes.pairs {
        for u in std::iter::once(*x).chain(*y) {
            let unit = &lanes.units[u];
            let names = unit.ops.iter().map(|n| dag.show(*n, 1));
            let words = core_of.iter().filter(|(_, c)| **c == u).map(|(k, _)| k.1);
            out += &format!(
                "  unit {u} {:?} class {} words {:?}: {}\n",
                unit.kind,
                lanes.class[u].0,
                words.collect::<Vec<_>>(),
                names.collect::<Vec<_>>().join(" ")
            );
        }
        if let Some(y) = y {
            let feeds = lanes.feeds((dag, &core_of), (*x, *y));
            out += &format!("  pair ({x}, {y}) feeds {feeds:?}\n");
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-798
/// The lane plan of `plan` in numbers.
pub(crate) fn report(plan: &Plan) -> LaneReport {
    let (lanes, core_of) = lanes(plan);
    let mut r = LaneReport {
        ops: lanes.units.iter().map(|u| u.ops.len()).sum(),
        units: lanes.units.len(),
        ..LaneReport::default()
    };
    let mut sizes: BTreeMap<usize, usize> = BTreeMap::new();
    for (c, _) in &lanes.class {
        *sizes.entry(*c).or_default() += 1;
    }
    r.classes = sizes.into_values().collect();
    r.classes.sort_by(|a, b| b.cmp(a));
    for (x, y) in &lanes.pairs {
        let ops = lanes.units[*x].ops.len();
        let Some(y) = y else {
            r.lone_ops += ops;
            continue;
        };
        r.pairs += 1;
        r.paired_ops += ops;
        r.neighbours
            .extend(neighbours(&lanes, (&plan.dag, &core_of), (*x, *y)));
        for f in lanes.feeds((&plan.dag, &core_of), (*x, *y)) {
            r.feeds[f as usize] += 1;
        }
        r.table += table_entries(plan, &lanes, (*x, *y));
    }
    let settled = lanes.settled((&plan.dag, &core_of));
    r.fold = super::fold::proved(plan, &settled);
    r.alu = settled.alu(&plan.dag);
    let skewed = settled.skewed((&plan.dag, &core_of));
    r.skew_alu = skewed.alu(&plan.dag);
    let partner = |a: &usize| skewed.pairs.iter().find(|p| p.0 == *a).and_then(|p| p.1);
    r.skew = skewed
        .ahead
        .iter()
        .filter_map(|a| Some((*a, partner(a)?)))
        .collect();
    r
}

// TRLC-LINKS: REQ-TC-798
/// The word offsets pair `(x, y)` reads as neighbours: its cores' own words, lane x and
/// lane y.
fn neighbours(
    lanes: &Lanes,
    (dag, core_of): (&Dag, &BTreeMap<Key, usize>),
    (x, y): (usize, usize),
) -> Vec<(i64, i64)> {
    let own = |(_, a, b): &(Id, Id, Id)| match (dag.node(*a), dag.node(*b)) {
        (Node::Prev(p), Node::Prev(q)) => {
            let both = core_of.get(p) == Some(&x) && core_of.get(q) == Some(&y);
            both.then_some((p.1, q.1))
        }
        _ => None,
    };
    lanes.lane_nodes((x, y)).iter().filter_map(own).collect()
}

// TRLC-LINKS: REQ-TC-798
/// The distinct constants, outside values and unstored words the operations of pair
/// `(x, y)` read: its table entries.
fn table_entries(plan: &Plan, lanes: &Lanes, (x, y): (usize, usize)) -> usize {
    let dag = &plan.dag;
    let reference = lanes.class[x].0;
    let (to_x, to_y) = (&lanes.class[x].1, &lanes.class[y].1);
    let fixed = |n: Id| match dag.node(n) {
        Node::Op(i, _) => i.op == Opcode::Const,
        Node::Prev(k) => !plan.stores.contains_key(k),
        Node::Leaf(_) | Node::Word(_) => true,
    };
    let mut entries: BTreeSet<(Id, Id)> = BTreeSet::new();
    for n in &lanes.units[reference].ops {
        let (nx, ny) = (to_x.get(n).unwrap_or(n), to_y.get(n).unwrap_or(n));
        let kids = dag.kids(*nx).iter().zip(dag.kids(*ny));
        entries.extend(kids.filter(|(a, _)| fixed(**a)).map(|(a, b)| (*a, *b)));
    }
    entries.len()
}
