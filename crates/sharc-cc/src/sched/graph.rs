// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! What the search for a modulo schedule ([`super::ims`]) reads of a body, taken once per
//! body instead of once per step of the search: the edges of each operation, what each
//! operation is to an instruction, and which two can share one.
//!
//! A [`Graph`] names no register, so two bodies that differ in registers only are equal
//! here and get the same schedule. The variants and orders a function is tried in plan the
//! same loops again and again; [`remembered`] searches each once.

use super::deps::{Edge, Op};
use super::flags::FlagRes;
use super::ims::{
    fmul_fixed_stalls, is_fmul, mul_fresh_stalls, prefers_calm, px_floor, reads_fixed, share,
};
use super::pxweb;
use crate::bundle::{self, MoveKind};
use crate::kept::Kept;
use crate::mir::{Comp, MFunc, Op1, MI};
use std::cell::{Cell, RefCell};

/// What an operation takes of an instruction.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Part {
    /// All of it: nothing can share it.
    Whole,
    /// A computation; `mul`: of the multiplier.
    Comp { mul: bool },
    /// A data move; `post`: over this bus (true = PM) it can go beside one over the other.
    Move { post: Option<bool> },
}

/// One operation of a [`Graph`].
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(super) struct Node {
    pub(super) part: Part,
    /// It multiplies floats.
    pub(super) fmul: bool,
    /// It computes with a fixed-point operand.
    pub(super) fixed: bool,
    /// It is an unconditional `FLOAT`.
    pub(super) float: bool,
    pub(super) comp: bool,
    pub(super) mem: bool,
    /// The MODIFY that steps the base of its access ([`Op::rebase`]).
    pub(super) rebase: Option<usize>,
}

/// Which pairs of operations can share an instruction.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Pairs {
    n: usize,
    ok: Vec<bool>,
}

/// A body as the search sees it.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(super) struct Graph {
    pub(super) nodes: Vec<Node>,
    /// The edges from and to each operation (none to itself), in the order of the body's.
    pub(super) from: Vec<Vec<Edge>>,
    pub(super) to: Vec<Vec<Edge>>,
    /// The edges of an operation to itself.
    own: Vec<Edge>,
    /// Pairs in any operand groups, and in the groups a SIMD loop keeps
    /// (`bundle::groups_possible`).
    any: Pairs,
    grouped: Pairs,
    pub(super) fres: FlagRes,
    /// A half of PX is reserved.
    pub(super) px: bool,
    /// The search first tries to avoid stalls behind a float multiply (`prefers_calm`).
    pub(super) calm: bool,
    /// The target stalls a fixed-point computation behind a float multiply.
    pub(super) fixed_stalls: bool,
    pub(super) five_stage: bool,
    /// The operations, where a multiplication with fresh operands counts (else empty).
    pub(super) fresh: Vec<MI>,
    /// The fewest instructions the operations need, whatever their order, in any operand
    /// groups.
    floor: i32,
}

// TRLC-LINKS: REQ-TC-053
/// What `op` takes of an instruction.
fn part_of(mf: &MFunc, op: &Op) -> Part {
    if op.res == super::deps::Res::Excl {
        return Part::Whole;
    }
    if bundle::packable_comp(&op.mi) {
        let mul = bundle::pair_unit(&op.mi) == Some(false);
        return Part::Comp { mul };
    }
    match bundle::move_kind(mf, &op.mi) {
        None => Part::Whole,
        Some(MoveKind::Post { pm }) => Part::Move { post: Some(pm) },
        Some(_) => Part::Move { post: None },
    }
}

// TRLC-LINKS: REQ-TC-053
fn node(mf: &MFunc, op: &Op) -> Node {
    Node {
        part: part_of(mf, op),
        fmul: is_fmul(&op.mi),
        fixed: reads_fixed(&op.mi),
        float: matches!(op.mi, MI::Comp(None, Comp::Op1(Op1::Float, ..))),
        comp: matches!(op.mi, MI::Comp(..)),
        mem: op.mem.is_some(),
        rebase: op.rebase.map(|r| r.0),
    }
}

impl Pairs {
    // TRLC-LINKS: REQ-TC-053
    /// The pairs of `ops` that [`share`] with the operand groups kept or not. A computation
    /// and a move always do.
    fn new(mf: &MFunc, (ops, nodes): (&[Op], &[Node]), strict: bool) -> Pairs {
        let n = ops.len();
        let mut ok = vec![false; n * n];
        let fit = |a: usize, b: usize| match (nodes[a].part, nodes[b].part) {
            (Part::Whole, _) | (_, Part::Whole) => false,
            (Part::Comp { .. }, Part::Move { .. }) | (Part::Move { .. }, Part::Comp { .. }) => true,
            _ => share(mf, ops, (&[a, b], strict)),
        };
        for (a, b) in (0..n).flat_map(|a| (a + 1..n).map(move |b| (a, b))) {
            let yes = fit(a, b);
            ok[a * n + b] = yes;
            ok[b * n + a] = yes;
        }
        Pairs { n, ok }
    }

    // TRLC-LINKS: REQ-TC-053
    fn share(&self, a: usize, b: usize) -> bool {
        self.ok[a * self.n + b]
    }
}

// TRLC-LINKS: REQ-TC-053
/// The fewest instructions that hold `nodes`. Each operation of [`Part::Whole`] takes one.
/// Besides those an instruction holds at most two computations, one of those that pair with
/// no other of their unit, and one move or two over different busses.
fn fewest(nodes: &[Node], pairs: &Pairs) -> i32 {
    let count = |p: &dyn Fn(usize, Part) -> bool| {
        (0..nodes.len()).filter(|k| p(*k, nodes[*k].part)).count()
    };
    let comp = |p: Part| matches!(p, Part::Comp { .. });
    let pairs_in = |k: usize, unit: &dyn Fn(Part) -> bool| {
        (0..nodes.len()).any(|j| unit(nodes[j].part) && pairs.share(k, j))
    };
    let singles = count(&|k, p| comp(p) && !pairs_in(k, &comp));
    let comps = singles + (count(&|_, p| comp(p)) - singles).div_ceil(2);
    let unit = |mul| {
        let of = Part::Comp { mul };
        let mate = |p: Part, q: Part| if p == of { q == of } else { comp(q) };
        let apart = |k, p| comp(p) && !pairs_in(k, &|q| mate(p, q));
        count(&apart)
    };
    let bus = |pm| count(&|_, p| p == Part::Move { post: Some(pm) });
    let moves = count(&|_, p| p == Part::Move { post: None }) + bus(false).max(bus(true));
    let whole = count(&|_, p| p == Part::Whole);
    (whole + comps.max(unit(true)).max(unit(false)).max(moves)) as i32
}

impl Graph {
    // TRLC-LINKS: REQ-TC-053, REQ-TC-623
    /// The graph of `ops` and its dependences and reservations.
    pub(super) fn new(mf: &MFunc, (ops, edges, fres): (&[Op], &[Edge], &FlagRes)) -> Graph {
        let nodes: Vec<Node> = ops.iter().map(|o| node(mf, o)).collect();
        let (mut from, mut to) = (vec![Vec::new(); ops.len()], vec![Vec::new(); ops.len()]);
        let mut own = Vec::new();
        for e in edges {
            if e.from == e.to {
                own.push(*e);
            } else {
                from[e.from].push(*e);
                to[e.to].push(*e);
            }
        }
        let any = Pairs::new(mf, (ops, &nodes), false);
        let fresh = if mul_fresh_stalls() { ops } else { &[] };
        Graph {
            floor: fewest(&nodes, &any).max(px_floor(fres)),
            grouped: Pairs::new(mf, (ops, &nodes), true),
            any,
            nodes,
            from,
            to,
            own,
            fres: fres.clone(),
            px: fres.spans.iter().any(|s| pxweb::is_group(s.0)),
            calm: prefers_calm(ops),
            fixed_stalls: fmul_fixed_stalls(),
            five_stage: crate::target::five_stage(),
            fresh: fresh.iter().map(|o| o.mi.clone()).collect(),
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// The number of operations.
    pub(super) fn len(&self) -> usize {
        self.nodes.len()
    }

    // TRLC-LINKS: REQ-TC-053
    /// The fewest instructions of any kernel of the body: no search below it finds one.
    pub(super) fn floor(&self) -> i32 {
        self.floor
    }

    // TRLC-LINKS: REQ-TC-053
    /// Whether the operations `members` can form one instruction, `strict`: within the
    /// operand groups.
    pub(super) fn room(&self, members: &[usize], strict: bool) -> bool {
        let pairs = if strict { &self.grouped } else { &self.any };
        let comps = |m: &&usize| matches!(self.nodes[**m].part, Part::Comp { .. });
        let n = members.iter().filter(comps).count();
        let each = |(k, a): (usize, &usize)| members[k + 1..].iter().all(|b| pairs.share(*a, *b));
        let few = n.max(members.len() - n) <= 2;
        members.len() <= 1 || (few && members.iter().enumerate().all(each))
    }

    // TRLC-LINKS: REQ-TC-424
    /// Whether `members` hold two computations no allocation can serve together.
    pub(super) fn splits(&self, members: &[usize]) -> bool {
        let comp = |m: &usize| matches!(self.nodes[*m].part, Part::Comp { .. });
        let comps: Vec<usize> = members.iter().copied().filter(comp).collect();
        matches!(comps[..], [a, b] if self.any.share(a, b) && !self.grouped.share(a, b))
    }

    // TRLC-LINKS: REQ-TC-053
    /// Every edge of the body.
    pub(super) fn edges(&self) -> impl Iterator<Item = &Edge> + Clone {
        self.own.iter().chain(self.from.iter().flatten())
    }
}

/// What a search is asked for besides its graph: the limit, the most stages, and whether
/// the operand groups are kept.
pub(super) type Asked = (i32, i32, bool);

/// The shortest kernel: (II, times, stages).
pub(super) type Found = Option<(i32, Vec<i32>, i32)>;

/// The searches of one function's trials by what was asked.
type Searches = Kept<(Graph, Asked), Found>;

/// Most searches one [`scope`] keeps; the next ones are made every time.
const MOST: usize = 512;

thread_local! {
    /// The searches of the current [`scope`] (`None`: outside one, nothing is kept).
    static SEARCHES: RefCell<Option<Searches>> = const { RefCell::new(None) };
    /// The instructions tried for an operation ([`super::slots_tried`]).
    pub(crate) static TRIED: Cell<u64> = const { Cell::new(0) };
}

// TRLC-LINKS: REQ-TC-053
/// `f` with the searches it makes kept for its next equal one; a nested scope shares the
/// outer one's.
pub(crate) fn scope<T>(f: impl FnOnce() -> T) -> T {
    struct Close(bool);
    impl Drop for Close {
        // TRLC-LINKS: REQ-TC-053
        fn drop(&mut self) {
            if self.0 {
                SEARCHES.with(|s| *s.borrow_mut() = None);
            }
        }
    }
    let opens = SEARCHES.with(|s| s.borrow().is_none());
    let _close = Close(opens);
    if opens {
        SEARCHES.with(|s| *s.borrow_mut() = Some(Searches::default()));
    }
    f()
}

// TRLC-LINKS: REQ-TC-053
/// `search(graph)`, or the result of an equal search of this [`scope`]. A search reads only
/// the graph, what was asked and, where a seed is set, the seed: then it is always made.
pub(super) fn remembered(
    graph: Graph,
    asked: Asked,
    search: impl FnOnce(&Graph) -> Found,
) -> Found {
    let open = SEARCHES.with(|s| s.borrow().is_some());
    if !open || crate::seed::active() {
        return search(&graph);
    }
    let key = (graph, asked);
    if let Some(r) = SEARCHES.with(|s| s.borrow().as_ref()?.get(&key).cloned()) {
        return r;
    }
    let r = search(&key.0);
    SEARCHES.with(|s| {
        if let Some(kept) = s.borrow_mut().as_mut().filter(|k| k.len() < MOST) {
            kept.insert(key, r.clone());
        }
    });
    r
}
