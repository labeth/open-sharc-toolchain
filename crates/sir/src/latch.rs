// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! One memory home per two-slot recursion: Faust's `fRec[1] = fRec[0]` latch copies of
//! words that stay in memory through a loop. Faust's recursion layout is described in
//! docs/faust.md (the `fRecN[k]` shift).
//!
//! Faust keeps every recursion `x` in two words, `x[0]` (the value of this sample) and
//! `x[1]` (the value of the previous one), and copies `x[0]` into `x[1]` at the end of each
//! sample. Words that loop promotion keeps in registers lose the copy to the register
//! allocator (sharc-cc `carried`). Words that stay in memory (interleaved lane pairs, which
//! one SIMD access moves for both lanes, and words only event regions touch) keep it: a load
//! and a store per word and sample, which pack with nothing (trk: 41 pairs, 77 cycles per
//! sample, GAP2 row D).
//!
//! Here `x[1]`'s word `B` becomes the only home of the recursion inside the loop:
//!
//! ```text
//!   before                        after
//!   v = load B                    v = load B
//!   store A, n                    store B, n        (B's old value: v, or `old` below)
//!   u = load A                    u = load B
//!   w = load B   (old value)      w -> old          (old = load B before the first store)
//!   c = load A; store B, c        (gone)
//!   exit: A = a's last value      exit, if the loop ran: store A, load B
//! ```
//!
//! It is exact under these conditions, checked per iteration by a forward analysis of the
//! innermost loop body (acyclic once the back edges are cut), with `A`'s stores, the copies
//! `store B, load A` and the reads tracked on every path from the header:
//!
//! - every access in the body that is not to `A` or `B` provably touches neither word, the
//!   body has no call other than `call.nomem` and no volatile access, and `A` and `B` are one
//!   word each, provably two different ones, of the same type at loop-invariant addresses;
//! - every store to `B` is a copy of `A`'s current value, and the header stores neither word;
//! - `A` is read only after it was stored on every path (so its value from the previous
//!   iteration is never read, and `B`, which holds the stored value now, can be read instead);
//! - no store to `A` follows a copy;
//! - every iteration ends with a copy done on every path (at each latch), and the loop is left
//!   only from its header;
//! - a read of `B` either sees no store to `A` on any path (it reads the old value, which `B`
//!   still holds), or follows a copy on every path (both hold `A`'s new value), or sees no
//!   copy on any path, and then reads `old`: `B` loaded at a point that dominates it where no
//!   store to `A` may have run yet.
//!
//! The memory then differs from the original only in `A` inside the loop. On the exit edge
//! a block stores `B` into `A` if the loop ran at least once (`ran`: the header's own test
//! with the entry values, computed before the loop); a loop that never ran changed neither.
//! After the rewrite a store of a value just loaded from the same word in the same block
//! (Faust's `x[0] = x[1]` when an event does not fire) is removed, and a conditional branch
//! whose two arms became empty jumps straight to their join.
//!
//! `SIR_NO_LATCH=1` turns the pass off (A/B measurements). Decision: ADR-TC-LATCH-HOME.

pub(crate) mod ver;

use crate::ir::*;
use crate::loopcopy::{innermost_loops, Loop};
use crate::opt::{
    apply_subst, dce, remove_dead_params, remove_unreachable, AddrFacts, Assumed, Root,
};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// Most instructions of a header whose test is copied before the loop ([`ran_parts`]).
const HEADER_MAX: usize = 4;
/// Maximum distance (instructions in the same block) to reuse an existing fresh load of `B`
/// as `old` inside large blocks ([`LARGE_BLOCK_MIN`]); beyond this a fresh `load B` right
/// before the first store to `A` avoids stretching a live range across hundreds of
/// instructions.
const OLD_REUSE_MAX: usize = 48;
/// Block size above which [`Body::old_position`] caps fresh-load reuse distance.
const LARGE_BLOCK_MIN: usize = 200;

/// A word's key: root and constant word offset ([`AddrFacts::key_of`]).
pub(super) type Key = (Root, i64);

/// A position: block, instruction index.
type Pos = (usize, usize);

/// One memory access of a loop body.
#[derive(Clone, Debug)]
pub(super) struct Acc {
    pub(super) at: Pos,
    pub(super) addr: Value,
    pub(super) ty: Type,
    pub(super) store: bool,
    pub(super) key: Key,
}

/// The facts of one iteration at a point, on the paths from the header: whether a store to
/// `A` and a copy ran on some path (`may_*`) or on every path (`must_*`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct State {
    may_a: bool,
    must_a: bool,
    may_c: bool,
    must_c: bool,
}

impl State {
    // TRLC-LINKS: REQ-TC-320
    /// The state where two paths meet.
    fn join(self, o: State) -> State {
        State {
            may_a: self.may_a || o.may_a,
            must_a: self.must_a && o.must_a,
            may_c: self.may_c || o.may_c,
            must_c: self.must_c && o.must_c,
        }
    }
}

/// A recursion to coalesce: the words, their type, an address of each, and the accesses
/// the rewrite changes.
#[derive(Clone, Debug)]
pub(super) struct Pair {
    pub(super) a: Key,
    pub(super) b: Key,
    pub(super) ty: Type,
    pub(super) addr_a: Value,
    pub(super) addr_b: Value,
    /// Loads of `A` (read `B` instead), stores to `A` (write `B` instead) and the loads of
    /// `B` that stay (through `addr_b` from now on, so one address value names the home).
    moved: Vec<Pos>,
    /// The copies `store B, c` (removed).
    copies: Vec<Pos>,
    /// Loads of `B` that read `old`.
    needy: Vec<Pos>,
    /// Loads of `B` that no store to `A` may precede (they read the old value).
    fresh: Vec<Pos>,
    /// Where the old value comes from, if any load needs it.
    old_at: Option<Old>,
}

/// The source of `old`: a new `load B` before the instruction at a position, or a load of
/// the old value already there.
#[derive(Clone, Copy, Debug)]
enum Old {
    Insert(Pos),
    Reuse(Pos),
}

/// The loop under analysis.
struct Body<'a> {
    f: &'a Function,
    l: &'a Loop,
    acc: Vec<Acc>,
    /// Body blocks in an order where every edge but the back edges goes forward.
    order: Vec<usize>,
    preds: Vec<Vec<Block>>,
}

// TRLC-LINKS: REQ-TC-320
/// Whether the pass is switched off (`SIR_NO_LATCH=1`).
fn off() -> bool {
    std::env::var_os("SIR_NO_LATCH").is_some_and(|v| v == "1")
}

// TRLC-LINKS: REQ-TC-320, REQ-TC-321, REQ-TC-580
// ENGMODEL-LINKS: IF-TC-SIR-PASS, FLOW-TC-COMPILE-PASSES
/// Coalesces the two-slot recursions of every innermost loop (module documentation);
/// true if anything changed.
pub fn coalesce_latches(f: &mut Function) -> bool {
    if off() {
        return false;
    }
    let mut any = false;
    let mut done: BTreeSet<usize> = BTreeSet::new();
    for _ in 0..32 {
        let Some(hit) = next_coalesce(f, &mut done) else {
            break;
        };
        any |= hit;
    }
    if any {
        remove_dead_params(f);
        dce(f);
        fold_empty_diamonds(f);
        remove_unreachable(f);
    }
    any
}

// TRLC-LINKS: REQ-TC-320, REQ-TC-580
/// Coalesces the next unvisited innermost loop (directly or via alias-check versioning).
fn next_coalesce(f: &mut Function, done: &mut BTreeSet<usize>) -> Option<bool> {
    for l in innermost_loops(f) {
        if !done.insert(l.header) {
            continue;
        }
        let pairs = plan_loop(f, &l);
        if !pairs.is_empty() {
            apply_loop(f, (&l, &Assumed::new()), &pairs);
            return Some(true);
        }
        if let Some(fast_h) = ver::try_version_loop(f, &l) {
            done.insert(fast_h);
            return Some(true);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-320
/// The recursions of loop `l` that qualify, no word in two of them.
fn plan_loop(f: &Function, l: &Loop) -> Vec<Pair> {
    plan_loop_with(f, l, &Assumed::new())
}

// TRLC-LINKS: REQ-TC-320, REQ-TC-580
/// [`plan_loop`] with additional disjointness assumptions `assume` (from versioning).
pub(super) fn plan_loop_with(f: &Function, l: &Loop, assume: &Assumed) -> Vec<Pair> {
    if l.exit.0 != l.header || ran_parts(f, l).is_none() {
        return Vec::new();
    }
    let facts = AddrFacts::new(f);
    let Some(acc) = accesses(f, l, &facts) else {
        return Vec::new();
    };
    let order: Vec<usize> = f
        .rpo()
        .iter()
        .map(|b| b.0 as usize)
        .filter(|b| l.body.contains(b))
        .collect();
    let body = Body {
        f,
        l,
        acc,
        order,
        preds: f.preds(),
    };
    let mut used: BTreeSet<Key> = BTreeSet::new();
    let mut out = Vec::new();
    for (a, b) in body.copy_keys() {
        if used.contains(&a) || used.contains(&b) {
            continue;
        }
        if let Some(p) = body.pair((&facts, assume), (a.clone(), b.clone())) {
            used.extend([a, b]);
            out.push(p);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-320
/// The memory accesses of the body with their keys; `None` if the body has a call (other
/// than `call.nomem`), a volatile access or another side effect.
pub(super) fn accesses(f: &Function, l: &Loop, facts: &AddrFacts) -> Option<Vec<Acc>> {
    let mut out = Vec::new();
    let all = l.body.iter().flat_map(|b| {
        let insts = f.blocks[*b].insts.iter().enumerate();
        insts.map(move |(k, i)| ((*b, k), i))
    });
    for (at, i) in all {
        let Some((store, ty)) = access_kind(f, i).ok()? else {
            continue;
        };
        out.push(Acc {
            at,
            addr: i.args[0],
            ty,
            store,
            key: facts.key_of(i.args[0]),
        });
    }
    Some(out)
}

// TRLC-LINKS: REQ-TC-320
/// What instruction `i` is to the body analysis: `Err` for one it cannot see through (a
/// volatile access, a call other than `call.nomem`, another side effect), `Ok(None)` for no
/// memory access, else whether it stores and the type it moves.
fn access_kind(f: &Function, i: &Inst) -> Result<Option<(bool, Type)>, ()> {
    let vol = i.flags.vol && matches!(i.op, Opcode::Load | Opcode::Store);
    match i.op {
        _ if vol => Err(()),
        Opcode::Load => i.ty.map(|t| Some((false, t))).ok_or(()),
        Opcode::Store => Ok(Some((true, f.ty(i.args[1])))),
        Opcode::Call if i.flags.nomem => Ok(None),
        o if o.has_side_effects() => Err(()),
        _ => Ok(None),
    }
}

// TRLC-LINKS: REQ-TC-320
/// Whether position `x` comes before position `y` in the same block.
fn earlier(x: Pos, y: Pos) -> bool {
    x.0 == y.0 && x.1 < y.1
}

impl Body<'_> {
    // TRLC-LINKS: REQ-TC-320
    /// The instruction at `p`.
    fn inst(&self, p: Pos) -> &Inst {
        &self.f.blocks[p.0].insts[p.1]
    }

    // TRLC-LINKS: REQ-TC-320
    /// The key `A` if the store at `s` is a copy `store B, c` with `c` a load of `A` earlier
    /// in the same block and no store to `A` between them.
    fn copy_source(&self, s: &Acc) -> Option<Key> {
        let c = self.inst(s.at).args[1];
        let load = self
            .acc
            .iter()
            .find(|x| !x.store && earlier(x.at, s.at) && self.inst(x.at).result == Some(c))?;
        let between = |x: &&Acc| x.store && x.key == load.key && x.at.0 == s.at.0;
        let clobbered = self
            .acc
            .iter()
            .filter(between)
            .any(|x| x.at.1 > load.at.1 && x.at.1 < s.at.1);
        (!clobbered && load.key != s.key).then(|| load.key.clone())
    }

    // TRLC-LINKS: REQ-TC-320
    /// The pairs (`A`, `B`) where every store to `B` in the body is a copy of `A`.
    fn copy_keys(&self) -> Vec<(Key, Key)> {
        let mut src: BTreeMap<Key, Option<Key>> = BTreeMap::new();
        for s in self.acc.iter().filter(|x| x.store) {
            let a = self.copy_source(s);
            let e = src.entry(s.key.clone()).or_insert_with(|| a.clone());
            if *e != a {
                *e = None;
            }
        }
        src.into_iter()
            .filter_map(|(b, a)| a.map(|a| (a, b)))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-320
    /// The rewrite of the recursion (`A`, `B`), if it is exact (module documentation).
    fn pair(&self, (facts, assume): (&AddrFacts, &Assumed), (a, b): (Key, Key)) -> Option<Pair> {
        let (ty, addr_a, addr_b) = self.shape((facts, assume), (&a, &b))?;
        let mut p = Pair {
            a,
            b,
            ty,
            addr_a,
            addr_b,
            moved: Vec::new(),
            copies: Vec::new(),
            needy: Vec::new(),
            fresh: Vec::new(),
            old_at: None,
        };
        let entry = self.walk(&mut p)?;
        p.old_at = self.old_position(&p, &entry);
        (p.needy.is_empty() || p.old_at.is_some()).then_some(p)
    }

    // TRLC-LINKS: REQ-TC-320
    /// The type and an address of `A` and of `B`, if both are one word of one type at
    /// invariant addresses that every other access of the body misses.
    fn shape(
        &self,
        (facts, assume): (&AddrFacts, &Assumed),
        (a, b): (&Key, &Key),
    ) -> Option<(Type, Value, Value)> {
        let mine: Vec<&Acc> = self
            .acc
            .iter()
            .filter(|x| x.key == *a || x.key == *b)
            .collect();
        let ty = mine.first()?.ty;
        let addr_a = mine.iter().find(|x| x.key == *a)?.addr;
        let addr_b = mine.iter().find(|x| x.key == *b)?.addr;
        let plain = ty.words() == 1 && !matches!(ty, Type::Acc | Type::Circ(_));
        let uniform = mine.iter().all(|x| x.ty == ty && self.invariant(x.addr));
        let apart = self.isolated((facts, assume), (addr_a, addr_b, ty), (a, b));
        (plain && uniform && apart).then_some((ty, addr_a, addr_b))
    }

    // TRLC-LINKS: REQ-TC-320
    /// Whether address `v` is defined outside the body (so it dominates the header).
    fn invariant(&self, v: Value) -> bool {
        !self.l.body.iter().any(|b| {
            let bd = &self.f.blocks[*b];
            bd.params.contains(&v) || bd.insts.iter().any(|i| i.result == Some(v))
        })
    }

    // TRLC-LINKS: REQ-TC-320
    /// Whether `A` and `B` provably are two words, and every other access of the body touches
    /// neither.
    fn isolated(
        &self,
        (facts, assume): (&AddrFacts, &Assumed),
        (aa, ab, ty): (Value, Value, Type),
        (a, b): (&Key, &Key),
    ) -> bool {
        let apart = |x, y| facts.disjoint((assume, self.l.header), x, y);
        let others = self.acc.iter().filter(|x| x.key != *a && x.key != *b);
        apart((aa, ty), (ab, ty))
            && others
                .map(|x| (x.addr, x.ty))
                .all(|x| apart((aa, ty), x) && apart((ab, ty), x))
    }

    // TRLC-LINKS: REQ-TC-320
    /// Runs the iteration analysis over the body, classifying the accesses of `p` into its
    /// lists; returns each block's entry state, or `None` if a condition fails.
    fn walk(&self, p: &mut Pair) -> Option<BTreeMap<usize, State>> {
        let mut entry: BTreeMap<usize, State> = BTreeMap::new();
        let mut exit: BTreeMap<usize, State> = BTreeMap::new();
        for &blk in &self.order {
            let st = self.entry_state(blk, &exit)?;
            entry.insert(blk, st);
            exit.insert(blk, self.block(blk, st, p)?);
        }
        let latches = self.preds[self.l.header].iter().map(|b| b.0 as usize);
        let done = latches
            .filter(|x| self.l.body.contains(x))
            .all(|x| exit[&x].must_c);
        done.then_some(entry)
    }

    // TRLC-LINKS: REQ-TC-320
    /// The state at the start of block `blk`: nothing at the header, the join of the
    /// predecessors elsewhere.
    fn entry_state(&self, blk: usize, exit: &BTreeMap<usize, State>) -> Option<State> {
        if blk == self.l.header {
            return Some(State::default());
        }
        let mut ps = self.preds[blk]
            .iter()
            .map(|b| exit.get(&(b.0 as usize)).copied());
        let first = ps.next()??;
        ps.try_fold(first, |s, x| x.map(|x| s.join(x)))
    }

    // TRLC-LINKS: REQ-TC-320
    /// Steps through block `blk` from state `st`; the state at its end.
    fn block(&self, blk: usize, mut st: State, p: &mut Pair) -> Option<State> {
        for x in self.acc.iter().filter(|x| x.at.0 == blk) {
            if x.key == p.a {
                st = self.on_a(x, st, p)?;
            } else if x.key == p.b {
                st = self.on_b(x, st, p)?;
            }
        }
        Some(st)
    }

    // TRLC-LINKS: REQ-TC-320
    /// An access of `A` in state `st`.
    fn on_a(&self, x: &Acc, mut st: State, p: &mut Pair) -> Option<State> {
        let ok = if x.store {
            !st.may_c && x.at.0 != self.l.header
        } else {
            st.must_a
        };
        if !ok {
            return None;
        }
        if x.store {
            st.may_a = true;
            st.must_a = true;
        }
        p.moved.push(x.at);
        Some(st)
    }

    // TRLC-LINKS: REQ-TC-320
    /// An access of `B` in state `st`: a copy (a store; [`Body::copy_keys`] made sure) or a
    /// load.
    fn on_b(&self, x: &Acc, mut st: State, p: &mut Pair) -> Option<State> {
        if x.store {
            if x.at.0 == self.l.header {
                return None;
            }
            st.may_c = true;
            st.must_c = true;
            p.copies.push(x.at);
        } else if st.may_a && !st.must_c {
            if st.may_c {
                return None;
            }
            p.needy.push(x.at);
        } else {
            if !st.may_a {
                p.fresh.push(x.at);
            }
            p.moved.push(x.at);
        }
        Some(st)
    }

    // TRLC-LINKS: REQ-TC-320
    /// Where `old = load B` goes: in the nearest block dominating every load that needs it
    /// whose entry no store to `A` may have passed yet, before its first store to `A` and its
    /// first such load; or a load of the old value at or above that point.
    fn old_position(&self, p: &Pair, entry: &BTreeMap<usize, State>) -> Option<Old> {
        let idom = idoms(self.f);
        let mut x = p
            .needy
            .iter()
            .map(|n| n.0)
            .reduce(|a, b| nca(&idom, a, b))?;
        while entry.get(&x).is_none_or(|s| s.may_a) {
            x = idom[x]?.0 as usize;
        }
        let first = |v: &[Pos]| v.iter().filter(|q| q.0 == x).map(|q| q.1).min();
        let stores = self
            .acc
            .iter()
            .filter(|a| a.store && a.key == p.a)
            .map(|a| a.at)
            .collect::<Vec<_>>();
        let k = [first(&stores), first(&p.needy)]
            .into_iter()
            .flatten()
            .min();
        let at = (x, k.unwrap_or(self.f.blocks[x].insts.len()));
        Some(match self.reuse_fresh(&p.fresh, &idom, at) {
            Some(q) => Old::Reuse(q),
            None => Old::Insert(at),
        })
    }

    // TRLC-LINKS: REQ-TC-320
    /// Picks a dominating fresh load of `B` before `at` to reuse as `old`: closest within
    /// [`OLD_REUSE_MAX`] inside large blocks, or first dominating load in smaller blocks.
    fn reuse_fresh(&self, fresh: &[Pos], idom: &[Option<Block>], at: Pos) -> Option<Pos> {
        if self.f.blocks[at.0].insts.len() >= LARGE_BLOCK_MIN {
            return fresh
                .iter()
                .rfind(|q| q.0 == at.0 && q.1 < at.1 && at.1 - q.1 <= OLD_REUSE_MAX)
                .copied();
        }
        fresh
            .iter()
            .find(|q| {
                if q.0 == at.0 {
                    q.1 < at.1
                } else {
                    dominates(idom, Block(q.0 as u32), Block(at.0 as u32))
                }
            })
            .copied()
    }
}

// TRLC-LINKS: REQ-TC-320
/// The nearest common dominator of blocks `a` and `b`.
fn nca(idom: &[Option<Block>], a: usize, b: usize) -> usize {
    let mut x = a;
    while !dominates(idom, Block(x as u32), Block(b as u32)) {
        match idom[x] {
            Some(d) => x = d.0 as usize,
            None => return 0,
        }
    }
    x
}

/// The pieces of `ran` for loop `l`: the header's pure instructions, its condition and
/// whether the loop is entered on the condition's true edge.
pub(crate) struct RanParts {
    insts: Vec<Inst>,
    cond: Value,
    pub(crate) enter_on_true: bool,
}

// TRLC-LINKS: REQ-TC-321
/// The header's test, if the header computes nothing but pure values (no memory, no call)
/// and ends in a `cbr` with the exit on one edge.
pub(crate) fn ran_parts(f: &Function, l: &Loop) -> Option<RanParts> {
    let h = &f.blocks[l.header];
    let pure = h.insts.len() <= HEADER_MAX && h.insts.iter().all(pure_value);
    let Term::CondBr(c, t, e) = &h.term else {
        return None;
    };
    let out = Block(l.exit.1 as u32);
    let enter_on_true = e.block == out && t.block != out;
    let enter_on_false = t.block == out && e.block != out;
    (pure && (enter_on_true || enter_on_false)).then(|| RanParts {
        insts: h.insts.clone(),
        cond: *c,
        enter_on_true,
    })
}

// TRLC-LINKS: REQ-TC-321
/// Whether `i` computes a value from its operands alone (no memory, no call, no stack slot).
fn pure_value(i: &Inst) -> bool {
    let fixed = i.op.has_side_effects() || matches!(i.op, Opcode::Load | Opcode::Stack);
    !fixed && i.result.is_some()
}

// TRLC-LINKS: REQ-TC-320, REQ-TC-321
/// Rewrites the recursions `pairs` of loop `l` and adds the exit block.
pub(super) fn apply_loop(f: &mut Function, (l, assume): (&Loop, &Assumed), pairs: &[Pair]) {
    let mut subst: BTreeMap<Value, Value> = BTreeMap::new();
    let mut gone: BTreeSet<Pos> = BTreeSet::new();
    let mut inserts: Vec<(Pos, Inst)> = Vec::new();
    for p in pairs {
        rewrite_pair(f, p, &mut gone);
        let old = match p.old_at {
            Some(Old::Insert(at)) => {
                let old = f.new_value(p.ty);
                inserts.push((at, load_inst(old, p.ty, p.addr_b)));
                old
            }
            Some(Old::Reuse(q)) => f.blocks[q.0].insts[q.1].result.unwrap(),
            None => continue,
        };
        for n in &p.needy {
            subst.insert(f.blocks[n.0].insts[n.1].result.unwrap(), old);
        }
    }
    rebuild_blocks(f, &gone, inserts);
    apply_subst(f, &subst);
    let homes: BTreeSet<Value> = pairs.iter().map(|p| p.addr_b).collect();
    drop_reloaded_stores(f, l, &homes);
    sink_param_stores(f, l, &homes);
    hoist_old_copies(f, (l, assume), &homes);
    add_exit_block(f, l, pairs);
}

// TRLC-LINKS: REQ-TC-323
/// Moves each store `store C, v` of a body block whose value `v` is a load of a home `B` in
/// the same block (a longer recursion's `x[2] = x[1]`, `v` now the old value of `x[1]`) up to
/// right after the later of that load and the block's last access of `C` before the store,
/// when every instruction it passes is free of side effects but `call.nomem` and every
/// memory access it passes provably misses `C`. The order of the accesses of `C` and what
/// they see stay; `v` no longer lives through the rest of the block.
fn hoist_old_copies(f: &mut Function, (l, assume): (&Loop, &Assumed), homes: &BTreeSet<Value>) {
    let facts = AddrFacts::new(f);
    for b in l.body.iter().copied() {
        hoist_in_block(f, (&facts, assume, l.header, homes), b);
    }
}

// TRLC-LINKS: REQ-TC-323
/// [`hoist_old_copies`] in block `b`.
fn hoist_in_block(f: &mut Function, cx: (&AddrFacts, &Assumed, usize, &BTreeSet<Value>), b: usize) {
    let mut k = 0;
    while k < f.blocks[b].insts.len() {
        if let Some(to) = hoist_target(f, cx, (b, k)) {
            let i = f.blocks[b].insts.remove(k);
            f.blocks[b].insts.insert(to, i);
        }
        k += 1;
    }
}

// TRLC-LINKS: REQ-TC-323
/// Where [`hoist_old_copies`] puts the instruction at `at`, if it is such a store and can
/// move up.
fn hoist_target(
    f: &Function,
    (facts, assume, h, homes): (&AddrFacts, &Assumed, usize, &BTreeSet<Value>),
    (b, k): Pos,
) -> Option<usize> {
    let insts = &f.blocks[b].insts;
    let i = &insts[k];
    if i.op != Opcode::Store || i.flags.vol {
        return None;
    }
    let (c, v) = (i.args[0], i.args[1]);
    let d = insts[..k].iter().position(|x| x.result == Some(v))?;
    if !homes.contains(&insts[d].args[0]) || insts[d].op != Opcode::Load {
        return None;
    }
    let ty = f.ty(v);
    let touches = |x: &Inst| touches((f, facts, assume, h), x, (c, ty));
    let last = insts[..k].iter().rposition(touches).map_or(0, |n| n + 1);
    let to = last.max(d + 1);
    (to < k).then_some(to)
}

// TRLC-LINKS: REQ-TC-323
/// Whether instruction `x` may touch the word `c` of type `ty` or has a side effect other
/// than a `call.nomem`.
fn touches(
    (f, facts, assume, h): (&Function, &AddrFacts, &Assumed, usize),
    x: &Inst,
    (c, ty): (Value, Type),
) -> bool {
    match access_kind(f, x) {
        Err(()) => true,
        Ok(None) => false,
        Ok(Some((_, t))) => !facts.disjoint((assume, h), (c, ty), (x.args[0], t)),
    }
}

// TRLC-LINKS: REQ-TC-320
/// `A`'s accesses of pair `p` move to `B`; its copies are marked for removal.
fn rewrite_pair(f: &mut Function, p: &Pair, gone: &mut BTreeSet<Pos>) {
    for m in &p.moved {
        f.blocks[m.0].insts[m.1].args[0] = p.addr_b;
    }
    gone.extend(p.copies.iter().copied());
}

// TRLC-LINKS: REQ-TC-320
/// `r = load a` of type `t`.
pub(super) fn load_inst(r: Value, t: Type, a: Value) -> Inst {
    Inst {
        result: Some(r),
        ty: Some(t),
        op: Opcode::Load,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![a],
    }
}

// TRLC-LINKS: REQ-TC-320
/// `store a, v`.
pub(super) fn store_inst(a: Value, v: Value) -> Inst {
    Inst {
        result: None,
        ty: None,
        op: Opcode::Store,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![a, v],
    }
}

// TRLC-LINKS: REQ-TC-320
/// Removes the instructions at `gone` and inserts each of `inserts` before the instruction
/// that was at its position (at the end of the block for the block length).
fn rebuild_blocks(f: &mut Function, gone: &BTreeSet<Pos>, inserts: Vec<(Pos, Inst)>) {
    let mut before: BTreeMap<Pos, Vec<Inst>> = BTreeMap::new();
    for (at, i) in inserts {
        before.entry(at).or_default().push(i);
    }
    let blocks: BTreeSet<usize> = gone.iter().chain(before.keys()).map(|p| p.0).collect();
    for b in blocks {
        rebuild_block(&mut f.blocks[b], b, (gone, &mut before));
    }
}

// TRLC-LINKS: REQ-TC-320
/// [`rebuild_blocks`] for block `b` (data `blk`).
fn rebuild_block(
    blk: &mut BlockData,
    b: usize,
    (gone, before): (&BTreeSet<Pos>, &mut BTreeMap<Pos, Vec<Inst>>),
) {
    let old = std::mem::take(&mut blk.insts);
    let n = old.len();
    for (k, i) in old.into_iter().enumerate() {
        blk.insts.extend(before.remove(&(b, k)).unwrap_or_default());
        blk.insts.extend((!gone.contains(&(b, k))).then_some(i));
    }
    blk.insts.extend(before.remove(&(b, n)).unwrap_or_default());
}

// TRLC-LINKS: REQ-TC-320
/// Removes the stores to a coalesced home `B` of a value loaded from `B` earlier in the same
/// block with no store to `B` between (Faust's `x[0] = x[1]`, now `B = B`). Every other
/// access of the body misses `B` (checked in the plan).
fn drop_reloaded_stores(f: &mut Function, l: &Loop, homes: &BTreeSet<Value>) {
    for b in &l.body {
        let insts = &mut f.blocks[*b].insts;
        let mut held: BTreeMap<Value, Value> = BTreeMap::new();
        insts.retain(|i| keep_store(i, homes, &mut held));
    }
}

// TRLC-LINKS: REQ-TC-320
/// Moves a store `store B, p` of a home `B`, `p` a parameter of its block `J` and `B` not
/// accessed before it in `J`, into the predecessors of `J` (all in the body, each ending in
/// `br J(..)`), as `store B, x` for the argument `x`, but for a predecessor whose `x` is a
/// load of `B` not followed by a store to it there (Faust's `x[0] = c ? new : x[1]`: the
/// arm that keeps the old value stores nothing). Every path runs at most the one store it
/// ran before, and stores the same value at the same point relative to the other accesses
/// of `B`. Repeated while a moved store qualifies again.
fn sink_param_stores(f: &mut Function, l: &Loop, homes: &BTreeSet<Value>) {
    let mut moved = true;
    let mut rounds = 0;
    while moved && rounds < f.blocks.len() {
        moved = false;
        rounds += 1;
        for j in l.body.iter().copied() {
            moved |= sink_one(f, (l, homes), j);
        }
    }
}

// TRLC-LINKS: REQ-TC-320
/// [`sink_param_stores`] for the first qualifying store of block `j`; whether it moved one.
fn sink_one(f: &mut Function, (l, homes): (&Loop, &BTreeSet<Value>), j: usize) -> bool {
    let preds = f.preds();
    for (k, a, n) in param_stores(f, homes, j) {
        let Some(adds) = edge_stores(f, (l, &preds[j], j), (a, n)) else {
            continue;
        };
        f.blocks[j].insts.remove(k);
        for (p, x) in adds {
            f.blocks[p].insts.push(store_inst(a, x));
        }
        return true;
    }
    false
}

// TRLC-LINKS: REQ-TC-320
/// The stores of block `j` to a home `a` not accessed before them in `j`, whose value is the
/// `n`th parameter of `j`: (index, home, n).
fn param_stores(f: &Function, homes: &BTreeSet<Value>, j: usize) -> Vec<(usize, Value, usize)> {
    let b = &f.blocks[j];
    let mut seen: BTreeSet<Value> = BTreeSet::new();
    let mut out = Vec::new();
    for (k, i) in b.insts.iter().enumerate() {
        let Some(a) = i.args.first().filter(|a| homes.contains(*a)).copied() else {
            continue;
        };
        if !matches!(i.op, Opcode::Load | Opcode::Store) || !seen.insert(a) {
            continue;
        }
        let param = b
            .params
            .iter()
            .position(|p| i.op == Opcode::Store && *p == i.args[1]);
        out.extend(param.map(|n| (k, a, n)));
    }
    out
}

// TRLC-LINKS: REQ-TC-320
/// The stores the predecessors `preds` of `j` need for the store of home `a` from `j`'s
/// `n`th parameter: (block, value) for each predecessor that does not hold the value in `a`
/// already; `None` unless every predecessor is in the body and ends in `br j(..)`.
fn edge_stores(
    f: &Function,
    (l, preds, j): (&Loop, &[Block], usize),
    (a, n): (Value, usize),
) -> Option<Vec<(usize, Value)>> {
    let mut out = Vec::new();
    for p in preds.iter().map(|p| p.0 as usize) {
        let Term::Br(t) = &f.blocks[p].term else {
            return None;
        };
        if !l.body.contains(&p) || t.block.0 as usize != j || p == j {
            return None;
        }
        let x = t.args[n];
        if !holds(&f.blocks[p], a, x) {
            out.push((p, x));
        }
    }
    Some(out)
}

// TRLC-LINKS: REQ-TC-320
/// Whether home `a` holds `x` at the end of block `b`: `x` loaded from `a` in `b` and `a`
/// not stored after that load.
fn holds(b: &BlockData, a: Value, x: Value) -> bool {
    let Some(k) = b
        .insts
        .iter()
        .position(|i| i.op == Opcode::Load && i.result == Some(x) && i.args[0] == a)
    else {
        return false;
    };
    !b.insts[k..]
        .iter()
        .any(|i| i.op == Opcode::Store && i.args[0] == a)
}

// TRLC-LINKS: REQ-TC-320
/// Whether instruction `i` stays; `held` maps each home to the value it is known to hold
/// in the block so far.
fn keep_store(i: &Inst, homes: &BTreeSet<Value>, held: &mut BTreeMap<Value, Value>) -> bool {
    let home = i.args.first().filter(|a| homes.contains(a)).copied();
    match (i.op, home) {
        (Opcode::Load, Some(a)) => {
            held.entry(a).or_insert(i.result.unwrap());
            true
        }
        (Opcode::Store, Some(a)) => {
            let same = held.get(&a) == Some(&i.args[1]);
            held.insert(a, i.args[1]);
            !same
        }
        _ => true,
    }
}

// TRLC-LINKS: REQ-TC-321
/// Puts a block on the exit edge of loop `l` that stores each home `B` into its `A` if the
/// loop ran: `ran` is the header's test on the entry values, computed in the preheader.
fn add_exit_block(f: &mut Function, l: &Loop, pairs: &[Pair]) {
    let Some(rp) = ran_parts(f, l) else { return };
    let ran = ran_in_preheader(f, l, &rp);
    let out = l.exit.1;
    let types: Vec<Type> = f.blocks[out].params.iter().map(|v| f.ty(*v)).collect();
    let fb = f.add_block();
    let params: Vec<Value> = types.iter().map(|t| f.add_param(fb, *t)).collect();
    let gb = f.add_block();
    let mut fix = Vec::new();
    for p in pairs {
        let v = f.new_value(p.ty);
        fix.push(load_inst(v, p.ty, p.addr_b));
        fix.push(store_inst(p.addr_a, v));
    }
    let to_out = Target {
        block: Block(out as u32),
        args: params,
    };
    let to_fix = Target {
        block: gb,
        args: Vec::new(),
    };
    f.block_mut(gb).insts = fix;
    f.block_mut(gb).term = Term::Br(to_out.clone());
    f.block_mut(fb).term = if rp.enter_on_true {
        Term::CondBr(ran, to_fix, to_out)
    } else {
        Term::CondBr(ran, to_out, to_fix)
    };
    for t in f.blocks[l.header].term.targets_mut() {
        if t.block.0 as usize == out {
            t.block = fb;
        }
    }
}

// TRLC-LINKS: REQ-TC-321
/// Copies the header's instructions to the end of the preheader with the header's
/// parameters replaced by the entry arguments; the copy of the condition.
pub(crate) fn ran_in_preheader(f: &mut Function, l: &Loop, rp: &RanParts) -> Value {
    let Term::Br(t) = &f.blocks[l.pre].term else {
        unreachable!("loopcopy: the preheader ends in br header");
    };
    let mut map: BTreeMap<Value, Value> = f.blocks[l.header]
        .params
        .iter()
        .copied()
        .zip(t.args.iter().copied())
        .collect();
    for i in &rp.insts {
        let mut c = i.clone();
        for a in &mut c.args {
            *a = map.get(a).copied().unwrap_or(*a);
        }
        let r = f.new_value(i.ty.unwrap());
        map.insert(i.result.unwrap(), r);
        c.result = Some(r);
        f.blocks[l.pre].insts.push(c);
    }
    map.get(&rp.cond).copied().unwrap_or(rp.cond)
}

// TRLC-LINKS: REQ-TC-322
/// A `cbr` whose two targets are empty blocks (no parameters, no instructions, no loop
/// data) that branch to the same block with the same arguments, or one of them that block
/// itself, becomes a `br` to it.
fn fold_empty_diamonds(f: &mut Function) {
    for b in 0..f.blocks.len() {
        let Term::CondBr(_, x, y) = &f.blocks[b].term else {
            continue;
        };
        if f.blocks[b].wcet_guard.is_some() {
            continue;
        }
        let (x, y) = (through_empty(f, x), through_empty(f, y));
        if x == y {
            f.blocks[b].term = Term::Br(x);
            f.blocks[b].prob = None;
        }
    }
}

// TRLC-LINKS: REQ-TC-322
/// Where target `t` leads: through an empty forwarding block to its own target.
fn through_empty(f: &Function, t: &Target) -> Target {
    let d = &f.blocks[t.block.0 as usize];
    let empty = d.params.is_empty() && d.insts.is_empty() && t.args.is_empty();
    match &d.term {
        Term::Br(n) if empty && unmarked(d) && n.block != t.block => n.clone(),
        _ => t.clone(),
    }
}

// TRLC-LINKS: REQ-TC-322
/// Whether block `d` carries no loop data and no versioning guard mark.
fn unmarked(d: &BlockData) -> bool {
    d.loop_count.is_none() && d.wcet_guard.is_none()
}
