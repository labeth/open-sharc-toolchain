// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Full unrolling of loops with a constant trip count, nested and multi-block, and scalar
//! replacement of small local arrays.
//!
//! A natural loop with one header `H`, one latch, one entry edge `E -> H` (a plain branch),
//! the only exit on the header's `cbr` and no other exit is unrolled when its trip count is a
//! known constant: the counter is a header parameter entering as a constant and stepped by
//! `add`, `sub`, `mul` or `shl` with a constant on the back edge, compared with a constant
//! in the header. The trip count is found by running the counter (wrapping 32-bit
//! arithmetic, the compare's own signedness), so `h *= 2` and strided loops count too. The
//! loop is replaced by one copy of the header's instructions and the body per trip and a final
//! copy of the header's instructions (the exit sees the header values of the last trip).
//! Inner loops are copied with their body and unrolled by a later round once their bounds
//! fold to constants (the outer loop first: a Hadamard butterfly's `a < NL` step `2 * h`).
//!
//! Budget: at most [`MAX_TRIPS`] trips and [`LOOP_BUDGET`] copied instructions per loop,
//! and a function grows by at most a quarter of its size (or `LOOP_BUDGET`, whichever is
//! larger) per call, except by loops over a small local array ([`addresses_slot`]). Which
//! loops are worth it: [`worth`].
//!
//! The decision is ADR-TC-UNROLL in model/decisions.yml; measurements in docs/perf.md
//! ("Loops: canonical counted loops, if-conversion, unrolling").

use crate::ir::*;
use crate::opt::{const_of, fold_constants, simplify};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// Largest trip count unrolled.
pub const MAX_TRIPS: u32 = 16;
/// Largest number of instructions a loop may grow to.
pub const LOOP_BUDGET: usize = 256;

// TRLC-LINKS: REQ-TC-209
fn size(f: &Function) -> usize {
    f.blocks.iter().map(|b| b.insts.len() + 1).sum()
}

// TRLC-LINKS: REQ-TC-209
/// Unrolls until nothing fits; true if anything changed.
pub fn full_unroll(f: &mut Function) -> bool {
    let start = size(f);
    let cap = start + (start / 4).max(LOOP_BUDGET);
    let mut any = false;
    for _ in 0..64 {
        if !unroll_one(f, cap) {
            break;
        }
        any = true;
        // Inner bounds made of the outer counters fold to constants; the small inner
        // loops they leave go to the chain unroller (which wants no dead predecessors).
        crate::opt::remove_unreachable(f);
        fold_constants(f);
        simplify(f);
        crate::opt::hoist_loop_constants(f);
        crate::opt::unroll_small_loops(f);
    }
    any
}

struct Loop {
    h: usize,
    latch: usize,
    entry: usize,
    blocks: BTreeSet<usize>,
    trips: u32,
    /// The body's first block (the header's in-loop target).
    first: Target,
    exit: Target,
}

// TRLC-LINKS: REQ-TC-209
fn eval_step(op: Opcode, v: u32, k: u32) -> Option<u32> {
    Some(match op {
        Opcode::Add => v.wrapping_add(k),
        Opcode::Sub => v.wrapping_sub(k),
        Opcode::Mul => v.wrapping_mul(k),
        Opcode::Shl if k < 32 => v << k,
        _ => return None,
    })
}

// TRLC-LINKS: REQ-TC-209
fn find(f: &Function, done: &BTreeSet<usize>) -> Vec<Loop> {
    let preds = f.preds();
    let idom = idoms(f);
    (0..f.blocks.len())
        .filter(|h| !done.contains(h))
        .filter_map(|h| find_at(f, (&preds, &idom), h))
        .collect()
}

// TRLC-LINKS: REQ-TC-209
/// The natural loop of header `h` with the single latch `latch`.
fn natural_loop(preds: &[Vec<Block>], h: usize, latch: usize) -> BTreeSet<usize> {
    let mut blocks: BTreeSet<usize> = [h, latch].into_iter().collect();
    let mut work = vec![latch];
    while let Some(b) = work.pop() {
        if b == h {
            continue;
        }
        let new: Vec<usize> = preds[b]
            .iter()
            .map(|p| p.0 as usize)
            .filter(|p| blocks.insert(*p))
            .collect();
        work.extend(new);
    }
    blocks
}

// TRLC-LINKS: REQ-TC-209
/// No exit but the header's, and no stack slot made inside the loop.
fn closed(f: &Function, h: usize, blocks: &BTreeSet<usize>) -> bool {
    let leaves = |b: usize| {
        let term = &f.blocks[b].term;
        matches!(term, Term::Ret(_) | Term::Unreachable)
            || term
                .targets()
                .iter()
                .any(|t| !blocks.contains(&(t.block.0 as usize)))
    };
    let stack = |b: usize| f.blocks[b].insts.iter().any(|i| i.op == Opcode::Stack);
    blocks
        .iter()
        .all(|b| (*b == h || !leaves(*b)) && !stack(*b))
}

// TRLC-LINKS: REQ-TC-209
/// The arguments of block `b`'s plain branch to `h`.
fn args_to(f: &Function, b: usize, h: usize) -> Option<&[Value]> {
    match &f.blocks[b].term {
        Term::Br(t) if t.block.0 as usize == h => Some(&t.args),
        _ => None,
    }
}

/// How the counter runs: its type's signedness, the condition that keeps looping (the
/// counter on the left), entry value, bound, step operation and constant.
struct Counter {
    signed: bool,
    cond: Cond,
    i0: u32,
    n: u32,
    op: Opcode,
    k: u32,
}

impl Counter {
    // TRLC-LINKS: REQ-TC-209
    /// The header's compare holds for counter value `v`.
    fn holds(&self, v: u32) -> bool {
        let o = if self.signed {
            (v as i32).cmp(&(self.n as i32))
        } else {
            v.cmp(&self.n)
        };
        use std::cmp::Ordering::*;
        match self.cond {
            Cond::Eq => o == Equal,
            Cond::Ne => o != Equal,
            Cond::Lt => o == Less,
            Cond::Le => o != Greater,
            Cond::Gt => o == Greater,
            Cond::Ge => o != Less,
        }
    }

    // TRLC-LINKS: REQ-TC-209
    /// Trips until the condition fails (`on_true`: the loop is on the true edge), or None
    /// above [`MAX_TRIPS`] or for a step that cannot be evaluated.
    fn trips(&self, on_true: bool) -> Option<u32> {
        let mut v = self.i0;
        let mut trips = 0;
        while self.holds(v) == on_true {
            trips += 1;
            if trips > MAX_TRIPS {
                return None;
            }
            v = eval_step(self.op, v, self.k)?;
        }
        Some(trips)
    }
}

// TRLC-LINKS: REQ-TC-209
/// The counter compared in header `h` by `c`: a header parameter entering as a constant
/// (`init`), stepped on the back edge (`next`) by a constant, against a constant.
fn counter(
    f: &Function,
    (h, c, blocks): (usize, Value, &BTreeSet<usize>),
    (init, next): (&[Value], &[Value]),
) -> Option<Counter> {
    let hb = &f.blocks[h];
    let ci = hb.insts.iter().find(|i| i.result == Some(c))?;
    let Imm::Cond(mut cond) = ci.imm else {
        return None;
    };
    if ci.op != Opcode::Cmp {
        return None;
    }
    let (mut a, mut b) = (ci.args[0], ci.args[1]);
    if !hb.params.contains(&a) {
        std::mem::swap(&mut a, &mut b);
        cond = cond.swap();
    }
    let ty = f.ty(a);
    if !matches!(ty, Type::I32 | Type::U32) {
        return None;
    }
    let ipos = hb.params.iter().position(|p| *p == a)?;
    let (i0, n) = (const_of(f, init[ipos])?, const_of(f, b)?);
    let si = blocks
        .iter()
        .flat_map(|b| f.blocks[*b].insts.iter())
        .find(|i| i.result == Some(next[ipos]))?;
    if si.args.len() != 2 || si.args[0] != a || si.flags.sat {
        return None;
    }
    let k = const_of(f, si.args[1])?;
    Some(Counter {
        signed: ty == Type::I32,
        cond,
        i0: i0 as u32,
        n: n as u32,
        op: si.op,
        k: k as u32,
    })
}

// TRLC-LINKS: REQ-TC-209
/// A loop with a constant trip count at header `h`.
fn find_at(
    f: &Function,
    (preds, idom): (&[Vec<Block>], &[Option<Block>]),
    h: usize,
) -> Option<Loop> {
    let Term::CondBr(c, t, x) = &f.blocks[h].term else {
        return None;
    };
    if t.block == x.block {
        return None;
    }
    let back: Vec<usize> = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|p| dominates(idom, Block(h as u32), Block(*p as u32)))
        .collect();
    let [latch] = back[..] else { return None };
    if preds[h].len() != 2 {
        return None;
    }
    let entry = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .find(|p| *p != latch)?;
    let blocks = natural_loop(preds, h, latch);
    let (tin, xin) = (
        blocks.contains(&(t.block.0 as usize)),
        blocks.contains(&(x.block.0 as usize)),
    );
    let (first, exit, on_true) = match (tin, xin) {
        (true, false) => (t.clone(), x.clone(), true),
        (false, true) => (x.clone(), t.clone(), false),
        _ => return None,
    };
    if first.block.0 as usize == h || !closed(f, h, &blocks) {
        return None;
    }
    let edges = (args_to(f, entry, h)?, args_to(f, latch, h)?);
    let trips = counter(f, (h, *c, &blocks), edges)?.trips(on_true)?;
    (trips > 0).then_some(Loop {
        h,
        latch,
        entry,
        blocks,
        trips,
        first,
        exit,
    })
}

// TRLC-LINKS: REQ-TC-209
/// The counter of loop `l` indexes two local arrays of two words.
fn indexes_pairs(f: &Function, l: &Loop) -> bool {
    let counters = &f.blocks[l.h].params;
    let indexed: BTreeSet<_> = l
        .blocks
        .iter()
        .flat_map(|b| &f.blocks[*b].insts)
        .filter(|i| i.op == Opcode::PtrAdd && counters.contains(&i.args[1]))
        .map(|i| i.args[0])
        .collect();
    f.blocks[0]
        .insts
        .iter()
        .filter(|i| i.op == Opcode::Stack && i.imm == Imm::Int(2))
        .filter(|i| i.result.is_some_and(|s| indexed.contains(&s)))
        .nth(1)
        .is_some()
}

// TRLC-LINKS: REQ-TC-209
/// Worth unrolling. A loop holding inner loops: always (its copies' inner bounds fold to
/// constants, and the inner loops are then unrolled or pipelined on their own; shaper2's
/// two polyphase branches -15 %, the FDN butterfly). A single-block (or chain) body: only
/// more than 4 trips over a local array (the indices become constants, FDN's line loops);
/// chains of up to 4 trips stay with `unroll_small_loops` and its smaller budget, since a
/// copy of a big chain as straight-line code loses its software pipelining (NAM's channel
/// loops measured 1 % slower). Make an exception when the two trips index multiple
/// local pairs: scalar replacement then removes several streams from the loop.
/// Branchy bodies (not if-converted): like inner loops.
fn worth(f: &Function, l: &Loop) -> bool {
    let (preds, idom) = (f.preds(), idoms(f));
    let nested = l.blocks.iter().any(|b| {
        *b != l.h
            && preds[*b]
                .iter()
                .any(|p| dominates(&idom, Block(*b as u32), *p))
    });
    let chain = l
        .blocks
        .iter()
        .all(|b| *b == l.h || matches!(f.blocks[*b].term, Term::Br(_)));
    if nested || !chain {
        return true;
    }
    if l.trips == 2 {
        return indexes_pairs(f, l);
    }
    l.trips > 4 && addresses_slot(f, l, i64::MIN..=i64::MAX)
}

// TRLC-LINKS: REQ-TC-209, REQ-TC-204
/// The loop's instructions use an entry-block stack slot whose size (in words) is in `words`.
///
/// With `2..=16` (the slots [`split_slots`] scalarises) the loop is exempt from the function's
/// growth cap, though not from [`LOOP_BUDGET`]: once every loop over the array is unrolled its
/// offsets are constants and its loads and stores become registers, so the copies cost far
/// less than counted, and one loop left rolled keeps the whole array in memory. FDN's
/// butterfly took the cap and left its two line loops rolled: `d[8]` stayed on the stack
/// (sharc-bench fdn8.c -O2 71350 -> 44821 cycles once all three unroll).
fn addresses_slot(f: &Function, l: &Loop, words: std::ops::RangeInclusive<i64>) -> bool {
    let slots: BTreeSet<Value> = f.blocks[0]
        .insts
        .iter()
        .filter_map(|i| match (i.op, i.result, &i.imm) {
            (Opcode::Stack, Some(r), Imm::Int(n)) if words.contains(n) => Some(r),
            _ => None,
        })
        .collect();
    !slots.is_empty()
        && l.blocks.iter().any(|b| {
            f.blocks[*b]
                .insts
                .iter()
                .any(|i| i.args.iter().any(|a| slots.contains(a)))
        })
}

// TRLC-LINKS: REQ-TC-209
/// The instructions of the copies of loop `l`. Two trips over a local pair copy just the
/// header for the final one; if that is over the budget, invariant calculations are hoisted
/// first, once instead of in each copy. None if the copies still exceed the budget then.
fn copies_size(f: &mut Function, l: &Loop) -> Option<usize> {
    let body = |f: &Function| -> usize {
        let blocks = l.blocks.iter();
        blocks.map(|b| f.blocks[*b].insts.len() + 1).sum()
    };
    if l.trips != 2 || !addresses_slot(f, l, 2..=2) {
        return Some(body(f) * (l.trips as usize + 1));
    }
    let copies = |f: &Function| 2 * body(f) + f.blocks[l.h].insts.len() + 1;
    if copies(f) > LOOP_BUDGET && worth(f, l) {
        // LICM preserves block indices and edges. Keep the original
        // layout if the two copies still exceed the instruction cap.
        let mut trial = f.clone();
        crate::opt::licm(&mut trial);
        if copies(&trial) > LOOP_BUDGET {
            return None;
        }
        *f = trial;
    }
    Some(copies(f))
}

// TRLC-LINKS: REQ-TC-209
fn unroll_one(f: &mut Function, cap: usize) -> bool {
    let mut cands = find(f, &BTreeSet::new());
    // Outermost first: the loop with most blocks.
    cands.sort_by_key(|l| std::cmp::Reverse(l.blocks.len()));
    for l in cands {
        let Some(grown) = copies_size(f, &l) else {
            continue;
        };
        let capped = !addresses_slot(f, &l, 2..=16) && size(f) + grown > cap;
        if grown > LOOP_BUDGET || capped || !worth(f, &l) {
            continue;
        }
        apply(f, &l);
        return true;
    }
    false
}

// TRLC-LINKS: REQ-TC-209
/// `v` through `map` (itself when not mapped).
fn mapped(map: &BTreeMap<Value, Value>, v: Value) -> Value {
    *map.get(&v).unwrap_or(&v)
}

// TRLC-LINKS: REQ-TC-209
/// Copies of `insts` with fresh results (recorded in `map`) and operands through `map`.
fn copy_insts(f: &mut Function, insts: &[Inst], map: &mut BTreeMap<Value, Value>) -> Vec<Inst> {
    let mut out = Vec::new();
    for i in insts {
        let mut j = i.clone();
        if let Some(r) = i.result {
            let nr = f.new_value(f.ty(r));
            map.insert(r, nr);
            j.result = Some(nr);
        }
        j.args = i.args.iter().map(|a| mapped(map, *a)).collect();
        out.push(j);
    }
    out
}

// TRLC-LINKS: REQ-TC-209
/// Points the plain branch of block `from` at `to` without arguments.
fn retarget(f: &mut Function, from: usize, to: Block) {
    if let Term::Br(t) = &mut f.blocks[from].term {
        t.block = to;
        t.args = vec![];
    }
}

// TRLC-LINKS: REQ-TC-209
/// A terminator with its operands through `map` and its targets through `bmap`.
fn map_term(mut term: Term, map: &BTreeMap<Value, Value>, bmap: &BTreeMap<usize, Block>) -> Term {
    if let Term::CondBr(c, ..) | Term::Switch(c, ..) = &mut term {
        *c = mapped(map, *c);
    }
    if let Term::Ret(Some(v)) = &mut term {
        *v = mapped(map, *v);
    }
    for t in term.targets_mut() {
        for a in &mut t.args {
            *a = mapped(map, *a);
        }
        if let Some(nb2) = bmap.get(&(t.block.0 as usize)) {
            t.block = *nb2;
        }
    }
    term
}

// TRLC-LINKS: REQ-TC-209
/// Copies of `insts` with fresh results recorded in `map`, operands left as they are.
fn copy_results(f: &mut Function, insts: &[Inst], map: &mut BTreeMap<Value, Value>) -> Vec<Inst> {
    let mut out = Vec::new();
    for i in insts {
        let mut j = i.clone();
        if let Some(r) = i.result {
            let nr = f.new_value(f.ty(r));
            map.insert(r, nr);
            j.result = Some(nr);
        }
        out.push(j);
    }
    out
}

// TRLC-LINKS: REQ-TC-209
/// Fresh parameters for the copies of blocks `order` (recorded in `map`).
fn fresh_params(f: &mut Function, order: &[usize], map: &mut BTreeMap<Value, Value>) {
    for b in order {
        for p in f.blocks[*b].params.clone() {
            let np = f.new_value(f.ty(p));
            map.insert(p, np);
        }
    }
}

// TRLC-LINKS: REQ-TC-209
/// The operands and terminator of copied block `nb` through `map` and `bmap`.
fn map_block(
    f: &mut Function,
    nb: usize,
    (map, bmap): (&BTreeMap<Value, Value>, &BTreeMap<usize, Block>),
) {
    for j in &mut f.blocks[nb].insts {
        for a in &mut j.args {
            *a = mapped(map, *a);
        }
    }
    let term = f.blocks[nb].term.clone();
    f.blocks[nb].term = map_term(term, map, bmap);
}

// TRLC-LINKS: REQ-TC-209
/// One copy of the body blocks `order` (fresh parameters and results in `map`); returns the
/// copy of each block.
fn copy_body(
    f: &mut Function,
    order: &[usize],
    map: &mut BTreeMap<Value, Value>,
) -> BTreeMap<usize, Block> {
    let bmap: BTreeMap<usize, Block> = order.iter().map(|b| (*b, f.add_block())).collect();
    fresh_params(f, order, map);
    for b in order {
        let src = f.blocks[*b].clone();
        let insts = copy_results(f, &src.insts, map);
        let dst = &mut f.blocks[bmap[b].0 as usize];
        dst.params = src.params.iter().map(|p| map[p]).collect();
        dst.insts = insts;
        dst.term = src.term;
        dst.loop_count = src.loop_count;
        dst.prob = src.prob;
    }
    // Operands (after all results are known: inner loops refer back to later blocks).
    for b in order {
        map_block(f, bmap[b].0 as usize, (map, &bmap));
    }
    bmap
}

// TRLC-LINKS: REQ-TC-209
/// The last header copy `hc` leaves to the exit; the old loop is dropped and every use
/// of its header values sees the last trip's.
fn finish(f: &mut Function, l: &Loop, (hc, map): (Block, &BTreeMap<Value, Value>)) {
    let h = l.h;
    let args = l.exit.args.iter().map(|a| mapped(map, *a)).collect();
    f.blocks[hc.0 as usize].term = Term::Br(Target {
        block: l.exit.block,
        args,
    });
    let fin: BTreeMap<Value, Value> = f.blocks[h]
        .params
        .iter()
        .chain(f.blocks[h].insts.iter().filter_map(|i| i.result.as_ref()))
        .map(|v| (*v, map[v]))
        .collect();
    // The old loop becomes unreachable; drop its references first.
    for b in l.blocks.iter() {
        f.blocks[*b].insts.clear();
        f.blocks[*b].term = Term::Open;
    }
    subst_all(f, &fin);
}

// TRLC-LINKS: REQ-TC-209
fn apply(f: &mut Function, l: &Loop) {
    let h = l.h;
    let hparams = f.blocks[h].params.clone();
    let mut cur = args_to(f, l.entry, h).unwrap_or_default().to_vec();
    let order: Vec<usize> = l.blocks.iter().copied().filter(|b| *b != h).collect();
    let hinsts = f.blocks[h].insts.clone();
    // Block that branches into the current trip (patched to the trip's header copy).
    let mut from = l.entry;
    for trip in 0..=l.trips {
        let mut map: BTreeMap<Value, Value> =
            hparams.iter().copied().zip(cur.iter().copied()).collect();
        // The header's instructions for this trip.
        let hc = f.add_block();
        let insts = copy_insts(f, &hinsts, &mut map);
        f.blocks[hc.0 as usize].insts = insts;
        retarget(f, from, hc);
        if trip == l.trips {
            finish(f, l, (hc, &map));
            return;
        }
        let bmap = copy_body(f, &order, &mut map);
        // Header copy -> first body block.
        let fargs = l.first.args.iter().map(|a| mapped(&map, *a)).collect();
        f.blocks[hc.0 as usize].term = Term::Br(Target {
            block: bmap[&(l.first.block.0 as usize)],
            args: fargs,
        });
        // The latch copy's back edge goes to the next trip.
        let lc = bmap[&l.latch].0 as usize;
        cur = match &f.blocks[lc].term {
            Term::Br(t) => t.args.clone(),
            _ => unreachable!(),
        };
        from = lc;
    }
}

// TRLC-LINKS: REQ-TC-209
fn subst_all(f: &mut Function, map: &BTreeMap<Value, Value>) {
    let s = |v: &mut Value| {
        if let Some(n) = map.get(v) {
            *v = *n;
        }
    };
    for b in &mut f.blocks {
        for i in &mut b.insts {
            i.args.iter_mut().for_each(s);
        }
        match &mut b.term {
            Term::CondBr(c, ..) | Term::Switch(c, ..) => s(c),
            Term::Ret(Some(v)) => s(v),
            _ => {}
        }
        for t in b.term.targets_mut() {
            t.args.iter_mut().for_each(s);
        }
    }
}

// TRLC-LINKS: REQ-TC-204
/// The constant word offsets of slot `s` (`n` words) through which it is reached: the slot
/// itself and every `ptradd s, k` with a constant `k` in range; None if any other offset.
fn slot_offsets(f: &Function, s: Value, n: i64) -> Option<BTreeMap<Value, i64>> {
    let mut offs: BTreeMap<Value, i64> = BTreeMap::new();
    offs.insert(s, 0);
    let adds = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == Opcode::PtrAdd && i.args[0] == s);
    for i in adds {
        let k = const_of(f, i.args[1]).filter(|k| (0..n).contains(k))?;
        offs.insert(i.result.unwrap(), k);
    }
    Some(offs)
}

// TRLC-LINKS: REQ-TC-204
/// Every use of the slot's addresses `offs` is the address of a one-word, non-volatile load
/// or store, or the base of one of the `ptradd`s.
fn only_addressed(f: &Function, s: Value, offs: &BTreeMap<Value, i64>) -> bool {
    let use_ok = |i: &Inst, k: usize, a: Value| match (i.op, k) {
        (Opcode::Load, 0) => !i.flags.vol && i.ty.is_some_and(|t| t.words() == 1),
        (Opcode::Store, 0) => !i.flags.vol && f.ty(i.args[1]).words() == 1,
        (Opcode::PtrAdd, 0) => a == s,
        _ => false,
    };
    f.blocks.iter().all(|b| {
        let insts_ok = b.insts.iter().all(|i| {
            i.args
                .iter()
                .enumerate()
                .all(|(k, a)| !offs.contains_key(a) || use_ok(i, k, *a))
        });
        insts_ok && !b.term.uses().iter().any(|u| offs.contains_key(u))
    })
}

// TRLC-LINKS: REQ-TC-204
/// Slot `s` of `n` words becomes `n` one-word slots; the `ptradd`s go away and every access
/// names its word's slot.
fn replace_slot(f: &mut Function, (s, n): (Value, i64), offs: &BTreeMap<Value, i64>) {
    let mut words = Vec::new();
    let mut new = Vec::new();
    for _ in 0..n {
        let r = f.new_value(f.ty(s));
        new.push(Inst {
            result: Some(r),
            ty: Some(f.ty(s)),
            op: Opcode::Stack,
            flags: Flags::default(),
            imm: Imm::Int(1),
            args: vec![],
        });
        words.push(r);
    }
    let map: BTreeMap<Value, Value> = offs.iter().map(|(v, k)| (*v, words[*k as usize])).collect();
    let pos = f.blocks[0]
        .insts
        .iter()
        .position(|i| i.result == Some(s))
        .unwrap();
    f.blocks[0].insts.splice(pos..=pos, new);
    for b in &mut f.blocks {
        b.insts
            .retain(|i| !(i.op == Opcode::PtrAdd && map.contains_key(&i.result.unwrap())));
        for i in b
            .insts
            .iter_mut()
            .filter(|i| matches!(i.op, Opcode::Load | Opcode::Store))
        {
            i.args[0] = mapped(&map, i.args[0]);
        }
    }
}

// TRLC-LINKS: REQ-TC-204
/// Scalar replacement: an entry-block stack slot of 2..=16 words used only through constant
/// in-bounds offsets (`ptradd slot, k`, or the slot itself) as load/store addresses becomes
/// one slot per word, which `mem2reg` then promotes to SSA values.
pub fn split_slots(f: &mut Function) -> bool {
    let mut any = false;
    let slots: Vec<(Value, i64)> = f.blocks[0]
        .insts
        .iter()
        .filter_map(|i| match (i.op, i.result, &i.imm) {
            (Opcode::Stack, Some(r), Imm::Int(n)) if (2..=16).contains(n) => Some((r, *n)),
            _ => None,
        })
        .collect();
    for (s, n) in slots {
        let Some(offs) = slot_offsets(f, s, n) else {
            continue;
        };
        if only_addressed(f, s, &offs) {
            replace_slot(f, (s, n), &offs);
            any = true;
        }
    }
    any
}
