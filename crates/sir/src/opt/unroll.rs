// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Complete unrolling of small single-chain counted loops (`unroll_small_loops`, docs/architecture.md).

use super::util::{apply_subst, const_of, def_of};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Largest trip count of a loop that [`unroll_small_loops`] unrolls completely.
pub const UNROLL_TRIPS: i64 = 4;

/// Parsed header compare and exit geometry for [`unroll_small_loops`].
struct HeaderInfo {
    tb: usize,
    xb: usize,
    iv: Value,
    nv: Value,
    ipos: usize,
    uns: bool,
}

/// Verified plan for unrolling one small counted loop.
struct UnrollPlan {
    h: usize,
    e: usize,
    xb: usize,
    chain: Vec<usize>,
    init: Vec<Value>,
    back: Vec<Value>,
    trips: i64,
    binsts: Vec<Inst>,
}

// TRLC-LINKS: REQ-TC-209
/// Complete unrolling of counted loops with a constant trip count of at most
/// [`UNROLL_TRIPS`]: header `H(i, ..)` holding only `c = cmp.lt i, n` (`i0`, `n` constants,
/// signed) and `cbr c, B(), X()`, a single body block `B` ending in `br H(i + 1, ..)`. The
/// copies of `B` run in sequence in one block; the exit sees the last copy's values. This
/// exposes the enclosing loop (e.g. a filter's tap loop of 3) to strength reduction and
/// modulo scheduling.
pub fn unroll_small_loops(f: &mut Function) -> bool {
    let mut any = false;
    while unroll_one(f) {
        any = true;
    }
    any
}

// TRLC-LINKS: REQ-TC-209
/// The chain of body blocks from `tb` (each with one predecessor, no parameters, a plain
/// branch to the next, at most 9) that ends in the branch back to `h`: the blocks and the
/// back edge's arguments.
fn body_chain(
    (f, preds): (&Function, &[Vec<Block>]),
    h: usize,
    tb: usize,
) -> Option<(Vec<usize>, Vec<Value>)> {
    let mut chain = vec![tb];
    loop {
        let cb = *chain.last().unwrap();
        let blk = &f.blocks[cb];
        if preds[cb].len() != 1 || !blk.params.is_empty() || chain.len() > 8 {
            return None;
        }
        match &blk.term {
            Term::Br(t) if t.block.0 as usize == h => return Some((chain, t.args.clone())),
            Term::Br(t) if t.args.is_empty() && !chain.contains(&(t.block.0 as usize)) => {
                chain.push(t.block.0 as usize)
            }
            _ => return None,
        }
    }
}

// TRLC-LINKS: REQ-TC-209
/// Trips of `i0..n` in the counter's signedness.
fn const_trips(uns: bool, i0: i64, n: i64) -> i64 {
    if uns {
        (n as u32 as i64) - (i0 as u32 as i64)
    } else {
        (n as i32 as i64) - (i0 as i32 as i64)
    }
}

// TRLC-LINKS: REQ-TC-209
/// `trips` copies of the body `binsts` with the header parameters `hparams` mapped per
/// trip (from `init`, then the back edge's `back`): the instructions and the parameters'
/// values after the last trip.
fn trip_copies(
    f: &mut Function,
    (hparams, binsts): (&[Value], &[Inst]),
    (init, back, trips): (Vec<Value>, &[Value], i64),
) -> (Vec<Inst>, Vec<Value>) {
    let mut cur: Vec<Value> = init;
    let mut out: Vec<Inst> = Vec::new();
    for _ in 0..trips {
        let mut map: BTreeMap<Value, Value> = hparams.iter().copied().zip(cur).collect();
        for i in binsts {
            out.push(copy_inst(f, &mut map, i));
        }
        cur = back.iter().map(|a| *map.get(a).unwrap_or(a)).collect();
    }
    (out, cur)
}

// TRLC-LINKS: REQ-TC-209
/// A copy of `i` with a fresh result (recorded in `map`) and its operands through `map`.
fn copy_inst(f: &mut Function, map: &mut BTreeMap<Value, Value>, i: &Inst) -> Inst {
    let mut j = i.clone();
    if let Some(r) = i.result {
        let nr = f.new_value(f.ty(r));
        map.insert(r, nr);
        j.result = Some(nr);
    }
    j.args = i.args.iter().map(|a| *map.get(a).unwrap_or(a)).collect();
    j
}

// TRLC-LINKS: REQ-TC-209
/// Matches the single `cmp.lt iv, nv` instruction of a header block, returning `(iv, nv, uns)`.
fn match_header_cmp(f: &Function, hb: &BlockData, c: Value) -> Option<(Value, Value, bool)> {
    let [cmp] = hb.insts.as_slice() else {
        return None;
    };
    if cmp.result != Some(c) || cmp.op != Opcode::Cmp {
        return None;
    }
    if !matches!(cmp.imm, Imm::Cond(Cond::Lt)) {
        return None;
    }
    let uns = match f.ty(cmp.args[0]) {
        Type::I32 => false,
        Type::U32 => true,
        _ => return None,
    };
    Some((cmp.args[0], cmp.args[1], uns))
}

// TRLC-LINKS: REQ-TC-209
/// Matches a single-instruction `cmp.lt iv, nv` header ending in an argument-free `cbr`.
fn match_unroll_header(f: &Function, h: usize) -> Option<HeaderInfo> {
    let hb = &f.blocks[h];
    let Term::CondBr(c, t, x) = &hb.term else {
        return None;
    };
    if !t.args.is_empty() || !x.args.is_empty() {
        return None;
    }
    let (iv, nv, uns) = match_header_cmp(f, hb, *c)?;
    let ipos = hb.params.iter().position(|&p| p == iv)?;
    let (tb, xb) = (t.block.0 as usize, x.block.0 as usize);
    if tb == h || xb == h || tb == xb {
        return None;
    }
    Some(HeaderInfo {
        tb,
        xb,
        iv,
        nv,
        ipos,
        uns,
    })
}

// TRLC-LINKS: REQ-TC-209
/// Returns whether `next` is a non-saturating `iv + 1` defined inside `chain`.
fn step_is_plus_one(f: &Function, chain: &[usize], (iv, next): (Value, Value)) -> bool {
    let Some((b, k)) = def_of(f, next) else {
        return false;
    };
    let i = &f.blocks[b].insts[k];
    if !chain.contains(&b) || i.op != Opcode::Add || i.flags.sat {
        return false;
    }
    i.args[0] == iv && const_of(f, i.args[1]) == Some(1)
}

// TRLC-LINKS: REQ-TC-209
/// Finds the single preheader entry block and its initial branch arguments to `h`.
fn single_entry_init(
    f: &Function,
    preds: &[Vec<Block>],
    (h, latch): (usize, usize),
) -> Option<(usize, Vec<Value>)> {
    let entries: Vec<usize> = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|&p| p != latch)
        .collect();
    if entries.len() != 1 || preds[h].len() != 2 {
        return None;
    }
    let e = entries[0];
    match &f.blocks[e].term {
        Term::Br(t) if t.block.0 as usize == h => Some((e, t.args.clone())),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-209
/// Checks whether header `h` heads a small constant-trip loop eligible for full unrolling.
fn find_unroll_plan(f: &Function, preds: &[Vec<Block>], h: usize) -> Option<UnrollPlan> {
    let hdr = match_unroll_header(f, h)?;
    let (chain, back) = body_chain((f, preds), h, hdr.tb)?;
    let latch = *chain.last()?;
    let (e, init) = single_entry_init(f, preds, (h, latch))?;
    let (i0, n) = (const_of(f, init[hdr.ipos])?, const_of(f, hdr.nv)?);
    let trips = const_trips(hdr.uns, i0, n);
    if !step_is_plus_one(f, &chain, (hdr.iv, back[hdr.ipos])) {
        return None;
    }
    if !(1..=UNROLL_TRIPS).contains(&trips) {
        return None;
    }
    let binsts: Vec<Inst> = chain
        .iter()
        .flat_map(|&b| f.blocks[b].insts.iter().cloned())
        .collect();
    if binsts.len() as i64 * trips > 96 {
        return None;
    }
    if binsts
        .iter()
        .any(|i| matches!(i.op, Opcode::Stack) || i.flags.vol)
    {
        return None;
    }
    Some(UnrollPlan {
        h,
        e,
        xb: hdr.xb,
        chain,
        init,
        back,
        trips,
        binsts,
    })
}

// TRLC-LINKS: REQ-TC-209
/// Applies an [`UnrollPlan`], replacing the loop with sequential body copies in a new block.
fn apply_unroll_plan(f: &mut Function, plan: UnrollPlan) {
    let hparams = f.blocks[plan.h].params.clone();
    let (out, cur) = trip_copies(
        f,
        (&hparams, &plan.binsts),
        (plan.init, &plan.back, plan.trips),
    );
    let u = f.add_block();
    f.blocks[u.0 as usize].insts = out;
    f.blocks[u.0 as usize].term = Term::Br(Target {
        block: Block(plan.xb as u32),
        args: vec![],
    });
    if let Term::Br(t) = &mut f.blocks[plan.e].term {
        t.block = u;
        t.args.clear();
    }
    // The exit and everything after it see the last values of the header parameters.
    let map: BTreeMap<Value, Value> = hparams.into_iter().zip(cur).collect();
    // The old header and body become unreachable; drop their references first.
    f.blocks[plan.h].insts.clear();
    f.blocks[plan.h].term = Term::Unreachable;
    for b in &plan.chain {
        f.blocks[*b].insts.clear();
        f.blocks[*b].term = Term::Unreachable;
    }
    apply_subst(f, &map);
}

// TRLC-LINKS: REQ-TC-209
/// Unrolls the first eligible small counted loop in `f`, returning whether one was unrolled.
fn unroll_one(f: &mut Function) -> bool {
    let preds = f.preds();
    // Section loops of filter cascades keep their trip count: they are interchanged with the
    // sample loop around them (`interchange`, which runs later), not unrolled.
    let sections = if f.attrs.version() {
        crate::interchange::section_loops(f)
    } else {
        BTreeSet::new()
    };
    for h in 1..f.blocks.len() {
        if sections.contains(&h) {
            continue;
        }
        if let Some(plan) = find_unroll_plan(f, &preds, h) {
            apply_unroll_plan(f, plan);
            return true;
        }
    }
    false
}
