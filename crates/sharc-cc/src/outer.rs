// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Pair independent rows after allocating the scalar path. A pair with a
//! different tag or an exceptional arithmetic operand replays both rows.

use crate::mir::{Addr, Cc, Comp, Imm, MFunc, Op1, Op2, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};
use Reg::{I, M, R};
mod lanes;
mod paired;
mod plan;
mod rows;
mod streams;

use paired::Pair;
use rows::{rows, Rows};
use streams::{Carried, Streams, Strides};

// TRLC-LINKS: REQ-TC-054
fn constant(mf: &MFunc, r: Reg) -> Option<u32> {
    let mut defs = mf.insts.iter().filter(|m| m.defs_uses().0.contains(&r));
    let MI::Li(_, Imm::Num(n)) = defs.next()? else {
        return None;
    };
    defs.next().is_none().then_some(*n)
}

// TRLC-LINKS: REQ-TC-054
fn bus(p: Reg) -> bool {
    matches!(p, I(8..=15))
}

// TRLC-LINKS: REQ-TC-054
// Only pay for per-pair dispatch where the producer fills the tag array
// uniformly. This is a cost hint, never a substitute for the runtime test.
fn uniform_fill(base: &MFunc, rows: &Rows) -> Option<()> {
    let root = crate::ptr_roots::root(base, rows.tags)?;
    let mut stores = base.insts.iter().enumerate().filter_map(|(k, m)| match *m {
        MI::St(value, _, Addr::Off(p, off))
            if crate::ptr_roots::root(base, p).as_ref() == Some(&root) =>
        {
            Some((k, value, (p, off)))
        }
        _ => None,
    });
    let (k, value, (p, 0)) = stores.next()? else {
        return None;
    };
    if stores.next().is_some() || k >= rows.start {
        return None;
    }
    let h = base.insts[..k]
        .iter()
        .rposition(|m| matches!(m, MI::Do(..)))?;
    let MI::Do(r, l) = base.insts[h] else {
        return None;
    };
    let filled = (constant(base, value)?, constant(base, r)?);
    if filled != (constant(base, rows.expected)?, u32::from(rows.count)) {
        return None;
    }
    let after = &base.insts[k..rows.start];
    let latch = &after[..after.iter().position(|m| *m == MI::LoopEnd(l))?];
    (straight(latch) && latch.contains(&MI::Modify(p, p, 1))).then_some(())
}

// TRLC-LINKS: REQ-TC-054
fn straight(code: &[MI]) -> bool {
    !code
        .iter()
        .any(|m| matches!(m, MI::Jump(..) | MI::Label(_) | MI::LoopEnd(_)))
}

// TRLC-LINKS: REQ-TC-054
// Compare the shortest active scalar path (skip the initial tag branch)
// against both lane guards and the complete unbundled paired schedule.
fn scalar_cost(body: &[MI], restore: &[MI]) -> Option<usize> {
    let mut costs = vec![0usize; body.len() + 1];
    let mut labels = BTreeMap::new();
    let first = body
        .iter()
        .position(|m| matches!(m, MI::Jump(Some(_), ..)))?;
    for (k, m) in body.iter().enumerate().rev() {
        let next = costs[k + 1];
        costs[k] = match *m {
            MI::Label(l) | MI::LoopEnd(l) => {
                labels.insert(l, k);
                next
            }
            MI::Loc(..) => next,
            MI::Jump(None, l, false) => costs[*labels.get(&l)?],
            MI::Jump(Some(_), l, false) if k != first => next.min(costs[*labels.get(&l)?]),
            MI::Do(r, l) => {
                let tail = costs[*labels.get(&l)?];
                let trips = trip_count(&body[..k], r, restore)?;
                tail + next.checked_sub(tail)?.checked_mul(trips)? + 1
            }
            _ => next + 1,
        };
    }
    Some(costs[0])
}

// TRLC-LINKS: REQ-TC-054
/// The constant in the count register `r` after the code `before`, which `restore` precedes.
fn trip_count(before: &[MI], r: Reg, restore: &[MI]) -> Option<usize> {
    if let Reg::LoopImm(n) = r {
        return Some(usize::from(n));
    }
    let def = before
        .iter()
        .rev()
        .take_while(|m| !matches!(m, MI::Label(_)))
        .chain(restore)
        .find(|m| m.defs_uses().0.contains(&r))?;
    match def {
        MI::Li(_, Imm::Num(n @ 1..=65535)) => Some(*n as usize),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-054
/// The registers live after the instruction at `k` on its fall-through edge alone.
fn live_past(mf: &mut MFunc, k: usize) -> BTreeSet<Reg> {
    mf.insts.insert(k + 1, MI::Nop);
    let live = crate::slp_tv::live_after(mf, k + 1);
    mf.insts.remove(k + 1);
    live
}

// TRLC-LINKS: REQ-TC-054
/// The four highest DAG2 index registers no stream holds, those not live first.
fn scratch_registers(streams: &Streams, live: &BTreeSet<Reg>) -> Option<[Reg; 4]> {
    let mut free: Vec<_> = (8..16)
        .rev()
        .map(I)
        .filter(|r| !streams.holds(*r))
        .collect();
    free.sort_by_key(|r| live.contains(r));
    free.get(..4)?.try_into().ok()
}

// TRLC-LINKS: REQ-TC-054
fn versioned((module, base): (&sir::Module, &MFunc), mf: &mut MFunc, rows: Rows) -> Option<()> {
    uniform_fill(base, &rows)?;
    let MI::LoopEnd(label) = base.insts[rows.end] else {
        return None;
    };
    let start = mf
        .insts
        .iter()
        .position(|m| matches!(m, MI::Do(_, l) if *l == label))?;
    let end = mf.insts.iter().position(|m| *m == MI::LoopEnd(label))?;
    let streams = Streams::of((module, base), &rows, &mf.insts[..end])?;
    let body = mf
        .insts
        .get(start + 1..end.checked_sub(streams.advance.len())?)?;
    let moves_stream = |m: &MI| m.defs_uses().0.iter().any(|d| streams.holds(*d));
    if body.iter().any(moves_stream) {
        return None;
    }
    let live = crate::slp_tv::live_after(mf, start);
    // LoopEnd itself has two successors. Inspect just the exit edge.
    let after = live_past(mf, end);
    if crate::regalloc::loop_depths(mf)[start] > 1 {
        return None;
    }
    let scalar = mf.insts[start + 1..=end].to_vec();
    let scratch = scratch_registers(&streams, &live)?;
    let carried = Carried::of(mf, (start, &scalar), (&live, &after, &scratch))?;
    let pair = Pair {
        base,
        rows: &rows,
        streams: &streams,
        scratch,
        scalar: (label, &scalar),
    };
    let out = pair.code(mf, carried)?;
    mf.insts.splice(start..=end, out);
    Some(())
}

// TRLC-LINKS: REQ-TC-054
/// Whether rows of `mf`, allocated from `base`, may be paired at all.
fn eligible(module: &sir::Module, base: &MFunc, mf: &MFunc) -> bool {
    let special = [mf.opt_size, mf.external_code, mf.interrupt];
    let plain = mf.circ.is_empty() && !special.contains(&true);
    let allows = |f: &sir::Function| {
        let a = &f.attrs;
        let barred = [a.no_version, a.no_unroll, a.no_pipeline, a.wcet_safe];
        a.simd() && !barred.contains(&true) && !f.values.contains(&sir::Type::F40)
    };
    let allowed = module
        .funcs
        .iter()
        .any(|f| f.name == base.name && allows(f));
    plain && allowed && crate::target::five_stage()
}

// TRLC-LINKS: REQ-TC-054
/// Pairs the rows of the last loop of `mf` that allows it (`base` is the function before
/// allocation); whether there is one.
pub(super) fn version(module: &sir::Module, base: &MFunc, mf: &mut MFunc) -> bool {
    if !eligible(module, base, mf) {
        return false;
    }
    (0..base.insts.len())
        .rev()
        .filter_map(|start| rows(base, start))
        .any(|plan| {
            let mut trial = mf.clone();
            let done = versioned((module, base), &mut trial, plan).is_some();
            if done {
                *mf = trial;
            }
            done
        })
}
