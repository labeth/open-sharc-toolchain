// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Whole-loop lane plan of a hot innermost loop body for a SIMD-resident loop (lane groups:
//! `docs/faust.md`).
//!
//! The lane interleaver ([`super`]) accepts a lane pair only when the interleaved *scalar*
//! code does not raise the R-register peak (`sched::MAX_PEAK_INCREASE`), which rejects every
//! pair that is only worth it as SIMD code (rotary's horn and drum chains lie ~300
//! instructions apart). This planner judges a pairing the way a SIMD-resident loop pays for
//! it: a pair is one instruction for two operations and its value takes one R/S register pair,
//! a value that must change lanes costs a transfer, an operation without a partner runs in
//! PEx (or in both PEs when its inputs are the same in both lanes: "dup").
//!
//! Seeds come first from what the SIR knows about the lanes: the interleaver's matched chains
//! (`lanes` facts, store pairs, reductions, loop-carried values), then every remaining
//! operation takes its best partner (nearest first). Lane adapters are exact:
//! commuting an add or multiply, the sign fold `a - c*s == a + (-c)*s` for a
//! product with an invariant factor, and the pad multiply `u - w == u + w*(-1.0)`
//! (`SIR_LANEPLAN_PAD=0` turns the pad off; tests in `tests::pad_*` prove it on the SHARC
//! arithmetic model).
//!
//! Report only (`SIR_LANEPLAN=1`, one line per planned block on stderr); the plan is also
//! recorded for the backend ([`take_plans`], format in [`BlockPlan`]) and its state-word pairs
//! feed the pair layout ([`crate::pairlayout`]) when that is on.

mod cost;
mod grow;
mod loopview;

use super::deps::{BlockDag, FuncMem};
use crate::ir::*;
use crate::opt::Assumed;
use std::cell::RefCell;

pub(super) use grow::Planner;

/// Blocks with fewer instructions are not planned (latch copies, small loops).
const MIN_PLAN_INSTS: usize = 64;
/// Bodies with more instructions are not planned (compile time).
const MAX_PLAN_INSTS: usize = 2500;

/// How one pair joins its two operations into one SIMD operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Adapter {
    /// The same operation (operands possibly commuted).
    Same,
    /// Float add (one lane) against float subtract of a product with a loop-invariant factor:
    /// the factor's lane-pair constant holds `-c` in the subtracting lane (no extra operation).
    SignFold,
    /// Float add against float subtract: the subtracting lane's operand is multiplied by
    /// `-1.0` (the adding lane's by `1.0`) in one extra paired multiply.
    Pad,
}

/// One lane pair of a plan, by SIR values of the block's instructions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LanePair {
    /// Results of the lane-0 and lane-1 operations (`None` for a store).
    pub lane0: Option<Value>,
    pub lane1: Option<Value>,
    /// Instruction indices in the block as planned (before the interleaver reorders it).
    pub at: (usize, usize),
    pub op: Opcode,
    pub adapter: Adapter,
}

/// The lane plan of one hot loop body block, exported to the backend.
///
/// Format (for a backend lane planner; [`take_plans`]): `func` names the function
/// and `block` the loop header block of the planned innermost loop (the whole body, hot blocks
/// merged in reverse post-order, is planned as one block); `pairs` are the operation pairs
/// (lane 0, lane 1) by SIR result value (values are global to the function, so they name the
/// same operations after the SIR passes; the backend maps them to virtual registers at
/// instruction selection), each with its adapter and its instruction indices in the merged
/// block; `dup` are the results computed alike in both lanes (inputs equal in both lanes);
/// `words` are the state words (index of the pointer parameter, lane-0 word offset, lane-1
/// word offset) that the plan pairs as one SIMD access. Operations not named are solo (PEx,
/// PEy don't-care). Recorded per module; [`take_plans`] hands them over once.
#[derive(Clone, Debug, Default)]
pub struct BlockPlan {
    pub func: String,
    pub block: usize,
    pub pairs: Vec<LanePair>,
    pub dup: Vec<Value>,
    pub words: Vec<(u32, i64, i64)>,
}

thread_local! {
    static PLANS: RefCell<Vec<BlockPlan>> = const { RefCell::new(Vec::new()) };
}

// TRLC-LINKS: REQ-TC-770
/// Whether the planner runs (`SIR_LANEPLAN=1`).
pub fn enabled() -> bool {
    std::env::var("SIR_LANEPLAN").is_ok_and(|v| v == "1")
}

// TRLC-LINKS: REQ-TC-770
/// Whether the (1, -1) pad multiply may join an add with a subtract (on unless
/// `SIR_LANEPLAN_PAD=0`).
pub(super) fn pads_on() -> bool {
    std::env::var("SIR_LANEPLAN_PAD").map_or(true, |v| v != "0")
}

// TRLC-LINKS: REQ-TC-770
/// The plans recorded since the last call, for the backend (taken, not copied).
pub fn take_plans() -> Vec<BlockPlan> {
    PLANS.with(|p| std::mem::take(&mut *p.borrow_mut()))
}

// TRLC-LINKS: REQ-TC-770
/// Forgets the plans of an earlier module (called when the SIR passes start).
pub(crate) fn reset() {
    PLANS.with(|p| p.borrow_mut().clear());
}

// TRLC-LINKS: REQ-TC-770
/// Whether a path of at least one edge leads from block `from` to block `to`.
pub(super) fn reaches(f: &Function, from: usize, to: usize) -> bool {
    reaches_avoiding(f, (from, to), None)
}

// TRLC-LINKS: REQ-TC-770
/// Whether a path of at least one edge leads from `from` to `to` without passing through
/// `avoid`.
pub(super) fn reaches_avoiding(
    f: &Function,
    (from, to): (usize, usize),
    avoid: Option<usize>,
) -> bool {
    let mut seen = vec![false; f.blocks.len()];
    let mut work = vec![from];
    while let Some(b) = work.pop() {
        let next: Vec<usize> = succs(&f.blocks[b].term)
            .map(|t| t.block.0 as usize)
            .collect();
        if next.contains(&to) {
            return true;
        }
        let fresh = |s: &usize| Some(*s) != avoid && !std::mem::replace(&mut seen[*s], true);
        work.extend(next.into_iter().filter(fresh));
    }
    false
}

// TRLC-LINKS: REQ-TC-770
fn succs(t: &Term) -> impl Iterator<Item = &Target> {
    let v: Vec<&Target> = match t {
        Term::Br(a) => vec![a],
        Term::CondBr(_, a, b) => vec![a, b],
        Term::Switch(_, d, cs) => std::iter::once(d).chain(cs.iter().map(|c| &c.1)).collect(),
        _ => Vec::new(),
    };
    v.into_iter()
}

// TRLC-LINKS: REQ-TC-770
/// Plans the body of every innermost loop of `f` ([`loopview`]); prints the report, records
/// the plan and notes its state-word pairs for the pair layout.
pub(super) fn plan_loops(f: &Function, assume: &Assumed) {
    if !enabled() {
        return;
    }
    for h in 0..f.blocks.len() {
        let Some(v) = loopview::view(f, h) else {
            continue;
        };
        if v.group.len() >= MIN_PLAN_INSTS && v.group.len() <= MAX_PLAN_INSTS {
            plan_view(&v, assume);
        }
    }
}

// TRLC-LINKS: REQ-TC-770
fn plan_view(v: &loopview::LoopView, assume: &Assumed) {
    let t0 = std::time::Instant::now();
    let (f, bi) = (&v.f, v.bi);
    let mem = FuncMem::new(f);
    let dag = BlockDag::build_resident(f, bi, &mem.for_block(f, bi, assume));
    let p = Planner::new((f, bi), (&dag, &mem), &v.group);
    let chains = super::match_lanes::find_chains_adapted((f, bi), &dag, &mem);
    let plan = p.plan(&chains);
    let report = cost::Report::new(&p, &plan);
    if std::env::var_os("SIR_LANEPLAN_SOLO").is_some() {
        p.dump_solo(&plan);
    }
    eprintln!(
        "laneplan {} loop bb{}: {} insts ({} cold left out): {} ({:.1} ms)",
        f.name,
        v.header,
        v.group.len(),
        v.cold,
        report,
        t0.elapsed().as_secs_f64() * 1e3
    );
    let mut exported = p.export(&plan);
    exported.block = v.header;
    note_layout((f, bi), &exported, &mem);
    PLANS.with(|x| x.borrow_mut().push(exported));
}

// TRLC-LINKS: REQ-TC-770
/// The plan's pairs of one-word loads and stores for the pair layout (ADR-TC-PAIR-LAYOUT).
fn note_layout((f, bi): (&Function, usize), plan: &BlockPlan, mem: &FuncMem) {
    let ls: Vec<(usize, usize)> = plan.pairs.iter().map(|q| q.at).collect();
    crate::pairlayout::note_pairs((f, &f.blocks[bi].insts), &|v| mem.facts.key_of(v), &ls);
}

#[cfg(test)]
mod tests;
