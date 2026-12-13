// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Late select sinking (reverse if-conversion): in a large loop body, the work that only
//! feeds the selected operands of a group of `select c, a, b` on one condition moves into a
//! region that runs only when the condition picks those operands:
//!
//! ```text
//! B:  ..., cone(a), ..., s = select c, a, b, ..., uses of s
//! B1: ... (everything else before the first use of a group select) ; cbr c, R(), J(b..)
//! R:  cone(a) in original order ; br J(a..)
//! J(s..): uses of s ...
//! ```
//!
//! (or the mirror image for the `b` side). Only pure, non-memory instructions whose every
//! use is, transitively, a selected operand of the group move, so the region only removes
//! speculation: nothing runs that the original did not run. The region is laid out inline
//! (`B1`, `R`, `J` in order), so with a cone of at least [`MIN_CONE`] cycles neither path
//! takes more cycles than the if-converted block (the skipping path costs one taken jump,
//! the region path a not-taken jump): WCET bounds do not rise.
//!
//! The pass runs late (after promotion, versioning, unswitching and if-conversion) and only
//! on loops the straight-line loop passes do not take: bodies over [`MIN_BODY`]
//! instructions (sharc-cc's modulo scheduler stops at 96 operations). [`crate::memo`]
//! runs first and leaves values of held state under selects for this pass. Design:
//! research compiler-ideas/selects/DESIGN.md section 4.2; decision ADR-TC-UNSWITCH-SINK.

use crate::ir::*;
use crate::loopcopy;
use crate::region;
use std::collections::{BTreeMap, BTreeSet};

/// Smallest loop body (SIR instructions) the pass works on.
pub const MIN_BODY: usize = 96;
/// Smallest cone (estimated cycles) worth a region under a held-state trigger.
pub const MIN_CONE: u32 = 8;
/// Smallest cone worth a region under a condition of unknown probability.
pub const MIN_CONE_UNKNOWN: u32 = 24;
/// Cycles of a taken conditional jump (1 + 3 aborted fetches, PGR 4-16) plus the flag
/// stall (PGR 4-115): what the skipping path pays.
const TAKEN: u32 = 5;
/// Cycles of a not-taken conditional jump right after its compare (PGR 4-115).
const NOT_TAKEN: u32 = 2;

/// Estimated cycles of one instruction on the 2146x (inline division and square root are
/// seed + Newton sequences; a compare that is materialised costs its flag move).
// TRLC-LINKS: REQ-TC-178, REQ-TC-179
pub(crate) fn cost(i: &Inst) -> u32 {
    match i.op {
        Opcode::Const => 0,
        Opcode::Div | Opcode::Rem => 10,
        Opcode::Sqrt => 12,
        Opcode::Cmp => 2,
        Opcode::Call | Opcode::CallInd => 20,
        _ => 1,
    }
}

/// An instruction that may move into a region: pure, no memory access, no 64-bit or
/// accumulator value (multi-instruction sequences the backend may lower to calls).
// TRLC-LINKS: REQ-TC-178
pub(crate) fn movable(f: &Function, i: &Inst) -> bool {
    let scalar = |t: Type| !(t.is_64() || matches!(t, Type::Acc | Type::Circ(_)));
    let fixed = matches!(
        i.op,
        Opcode::Load | Opcode::Stack | Opcode::Const | Opcode::Addr
    );
    let pure = !(i.op.has_side_effects() || fixed) && i.result.is_some();
    let types = i.ty.is_some_and(scalar) && i.args.iter().all(|a| scalar(f.ty(*a)));
    pure && types
}

/// `SIR_SINK=0` turns the pass off (A/B measurements).
// TRLC-LINKS: REQ-TC-178
fn off_by_env(var: &str) -> bool {
    std::env::var(var).is_ok_and(|v| v == "0")
}

/// The blocks of large innermost loops (with their loop's header parameters' held-state
/// triggers, for the probability heuristic).
// TRLC-LINKS: REQ-TC-178
pub(crate) fn large_loops(f: &Function) -> Vec<loopcopy::Loop> {
    loopcopy::innermost_loops(f)
        .into_iter()
        .filter(|l| loopcopy::size(f, l) > MIN_BODY)
        .collect()
}

/// Forms select regions in the bodies of large loops; returns whether anything changed.
// TRLC-LINKS: REQ-TC-178
pub fn sink_selects(f: &mut Function) -> bool {
    if f.attrs.opt_size || off_by_env("SIR_SINK") {
        return false;
    }
    let mut any = false;
    for _ in 0..64 {
        if !sink_one(f) {
            break;
        }
        any = true;
    }
    any
}

/// One region in some large loop, if any group pays.
// TRLC-LINKS: REQ-TC-178, REQ-TC-612
fn sink_one(f: &mut Function) -> bool {
    let found = large_loops(f).into_iter().find_map(|l| {
        let rare = triggers(f, &l);
        let mut blocks = l.body.iter().copied().filter(|b| *b != l.header);
        blocks.find_map(|b| {
            best_group(f, b, &rare).map(|g| {
                let prob = rare.contains(&g.cond).then_some(50u16);
                (b, g, prob)
            })
        })
    });
    let Some((b, g, prob)) = found else {
        return false;
    };
    if std::env::var_os("SIR_SINK_TRACE").is_some() {
        let n = (g.inside.len(), g.exported.len(), g.after.len());
        eprintln!(
            "sink {} bb{b}: cond {} inside/exported/after {:?} work {}",
            f.name, g.cond, n, g.work
        );
    }
    region::form(f, (b, prob), &g);
    true
}

/// Conditions that trigger held state (`p' = select c, new, p` as a latch argument): edges
/// and holds, true rarely (the heuristic probability of a Faust sample-and-hold trigger).
// TRLC-LINKS: REQ-TC-178
fn triggers(f: &Function, l: &loopcopy::Loop) -> BTreeSet<Value> {
    let h = Block(l.header as u32);
    let hp = &f.blocks[l.header].params;
    let latch_args: Vec<(usize, Value)> = l
        .body
        .iter()
        .flat_map(|b| f.blocks[*b].term.targets())
        .filter(|t| t.block == h)
        .flat_map(|t| t.args.iter().copied().enumerate().collect::<Vec<_>>())
        .collect();
    let defs = defs_map(f);
    let mut rare: BTreeSet<Value> = latch_args
        .iter()
        .filter_map(|(k, a)| match defs.get(a) {
            Some(i) if i.op == Opcode::Select && i.args[2] == hp[*k] => Some(i.args[0]),
            _ => None,
        })
        .collect();
    // Flags carried from a trigger or a constant (memo's `Prev(c)` and `First`).
    let flag = |a: &Value| rare.contains(a) || defs.get(a).is_some_and(|i| i.op == Opcode::Const);
    let flags: Vec<Value> = latch_args
        .iter()
        .filter(|(k, a)| f.ty(hp[*k]) == Type::I1 && flag(a))
        .map(|(k, _)| hp[*k])
        .collect();
    rare.extend(flags);
    rare.extend(rare_ors(&defs, &rare));
    rare
}

/// `or`s of rare conditions (memo's change predicates), to a fixed point.
// TRLC-LINKS: REQ-TC-178
fn rare_ors(defs: &BTreeMap<Value, &Inst>, rare: &BTreeSet<Value>) -> BTreeSet<Value> {
    let mut out = rare.clone();
    loop {
        let more: Vec<Value> = defs
            .iter()
            .filter(|(r, i)| i.op == Opcode::Or && !out.contains(*r))
            .filter(|(_, i)| i.args.iter().all(|a| out.contains(a)))
            .map(|(r, _)| *r)
            .collect();
        if more.is_empty() {
            return out;
        }
        out.extend(more);
    }
}

/// The defining instruction of every instruction result.
// TRLC-LINKS: REQ-TC-178
fn defs_map(f: &Function) -> BTreeMap<Value, &Inst> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| i.result.map(|r| (r, i)))
        .collect()
}

/// The most profitable region of block `b`, if one pays.
// TRLC-LINKS: REQ-TC-178
fn best_group(f: &Function, b: usize, rare: &BTreeSet<Value>) -> Option<region::Plan> {
    let uses = region::uses_map(f);
    let bd = &f.blocks[b];
    let mut conds: Vec<Value> = Vec::new();
    for i in bd.insts.iter().filter(|i| i.op == Opcode::Select) {
        if !conds.contains(&i.args[0]) {
            conds.push(i.args[0]);
        }
    }
    conds
        .into_iter()
        .filter_map(|c| region::plan(f, (b, &uses), c))
        .map(|p| (gain(&p, rare.contains(&p.cond)), p))
        .filter(|(gn, _)| *gn > 0)
        .max_by_key(|(gn, _)| *gn)
        .map(|(_, p)| p)
}

/// Expected cycles a region saves per iteration in sixteenths (negative: it costs), with
/// the probability 1/16 for held-state triggers and 1/2 otherwise. Zero when the work is
/// below [`MIN_CONE`] ([`MIN_CONE_UNKNOWN`] without a trigger): then a path could get
/// slower, or join moves and flag stalls eat the gain (measured on flanger).
// TRLC-LINKS: REQ-TC-178
fn gain(p: &region::Plan, rare: bool) -> i64 {
    let min = if rare { MIN_CONE } else { MIN_CONE_UNKNOWN };
    if p.work < min {
        return 0;
    }
    let (a, k) = (p.work as i64 * 16, p.removed as i64 * 16);
    let q = if rare { 1 } else { 8 };
    let region = (16 - q) * TAKEN as i64 + q * (NOT_TAKEN as i64 * 16 + a) / 16;
    a + k - region
}
