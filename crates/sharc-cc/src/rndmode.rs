// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Placement of the MODE1 RND32 switches of 40-bit floating-point code (`SHARC_CC_RND_PLACE`,
//! on by default; `0` leaves the windows of instruction selection, joined only within straight
//! code by [`crate::peep::merge_rnd40`]). Design: docs/perf.md, "Rounding-mode placement".
//!
//! The chip rounds float results to 32 bits while RND32 is set and to 40 while it is clear
//! (PGR 3-37); the ABI has it set at every function boundary (docs/abi.md). Instruction
//! selection puts each 40-bit operation in a window of its own, `BIT CLR; NOP; op; BIT SET; NOP`.
//! This pass takes the windows as a statement of what each instruction needs, removes them all,
//! and places switches afresh over the whole function:
//!
//! 1. Every instruction demands 32-bit rounding, demands 40-bit rounding, or gives the same bits
//!    in both modes ([`Need`]). A call, a return and assembly demand 32-bit rounding.
//! 2. Within straight code, operations that do not depend on each other are grouped by their
//!    demand where that saves switches ([`cluster`]).
//! 3. The points between two demands, and the control-flow edges, are the edges of a graph whose
//!    capacities are the cycles of a switch there times the estimated executions. With two
//!    modes, a cheapest placement is a minimum cut between the 32-bit and the 40-bit demands,
//!    which maximum flow finds exactly. (Lazy code motion, the usual method, never puts a switch
//!    on a path that had none; a switch has no effect but on the mode, so that restriction buys
//!    nothing here, and the cut is optimal for the frequencies.) Among the cheapest cuts the
//!    one with the fewest switches, then the one with the least code in 40-bit mode, is taken.
//! 4. Switches go on the cut: before the next demand, at the end of a block, or on an edge.
//! 5. The result is checked on its own terms ([`check`]): the mode of every instruction is
//!    computed forwards from the switches, must not depend on the path, and must be the one the
//!    instruction demands. A function that fails keeps its windows.
//!
//! Which operations are free of the mode (all of it modelled by `sir::arith`, checked against
//! that model by the tests below):
//! - Everything that is not a float operation, and the fixed-point multiplier: RND32 acts on
//!   floating-point inputs and results only (PGR 3-37, A-5; PRM 3-6, REGF_MODE1).
//! - `FLOAT`: always rounds at the 40-bit boundary (PGR 3-37). `RND`: reads 40 bits and rounds
//!   to 32 (PGR 11-33).
//! - `PASS`, `ABS`, negation, `MIN`, `MAX`, `CLIP`, `COPYSIGN`, `COMP`, `SCALB`, `FIX`, `TRUNC`,
//!   `MANT`, `LOGB`, `RECIPS`, `RSQRTS` when every float operand is a 32-bit value (the 8 low
//!   bits clear, or a NaN): the result has no more significant bits than the operands, and the
//!   exponent ranges of the two formats are the same, so there is nothing to round.
//!
//! `float` additions, subtractions and multiplications are not: rounding a sum or product to 40
//! bits and that to 32 rounds twice, which is harmless in general only if the first rounding
//! keeps 49 bits of a sum (2 p + 1, Figueroa 1995) and the 48 of a product, and 40-bit values
//! have 32. 1 + (2^-24 + 2^-40) is an example.

use crate::mir::{Comp, MFunc, Op1, Op2, Reg, Sys, MI, RND32};
use crate::regalloc::Cfg;
use sharc_isa::machine::Extra;
use std::collections::{BTreeMap, BTreeSet};

mod cluster;
mod cut;
#[cfg(test)]
mod tests;

/// What an instruction needs of RND32.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Need {
    /// The same bits in either mode.
    Any,
    /// RND32 set: rounding to 32 bits (`float` operations, calls, returns, assembly).
    R32,
    /// RND32 clear: rounding to 40 bits.
    R40,
}

// TRLC-LINKS: REQ-TC-1540
/// Whether switches are placed (`SHARC_CC_RND_PLACE`; on by default).
fn enabled() -> bool {
    std::env::var("SHARC_CC_RND_PLACE").as_deref() != Ok("0")
}

// TRLC-LINKS: REQ-TC-1540, REQ-TC-1543
/// Places the RND32 switches of `mf` (module doc). Whether it did: a function with a window
/// that does not close in its block, or that touches RND32 in another way (a system register
/// intrinsic of the source), is left as it is.
pub fn place(mf: &mut MFunc) -> bool {
    if !enabled() {
        return false;
    }
    let Some(mut lifted) = lift(mf) else {
        return false;
    };
    let mut needs = needs(mf, (&lifted.insts, &lifted.wide));
    cluster::cluster(mf, &mut lifted, &mut needs);
    let mut out = mf.clone();
    out.insts = lifted.insts;
    let Some(placed) = switched(&out, &needs) else {
        return false;
    };
    let (insts, tags) = placed;
    out.insts = insts;
    out.next_label = max_label(&out.insts).max(mf.next_label);
    let want: Vec<Need> = tags
        .iter()
        .map(|t| t.map_or(Need::Any, |k| needs[k]))
        .collect();
    if let Err(e) = check(&out, &want) {
        debug_assert!(false, "{}: rounding-mode placement: {e}", mf.name);
        return false;
    }
    *mf = out;
    true
}

/// The instructions without their windows, and which of them were inside one.
struct Lifted {
    insts: Vec<MI>,
    wide: Vec<bool>,
}

// TRLC-LINKS: REQ-TC-1543
/// The bits a `BIT op MODE1` changes include RND32.
fn on_rnd32(mi: &MI) -> bool {
    matches!(mi, MI::Bit(_, Sys::Mode1, m) if m & RND32 != 0)
}

// TRLC-LINKS: REQ-TC-1543
/// Whether `mi` reads or writes MODE1 as a register (its value shows RND32).
fn names_mode1(mi: &MI) -> bool {
    let (d, u) = mi.defs_uses();
    d.iter().chain(&u).any(|r| *r == Reg::Sys(Sys::Mode1))
        || matches!(mi, MI::Mov(_, a, b) if [*a, *b].contains(&Reg::Sys(Sys::Mode1)))
}

// TRLC-LINKS: REQ-TC-1540
/// The instructions of effect latency after a MODE1 write (two in external memory, PGR table
/// A-11).
fn latency(mf: &MFunc) -> usize {
    1 + usize::from(mf.external_code)
}

// TRLC-LINKS: REQ-TC-1543
/// `mf`'s instructions with the windows of instruction selection taken out; `None` when RND32
/// is used in any other way, or there is no window.
fn lift(mf: &MFunc) -> Option<Lifted> {
    let nops = latency(mf);
    let mut out = Lifted {
        insts: Vec::new(),
        wide: Vec::new(),
    };
    let (mut inside, mut windows, mut k) = (false, 0, 0);
    while k < mf.insts.len() {
        let mi = &mf.insts[k];
        if on_rnd32(mi) {
            borders(&mf.insts[k..], (inside, nops)).then_some(())?;
            inside = !inside;
            windows += 1;
            k += 1 + nops;
        } else {
            stays(mi, inside).then_some(())?;
            out.insts.push(mi.clone());
            out.wide.push(inside);
            k += 1;
        }
    }
    (windows > 0 && !inside).then_some(out)
}

// TRLC-LINKS: REQ-TC-1543
/// `code` starts with the switch that ends the window (`inside`) or begins one, and its `nops`.
fn borders(code: &[MI], (inside, nops): (bool, usize)) -> bool {
    let op = if inside { "SET" } else { "CLR" };
    let slots = code.get(1..=nops);
    code[0] == MI::Bit(op, Sys::Mode1, RND32)
        && slots.is_some_and(|s| s.iter().all(|m| *m == MI::Nop))
}

// TRLC-LINKS: REQ-TC-1543
/// `mi` may stay where the windows go: it does not name MODE1, and control does not enter or
/// leave a window (`inside`) at it.
fn stays(mi: &MI, inside: bool) -> bool {
    let other = matches!(mi, MI::Label(_) | MI::Raw(_) | MI::Asm(_));
    let ends_block = other || (mi.is_branch() && !is_fixup(mi));
    !(names_mode1(mi) || inside && ends_block)
}

// TRLC-LINKS: REQ-TC-1540
/// The conditional call of a fix-up stub (it comes back, so it ends no block).
fn is_fixup(mi: &MI) -> bool {
    matches!(mi, MI::Comp(_, Comp::Fixup(..)))
}

/// How a computation depends on RND32.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    /// Not at all.
    Free,
    /// Only through the low 8 bits of its operands.
    Exact,
    /// It rounds.
    Rounds,
}

// TRLC-LINKS: REQ-TC-1540
/// The class of a two-operand operation (module doc).
fn op2_class(op: Op2) -> Class {
    match op {
        Op2::Add | Op2::Sub | Op2::AddCi | Op2::SubCi => Class::Free,
        Op2::And | Op2::Or | Op2::Xor | Op2::Min | Op2::Max | Op2::Clip => Class::Free,
        Op2::Lshift | Op2::Ashift | Op2::Rot | Op2::Mul(..) | Op2::FloatBy => Class::Free,
        Op2::FMin | Op2::FMax | Op2::FCopysign | Op2::FClip => Class::Exact,
        Op2::FixBy | Op2::TruncBy | Op2::Scalb => Class::Exact,
        Op2::FAdd | Op2::FSub | Op2::FMul => Class::Rounds,
    }
}

// TRLC-LINKS: REQ-TC-1540
/// The class of a one-operand operation (module doc).
fn op1_class(op: Op1) -> Class {
    match op {
        Op1::FPass | Op1::FNeg | Op1::FAbs | Op1::Fix | Op1::Trunc => Class::Exact,
        Op1::Recips | Op1::Rsqrts | Op1::Mant | Op1::Logb => Class::Exact,
        _ => Class::Free,
    }
}

// TRLC-LINKS: REQ-TC-1540
/// The class of a computation. The 64-bit float operations (ADSP-2156x) count as rounding: the
/// conversions among them do depend on RND32 (PRM 20-36).
fn class(c: &Comp) -> Class {
    match c {
        Comp::Op2(op, ..) => op2_class(*op),
        Comp::Op1(op, ..) => op1_class(*op),
        Comp::FComp(..) | Comp::Fixup(..) => Class::Exact,
        Comp::Dp(..) => Class::Rounds,
        _ => Class::Free,
    }
}

// TRLC-LINKS: REQ-TC-1540
/// The virtual registers that only ever hold 32-bit values: the 8 low bits clear, or a NaN.
/// Every definition is a load of a 32-bit word or an immediate (the low bits fill with zeros,
/// PGR 2-2), a fixed-point result (PGR 3-37), a float result rounded to 32 bits, or a copy of
/// such a register. A value from a call, a parameter, assembly or a native 40-bit word (a load
/// to a register of [`MFunc::wide`], REQ-TC-1527) may have low bits set.
fn narrow_regs(mf: &MFunc, (insts, wide): (&[MI], &[bool])) -> BTreeSet<Reg> {
    let mut dirty: BTreeSet<Reg> = BTreeSet::new();
    let mut written: BTreeSet<Reg> = BTreeSet::new();
    let mut copies: Vec<(Reg, Reg)> = Vec::new();
    for (mi, wide) in insts.iter().zip(wide) {
        let defs = mi.defs_uses().0.into_iter().filter(|r| r.is_virtual());
        written.extend(defs.clone());
        match mi {
            MI::Mov(_, _, s) if s.is_virtual() => copies.extend(defs.map(|d| (d, *s))),
            MI::Ld(r, ..) if mf.is_wide(*r) => dirty.extend(defs),
            mi if narrow_def(mi, *wide) => {}
            _ => dirty.extend(defs),
        }
    }
    spread(&copies, &written, dirty)
}

// TRLC-LINKS: REQ-TC-1540
/// Whether `mi`, no copy, writes 32-bit values only.
fn narrow_def(mi: &MI, wide: bool) -> bool {
    match mi {
        MI::Ld(..) | MI::Li(..) | MI::SlotAddr(..) | MI::Modify(..) | MI::ModifyM(..) => true,
        MI::Comp(_, c) => narrow_result(c, wide),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-1540
/// The registers `written` that neither are `dirty` nor copy, over any number of `copies`
/// (to, from), a dirty or unwritten one.
fn spread(
    copies: &[(Reg, Reg)],
    written: &BTreeSet<Reg>,
    mut dirty: BTreeSet<Reg>,
) -> BTreeSet<Reg> {
    loop {
        let known = dirty.len();
        let from = |s: &Reg| dirty.contains(s) || !written.contains(s);
        let more: Vec<Reg> = copies.iter().filter(|c| from(&c.1)).map(|c| c.0).collect();
        dirty.extend(more);
        if dirty.len() == known {
            return written.difference(&dirty).copied().collect();
        }
    }
}

// TRLC-LINKS: REQ-TC-1540
/// Whether the result of `c`, from inside a 40-bit window (`wide`) or not, is a 32-bit value.
fn narrow_result(c: &Comp, wide: bool) -> bool {
    match c {
        Comp::Op2(Op2::FloatBy, ..) | Comp::Op1(Op1::Float, ..) => false,
        // Fixed-point results.
        Comp::Op2(Op2::FixBy | Op2::TruncBy, ..) => true,
        Comp::Op1(Op1::Fix | Op1::Trunc | Op1::Mant, ..) => true,
        c => class(c) == Class::Free || !wide,
    }
}

// TRLC-LINKS: REQ-TC-1540
/// What each instruction needs; `wide`: the ones instruction selection put in a window.
fn needs(mf: &MFunc, (insts, wide): (&[MI], &[bool])) -> Vec<Need> {
    let narrow = narrow_regs(mf, (insts, wide));
    insts
        .iter()
        .zip(wide)
        .map(|(mi, wide)| need(mi, *wide, &narrow))
        .collect()
}

// TRLC-LINKS: REQ-TC-1540, REQ-TC-1542
fn need(mi: &MI, wide: bool, narrow: &BTreeSet<Reg>) -> Need {
    let free = match mi {
        MI::Comp(_, c) => match class(c) {
            Class::Free => true,
            Class::Exact => mi.defs_uses().1.iter().all(|r| narrow.contains(r)),
            Class::Rounds => false,
        },
        mi => computes_nothing(mi),
    };
    match (free, wide) {
        (true, _) => Need::Any,
        (false, true) => Need::R40,
        (false, false) => Need::R32,
    }
}

// TRLC-LINKS: REQ-TC-1540
/// Moves, memory accesses, address arithmetic, control flow within the function, markers, and
/// the switches of other MODE1 bits (ALUSAT around a saturating operation). Not among them:
/// calls, returns, assembly, IDLE.
fn computes_nothing(mi: &MI) -> bool {
    use MI::*;
    matches!(
        mi,
        Jump(..)
            | Do(..)
            | LoopEnd(_)
            | Label(_)
            | Loc(..)
            | Use(_)
            | Def(_)
            | Nop
            | Bit(..)
            | Mov(..)
            | Li(..)
            | Ld(..)
            | St(..)
            | MrCopy(..)
            | Modify(..)
            | ModifyM(..)
            | SlotAddr(..)
            | CircSet(..)
            | CircClr(_)
    )
}

/// How control reaches a block from another.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Via {
    /// The jump at the end of the source.
    Taken,
    /// Falling through (also out of a hardware loop, behind its `LoopEnd`).
    Fall,
    /// Into the body of a hardware loop from its `DO` or its end: no code fits there.
    Loop,
}

/// A control-flow edge between blocks.
#[derive(Clone, Copy, Debug)]
struct Edge {
    from: usize,
    to: usize,
    via: Via,
}

/// The function being switched: its instructions, blocks, control-flow edges and estimated
/// executions.
struct Shape<'a> {
    mf: &'a MFunc,
    g: Cfg,
    edges: Vec<Edge>,
    freq: Vec<u64>,
}

impl<'a> Shape<'a> {
    // TRLC-LINKS: REQ-TC-1540
    /// `None` for control flow this pass does not know (filled delay slots, indirect jumps).
    fn new(mf: &'a MFunc) -> Option<Self> {
        let odd = |m: &MI| {
            matches!(
                m,
                MI::Jump(_, _, true) | MI::JumpInd(..) | MI::RestoreRet(_) | MI::Multi(_)
            )
        };
        if mf.insts.iter().any(odd) {
            return None;
        }
        let g = crate::regalloc::cfg(mf);
        let edges = edges(mf, &g);
        let all = crate::regalloc::frequencies_scaled(mf);
        let shares = shares(mf, g.blocks.len(), &edges);
        let blocks = g.blocks.iter().zip(shares);
        let freq = blocks.map(|(b, s)| (all[b.0] * s).max(1)).collect();
        Some(Shape { mf, g, edges, freq })
    }

    // TRLC-LINKS: REQ-TC-1540
    /// Where code at the end of block `b` goes: before the jump or loop instruction that ends
    /// it, else after its last instruction.
    fn tail(&self, b: usize) -> usize {
        let (_, e) = self.g.blocks[b];
        let last = &self.mf.insts[e - 1];
        let ends = matches!(last, MI::Jump(..) | MI::Do(..) | MI::LoopEnd(_));
        e - usize::from(ends)
    }
}

/// The share of a block that always runs.
const ALWAYS: u64 = 1 << 10;

// TRLC-LINKS: REQ-TC-1540
/// How often each of the `n` blocks runs for one run of the loop body (or function) it is in, in
/// parts of [`ALWAYS`]: every way out of a block counts alike, the ways back to a loop's start
/// not at all. A switch then goes into an arm of a branch rather than beside it. A function with
/// branch probabilities has them in its frequencies already ([`MFunc::label_freq`]).
fn shares(mf: &MFunc, n: usize, edges: &[Edge]) -> Vec<u64> {
    if mf.label_freq.values().any(|f| *f != 1000) {
        return vec![ALWAYS; n];
    }
    let ahead = |b: usize| edges.iter().filter(move |e| e.from == b && e.to > b);
    let mut share = vec![0; n];
    share[0] = ALWAYS;
    for b in 0..n {
        share[b] = share[b].clamp(1, ALWAYS);
        let ways = ahead(b).count() as u64;
        ahead(b).for_each(|e| share[e.to] += share[b] / ways);
    }
    share
}

// TRLC-LINKS: REQ-TC-1540
/// The control-flow edges of `g`, each jump target and fall-through on its own.
fn edges(mf: &MFunc, g: &Cfg) -> Vec<Edge> {
    let all = g.succs.iter().enumerate();
    all.flat_map(|(from, succs)| succs.iter().map(move |&to| (from, to)))
        .flat_map(|(from, to)| {
            let vias = vias(mf, g, (from, to));
            vias.iter().map(move |&via| Edge { from, to, via })
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-1540
/// The ways from block `from` to its successor `to`.
fn vias(mf: &MFunc, g: &Cfg, (from, to): (usize, usize)) -> &'static [Via] {
    let next = to == from + 1;
    match &mf.insts[g.blocks[from].1 - 1] {
        MI::Do(..) => &[Via::Loop],
        MI::LoopEnd(_) if !next => &[Via::Loop],
        MI::Jump(None, ..) => &[Via::Taken],
        MI::Jump(Some(_), l, _) if next && starts_with(mf, g.blocks[to], *l) => {
            &[Via::Taken, Via::Fall]
        }
        MI::Jump(Some(_), ..) if !next => &[Via::Taken],
        _ => &[Via::Fall],
    }
}

// TRLC-LINKS: REQ-TC-1540
/// The labels block `(s, e)` starts with include `l`.
fn starts_with(mf: &MFunc, (s, e): (usize, usize), l: u32) -> bool {
    mf.insts[s..e]
        .iter()
        .take_while(|m| crate::is_marker(m))
        .any(|m| *m == MI::Label(l))
}

/// The cost of one switch, by place.
struct Costs {
    /// Capacity per execution, and of the switch itself (the tie-break).
    each: u64,
    once: u64,
    /// The extra jump of a block made for an edge.
    jump: u64,
    size: bool,
}

/// Static switches count this fraction of an execution's cycle.
const GRAIN: u64 = 64;

impl Costs {
    // TRLC-LINKS: REQ-TC-1540
    fn new(mf: &MFunc) -> Self {
        let cycles = 1 + latency(mf) as u64 + mode_write_extra();
        Costs {
            each: cycles * GRAIN,
            once: 1,
            jump: 4 * GRAIN,
            size: mf.opt_size,
        }
    }

    // TRLC-LINKS: REQ-TC-1540
    /// The capacity of a place that runs `freq` times (with -Os every place counts alike, the
    /// executions break ties).
    fn at(&self, freq: u64, jump: bool) -> u64 {
        let each = self.each + if jump { self.jump } else { 0 };
        if self.size {
            return (each << 32) + freq.min(1 << 31);
        }
        each * freq.min(1 << 40) + self.once
    }
}

// TRLC-LINKS: REQ-TC-1540
/// The cycles a MODE1 write takes beyond its issue cycle.
fn mode_write_extra() -> u64 {
    u64::from(crate::target::machine().extra(Extra::ModeWrite))
}

/// A run of instructions of one block with the same need (those without a need between them
/// included): the first one that has it.
struct Run {
    first: usize,
    need: Need,
}

impl Run {
    // TRLC-LINKS: REQ-TC-1540
    fn node(&self) -> usize {
        if self.need == Need::R32 {
            N32
        } else {
            N40
        }
    }
}

/// A place a switch may go to, between two nodes of the graph.
#[derive(Clone, Copy, Debug)]
enum Place {
    /// Before instruction `at`.
    Before(usize),
    /// At the end of a block, before its jump or loop instruction ([`Shape::tail`]).
    Tail(usize),
    /// On edge `edges[k]`.
    On(usize),
}

/// The network and its places with the nodes they join. Nodes: the two demands, and the mode at
/// the start and at the end of each block.
struct Graph {
    places: Vec<(usize, usize, Place)>,
    net: cut::Net,
}

/// The node of the 32-bit and of the 40-bit demands.
const N32: usize = 0;
const N40: usize = 1;

// TRLC-LINKS: REQ-TC-1540
/// The runs of block `(s, e)`.
fn runs(needs: &[Need], (s, e): (usize, usize)) -> Vec<Run> {
    let mut out: Vec<Run> = Vec::new();
    for (k, need) in needs.iter().enumerate().take(e).skip(s) {
        let same = out.last().is_some_and(|r| r.need == *need);
        if *need == Need::Any || same {
            continue;
        }
        out.push(Run {
            first: k,
            need: *need,
        });
    }
    out
}

// TRLC-LINKS: REQ-TC-1540
/// The graph of `sh` with the demands `needs`.
fn graph(sh: &Shape, needs: &[Need]) -> Graph {
    let costs = Costs::new(sh.mf);
    let mut gr = Graph {
        places: Vec::new(),
        net: cut::Net::new(2 + 2 * sh.g.blocks.len()),
    };
    let node = |b: usize, end: bool| 2 + 2 * b + usize::from(end);
    for (b, &range) in sh.g.blocks.iter().enumerate() {
        let cap = costs.at(sh.freq[b], false);
        let mut at = node(b, false);
        for r in runs(needs, range) {
            gr.net.join(at, r.node(), cap);
            gr.places.push((at, r.node(), Place::Before(r.first)));
            at = r.node();
        }
        gr.net.join(at, node(b, true), cap);
        gr.places.push((at, node(b, true), Place::Tail(b)));
    }
    // Entered with RND32 set.
    gr.net.join(N32, node(0, false), cut::NEVER);
    let ways = Ways::new(sh);
    for (k, e) in sh.edges.iter().enumerate() {
        let (a, z) = (node(e.from, true), node(e.to, false));
        gr.net.join(a, z, edge_cap((sh, &ways), e, &costs));
        gr.places.push((a, z, Place::On(k)));
    }
    gr
}

/// How many ways lead into and out of each block (the function's entry is one).
struct Ways {
    ins: Vec<usize>,
    outs: Vec<usize>,
}

impl Ways {
    // TRLC-LINKS: REQ-TC-1540
    fn new(sh: &Shape) -> Self {
        let n = sh.g.blocks.len();
        let (mut ins, mut outs) = (vec![0; n], vec![0; n]);
        ins[0] = 1;
        for e in &sh.edges {
            ins[e.to] += 1;
            outs[e.from] += 1;
        }
        Ways { ins, outs }
    }
}

// TRLC-LINKS: REQ-TC-1540
/// The capacity of an edge. One that is its source's only way out or its target's only way in
/// needs no code of its own: the end or the start of that block does.
fn edge_cap((sh, ways): (&Shape, &Ways), e: &Edge, costs: &Costs) -> u64 {
    let needless = ways.outs[e.from] == 1 || ways.ins[e.to] == 1;
    if needless || e.via == Via::Loop || counted_label(sh, e) {
        return cut::NEVER;
    }
    let freq = (sh.freq[e.from] / ways.outs[e.from] as u64).min(sh.freq[e.to]);
    costs.at(freq, e.via == Via::Taken)
}

// TRLC-LINKS: REQ-TC-1540
/// Whether `e` enters a block whose label counts the jumps to it (a guard's fallback,
/// [`MFunc::guards`], [`MFunc::short_fallbacks`]): they keep their target.
fn counted_label(sh: &Shape, e: &Edge) -> bool {
    let range = sh.g.blocks[e.to];
    let mut ls = sh.mf.guards.iter().map(|g| g.0);
    ls.any(|l| starts_with(sh.mf, range, l))
        || sh
            .mf
            .short_fallbacks
            .iter()
            .any(|l| starts_with(sh.mf, range, *l))
}

/// Instructions, each with the index of the one it was before (None: new).
type Tagged = (Vec<MI>, Vec<Option<usize>>);

/// The switches of a function: before instruction `at`, `true` to 40 bits; and those on
/// taken jumps, by (target block, mode), with the jumping blocks.
#[derive(Default)]
struct Switches {
    before: BTreeMap<usize, bool>,
    /// At the end of a block.
    tail: BTreeMap<usize, bool>,
    /// Between a block that falls through and the next one, by the next one.
    fall: BTreeMap<usize, bool>,
    taken: BTreeMap<usize, (bool, Vec<usize>)>,
}

// TRLC-LINKS: REQ-TC-1540
/// `mf`'s instructions with switches on a cheapest cut between the demands `needs`; `None` for
/// control flow [`Shape::new`] does not know.
fn switched(mf: &MFunc, needs: &[Need]) -> Option<Tagged> {
    let sh = Shape::new(mf)?;
    let gr = graph(&sh, needs);
    let forty = gr.net.sink_side(N32, N40)?;
    let mut sw = Switches::default();
    for (a, z, place) in &gr.places {
        if forty[*a] == forty[*z] {
            continue;
        }
        let to40 = forty[*z];
        match *place {
            Place::Before(at) => {
                sw.before.insert(at, to40);
            }
            Place::Tail(b) => {
                sw.tail.insert(b, to40);
            }
            Place::On(k) => on_edge(&sh.edges[k], to40, &mut sw),
        }
    }
    emit(&sh, &sw)
}

// TRLC-LINKS: REQ-TC-1540
fn on_edge(e: &Edge, to40: bool, sw: &mut Switches) {
    if e.via == Via::Taken {
        // The mode at the start of the target is one for all its edges, so is the switch.
        let t = sw.taken.entry(e.to).or_insert_with(|| (to40, Vec::new()));
        t.1.push(e.from);
    } else {
        sw.fall.insert(e.to, to40);
    }
}

// TRLC-LINKS: REQ-TC-1540
/// The switch to 40-bit (`to40`) or 32-bit rounding with its effect latency.
fn switch(mf: &MFunc, to40: bool) -> Vec<MI> {
    let op = if to40 { "CLR" } else { "SET" };
    let mut v = vec![MI::Bit(op, Sys::Mode1, RND32)];
    v.extend(std::iter::repeat_n(MI::Nop, latency(mf)));
    v
}

// TRLC-LINKS: REQ-TC-1540
/// The instructions of `sh` with the switches `sw`. The switch of the taken jumps to a block
/// stands right before it under a label of its own, which they then go to; code that falls into
/// the block takes the same switch if it needs it, else a jump over it.
fn emit(sh: &Shape, sw: &Switches) -> Option<Tagged> {
    let first = sh.mf.next_label + 1;
    let labels: BTreeMap<usize, u32> = sw.taken.keys().copied().zip(first..).collect();
    let mut out = Out {
        code: (Vec::new(), Vec::new()),
        next: first + labels.len() as u32,
    };
    let blocks = sh.g.blocks.iter().enumerate();
    let starts: BTreeMap<usize, usize> = blocks.map(|(b, r)| (r.0, b)).collect();
    let tails: BTreeMap<usize, bool> = sw.tail.iter().map(|(b, m)| (sh.tail(*b), *m)).collect();
    let targets = retargets(sh, sw, &labels);
    for (k, mi) in sh.mf.insts.iter().enumerate() {
        out.switch(sh.mf, tails.get(&k));
        if let Some(b) = starts.get(&k) {
            out.extra(before_block(sh, sw, (*b, labels.get(b).copied()))?);
        }
        out.switch(sh.mf, sw.before.get(&k));
        out.push(retargeted(mi, targets.get(&k))?, Some(k));
    }
    // A switch at the end of a function that runs off its end (a call that does not return).
    out.switch(sh.mf, tails.get(&sh.mf.insts.len()));
    Some(out.code)
}

// TRLC-LINKS: REQ-TC-1540
/// The jumps (by index) that go to a switch before their target, and its label.
fn retargets(sh: &Shape, sw: &Switches, labels: &BTreeMap<usize, u32>) -> BTreeMap<usize, u32> {
    let jump = |b: &usize| sh.g.blocks[*b].1 - 1;
    let of = |(to, (_, from)): (&usize, &(bool, Vec<usize>))| {
        let l = labels[to];
        from.iter().map(|b| (jump(b), l)).collect::<Vec<_>>()
    };
    sw.taken.iter().flat_map(of).collect()
}

// TRLC-LINKS: REQ-TC-1540
/// `mi`, a jump to go to `target` if there is one.
fn retargeted(mi: &MI, target: Option<&u32>) -> Option<MI> {
    match (mi, target) {
        (MI::Jump(c, _, db), Some(l)) => Some(MI::Jump(*c, *l, *db)),
        (_, Some(_)) => None,
        (m, None) => Some(m.clone()),
    }
}

/// The function being written: its code so far and the next free label.
struct Out {
    code: Tagged,
    next: u32,
}

impl Out {
    // TRLC-LINKS: REQ-TC-1540
    fn push(&mut self, mi: MI, tag: Option<usize>) {
        self.code.0.push(mi);
        self.code.1.push(tag);
    }

    // TRLC-LINKS: REQ-TC-1540
    /// The switch to 40-bit rounding (`true`) or 32-bit rounding, if any.
    fn switch(&mut self, mf: &MFunc, to40: Option<&bool>) {
        if let Some(to40) = to40 {
            self.extra(switch(mf, *to40));
        }
    }

    // TRLC-LINKS: REQ-TC-1540, REQ-TC-1542
    /// New instructions. Right behind a hardware loop they go under a label the loop jumps to:
    /// the loop passes ([`crate::sched`], [`crate::simd`]) take a loop's exit from the jump
    /// behind it, and send a second copy of the loop there. The jump to the next instruction
    /// goes in the end ([`crate::peep`]).
    fn extra(&mut self, code: Vec<MI>) {
        let behind_loop = matches!(self.code.0.last(), Some(MI::LoopEnd(_)));
        if behind_loop && matches!(code.first(), Some(MI::Bit(..))) {
            self.push(MI::Jump(None, self.next, false), None);
            self.push(MI::Label(self.next), None);
            self.next += 1;
        }
        code.into_iter().for_each(|m| self.push(m, None));
    }
}

// TRLC-LINKS: REQ-TC-1540
/// The code between block `b - 1` and block `b`: the switch of the edges into `b` that have one
/// ([`emit`]), under label `l` for the jumps.
fn before_block(sh: &Shape, sw: &Switches, (b, l): (usize, Option<u32>)) -> Option<Vec<MI>> {
    let falls = sw.fall.get(&b);
    let Some(l) = l else {
        return Some(falls.map_or(Vec::new(), |to40| switch(sh.mf, *to40)));
    };
    let to40 = sw.taken.get(&b)?.0;
    let fallen_into = sh.edges.iter().any(|e| e.to == b && e.via == Via::Fall);
    let mut v = Vec::new();
    if fallen_into && falls.is_none() {
        let (s, e) = sh.g.blocks[b];
        let own = sh.mf.insts[s..e].iter().find_map(|m| match m {
            MI::Label(l) => Some(*l),
            _ => None,
        })?;
        v.push(MI::Jump(None, own, false));
    }
    v.push(MI::Label(l));
    v.extend(switch(sh.mf, to40));
    Some(v)
}

// TRLC-LINKS: REQ-TC-1541
/// The largest label of `insts`.
fn max_label(insts: &[MI]) -> u32 {
    let l = insts.iter().filter_map(|m| match m {
        MI::Label(l) => Some(*l),
        _ => None,
    });
    l.max().unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-1541
/// Whether every instruction of `mf` runs in the mode it needs, `want`: the mode before each is
/// computed forwards over the control-flow graph from RND32 set at the entry, through the
/// switches, whose effect must be past their latency; two paths may not bring different modes.
/// This does not use the cut or its graph.
fn check(mf: &MFunc, want: &[Need]) -> Result<(), String> {
    let g = crate::regalloc::cfg(mf);
    let mut at: Vec<Option<bool>> = vec![None; g.blocks.len()];
    at[0] = Some(false);
    let mut work = vec![0];
    while let Some(b) = work.pop() {
        let forty = check_block(mf, want, (g.blocks[b], at[b] == Some(true)))?;
        work.extend(g.succs[b].iter().filter(|t| at[**t].is_none()));
        let differs = |t: &&usize| *at[**t].get_or_insert(forty) != forty;
        if let Some(t) = g.succs[b].iter().find(differs) {
            return Err(format!("two modes at block {t}"));
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-1541
/// The mode at the end of block `(s, e)` entered in mode `forty`.
fn check_block(
    mf: &MFunc,
    want: &[Need],
    ((s, e), mut forty): ((usize, usize), bool),
) -> Result<bool, String> {
    for (k, want) in want.iter().enumerate().take(e).skip(s) {
        forty = step(mf, k, forty)?;
        let wrong = if forty { Need::R32 } else { Need::R40 };
        if *want == wrong {
            return Err(format!("`{}` in the wrong mode", mf.insts[k].asm(&mf.name)));
        }
    }
    Ok(forty)
}

// TRLC-LINKS: REQ-TC-1541
/// The mode after instruction `k`, which runs in mode `forty` (a switch: followed by its
/// latency in NOPs, so the next instruction that matters has the new mode).
fn step(mf: &MFunc, k: usize, forty: bool) -> Result<bool, String> {
    let mi = &mf.insts[k];
    if !on_rnd32(mi) {
        return Ok(forty);
    }
    let slots = mf.insts.get(k + 1..k + 1 + latency(mf));
    if !slots.is_some_and(|s| s.iter().all(|m| *m == MI::Nop)) {
        return Err("a switch without its latency".into());
    }
    match mi {
        MI::Bit("CLR", _, RND32) => Ok(true),
        MI::Bit("SET", _, RND32) => Ok(false),
        _ => Err("an unknown RND32 write".into()),
    }
}
