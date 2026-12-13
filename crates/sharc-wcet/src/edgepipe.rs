// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Pipeline stalls charged on the edge that causes them.
//!
//! The analysis state at an instruction carries the union of the last two instructions of
//! every path to it ([`crate::pipe::PipeState`]), so a stall that only one incoming edge can
//! cause is charged on every execution: a DAG register set just before a `DO` stalls the
//! loop's first instruction once per entry, but the joined state charges it on every
//! iteration. Here an instruction whose predecessors are all analysed instructions keeps the
//! smallest stall of its incoming edges, and each edge carries the rest of its own stall.
//! Sound: the edge's pipeline state (the predecessor's own [`crate::pipe::PipeInfo`] as k-1,
//! the predecessor's joined k-1 as k-2) covers every path over that edge, and the split is
//! only made when those edge states join to exactly the state the instruction was costed with.

use crate::explore::{Func, Key};
use crate::pipe::{info_of, stalls, PipeState};
use crate::state::State;
use crate::wcet::Graph;
use crate::Analyzer;
use sharc_isa::Insn;

/// An analysed instruction node: its address, instruction and state.
struct At<'a> {
    pc: u32,
    insn: &'a Insn,
    st: &'a State,
}

// TRLC-LINKS: REQ-TC-464
/// Node `i` as an analysed instruction.
fn at<'a>(f: &'a Func, insns: &'a [Option<Insn>], i: usize) -> Option<At<'a>> {
    let nd = &f.nodes[i];
    match (&nd.key, &insns[i], &nd.state) {
        (Key::Insn(pc, _), Some(insn), Some(st)) => Some(At { pc: *pc, insn, st }),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-464
/// Whether executing `a` may write a peripheral IOP register (as the explorer's `Exec::info`).
fn iop_write(an: &Analyzer, a: &At) -> bool {
    let mut s = a.st.clone();
    s.exec(a.insn, a.pc, &an.facts)
        .iter()
        .any(|x| x.write && an.regions.of(x.addr).iop_periph)
}

// TRLC-LINKS: REQ-TC-464
/// The pipeline state on the edge from `p` into its successor.
fn edge_pipe(an: &Analyzer, p: &At) -> PipeState {
    p.st.pipe.push(info_of(p.insn, iop_write(an, p)))
}

// TRLC-LINKS: REQ-TC-464
/// The stall node `i` was costed with and, per predecessor, its stall on that edge; `None`
/// when a predecessor is not an analysed instruction or the edge states do not join to the
/// state `i` was costed with.
fn edge_stalls(
    an: &Analyzer,
    (f, insns): (&Func, &[Option<Insn>]),
    (i, preds): (usize, &[usize]),
) -> Option<(u32, Vec<u32>)> {
    let a = at(f, insns, i)?;
    let mut pipes = Vec::with_capacity(preds.len());
    for &p in preds {
        pipes.push(edge_pipe(an, &at(f, insns, p)?));
    }
    let joined = pipes.iter().copied().reduce(PipeState::join)?;
    if joined != a.st.pipe {
        return None;
    }
    let w = iop_write(an, &a);
    let all = stalls(a.insn, &a.st.pipe, w);
    let per: Vec<u32> = pipes.iter().map(|pp| stalls(a.insn, pp, w)).collect();
    per.iter().all(|&s| s <= all).then_some((all, per))
}

// TRLC-LINKS: REQ-TC-464
/// Predecessors of every node.
fn predecessors(f: &Func) -> Vec<Vec<usize>> {
    let mut preds = vec![vec![]; f.nodes.len()];
    for (p, nd) in f.nodes.iter().enumerate() {
        for &s in nd.succs.keys() {
            preds[s].push(p);
        }
    }
    preds
}

// TRLC-LINKS: REQ-TC-464
/// Moves the part of each instruction's stall that only some incoming edges cause from the
/// node's cost onto those edges of `g`.
pub fn split(an: &Analyzer, (f, insns): (&Func, &[Option<Insn>]), g: &mut Graph) {
    for (i, preds) in predecessors(f).iter().enumerate() {
        if preds.len() < 2 {
            continue;
        }
        if let Some(st) = edge_stalls(an, (f, insns), (i, preds)) {
            move_to_edges(g, (i, preds), st);
        }
    }
}

// TRLC-LINKS: REQ-TC-464
/// Node `i` keeps the smallest edge stall `per` of its predecessors `preds`; each edge gets
/// the rest of its own (`all`: the stall the node was costed with).
fn move_to_edges(g: &mut Graph, (i, preds): (usize, &[usize]), (all, per): (u32, Vec<u32>)) {
    let Some(&min) = per.iter().min() else {
        return;
    };
    g.cost[i] -= u64::from(all - min);
    for (&p, &s) in preds.iter().zip(&per) {
        if let Some(c) = g.succs[p].get_mut(&i) {
            *c += u64::from(s - min);
        }
    }
}
