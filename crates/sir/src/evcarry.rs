// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! A loop-carried `or` of header parameters ([`crate::evgate`]; docs/faust.md, Event
//! regions; research asm-ref/trk/GAP2.md rows E/F).
//!
//! For header parameters `p1..pm` of loop `L`, a new header parameter `M` holds
//! `or p1, .., pm` on every iteration: the preheader passes the `or` of the entry values, and
//! each latch edge passes `M` itself where it passes every `pj` back unchanged, or the `or` of
//! what it passes. A latch whose arguments are parameters of its own block gets a parameter
//! for the `or` too, filled the same way by its predecessors (Faust's post-event join: the
//! common path passes the words through, the event path computes them). The common path
//! then reads one word instead of combining `m` every iteration. Exact by induction for
//! every value of the words.

use crate::ir::*;
use crate::loopcopy::Loop;

// TRLC-LINKS: REQ-TC-730
/// Adds the header parameter `M = or ps..` to loop `l` and returns it. `ps` are parameters of
/// `l.header`.
pub(crate) fn carry_or(f: &mut Function, l: &Loop, ps: &[Value]) -> Value {
    let h = l.header;
    let idx: Vec<usize> = ps.iter().map(|p| param_index(f, h, *p)).collect();
    let m = f.add_param(Block(h as u32), Type::I32);
    let preds: Vec<usize> = f.preds()[h].iter().map(|b| b.0 as usize).collect();
    for q in preds {
        let arg = if l.body.contains(&q) {
            latch_or(f, (q, h), (&idx, ps, m))
        } else {
            edge_or(f, (q, h), (&idx, ps, m))
        };
        set_new_arg(f, (q, h), arg);
    }
    m
}

// TRLC-LINKS: REQ-TC-730
/// The position of parameter `p` of block `b`.
fn param_index(f: &Function, b: usize, p: Value) -> usize {
    let params = &f.blocks[b].params;
    params
        .iter()
        .position(|x| *x == p)
        .expect("a header parameter")
}

// TRLC-LINKS: REQ-TC-730
/// What latch `q` passes for `M`: `M` when it passes every `pj` back, a new parameter of `q`
/// when it passes parameters of `q` (filled by `q`'s predecessors), else the `or` computed
/// in `q`.
fn latch_or(
    f: &mut Function,
    (q, h): (usize, usize),
    (idx, ps, m): (&[usize], &[Value], Value),
) -> Value {
    let args = edge_args(f, (q, h), idx);
    if args.as_slice() == ps {
        return m;
    }
    let own: Option<Vec<usize>> = args
        .iter()
        .map(|a| f.blocks[q].params.iter().position(|x| x == a))
        .collect();
    let Some(own) = own.filter(|_| q != h && edges_agree(f, q)) else {
        return or_at_end(f, q, &args);
    };
    let mq = f.add_param(Block(q as u32), Type::I32);
    let preds: Vec<usize> = f.preds()[q].iter().map(|b| b.0 as usize).collect();
    for r in preds {
        let arg = edge_or(f, (r, q), (&own, ps, m));
        set_new_arg(f, (r, q), arg);
    }
    mq
}

// TRLC-LINKS: REQ-TC-730
/// What block `r` passes on its edges to `to` for the `or` of the arguments at positions
/// `idx`: `M` when they are `ps` themselves, else their `or` computed in `r`.
fn edge_or(
    f: &mut Function,
    (r, to): (usize, usize),
    (idx, ps, m): (&[usize], &[Value], Value),
) -> Value {
    let args = edge_args(f, (r, to), idx);
    if args.as_slice() == ps {
        return m;
    }
    or_at_end(f, r, &args)
}

// TRLC-LINKS: REQ-TC-730
/// The arguments at positions `idx` of `r`'s first edge to `to`. Every edge from `r` to `to`
/// must pass the same ones ([`set_new_arg`] passes one value on all of them).
fn edge_args(f: &Function, (r, to): (usize, usize), idx: &[usize]) -> Vec<Value> {
    let t = f.blocks[r]
        .term
        .targets()
        .into_iter()
        .find(|t| t.block.0 as usize == to);
    let t = t.expect("an edge");
    idx.iter().map(|k| t.args[*k]).collect()
}

// TRLC-LINKS: REQ-TC-730
/// `or vs..` appended to block `r` (before its terminator).
fn or_at_end(f: &mut Function, r: usize, vs: &[Value]) -> Value {
    let mut acc = vs[0];
    for v in &vs[1..] {
        let x = f.new_value(Type::I32);
        f.blocks[r].insts.push(Inst {
            result: Some(x),
            ty: Some(Type::I32),
            op: Opcode::Or,
            flags: Flags::default(),
            imm: Imm::None,
            args: vec![acc, *v],
        });
        acc = x;
    }
    acc
}

// TRLC-LINKS: REQ-TC-730
/// Appends `arg` to every edge from `r` to `to`.
fn set_new_arg(f: &mut Function, (r, to): (usize, usize), arg: Value) {
    for t in f.blocks[r].term.targets_mut() {
        if t.block.0 as usize == to {
            t.args.push(arg);
        }
    }
}

// TRLC-LINKS: REQ-TC-730
/// Whether every edge from a block to `to` passes the same arguments on all its edges to
/// `to` (one `or` per block serves them all).
pub(crate) fn edges_agree(f: &Function, to: usize) -> bool {
    f.blocks.iter().all(|bd| {
        let ts: Vec<&Target> = bd
            .term
            .targets()
            .into_iter()
            .filter(|t| t.block.0 as usize == to)
            .collect();
        ts.windows(2).all(|w| w[0].args == w[1].args)
    })
}
