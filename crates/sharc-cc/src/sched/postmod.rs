// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! Post-modify chains in a loop body. A body that reads two neighbouring words through one
//! pointer and then steps it (`x = DM(0, p); y = DM(1, p); MODIFY(p, 2)`, a deinterleave)
//! keeps the step as an operation of its own: one more use of the data address generator
//! per pass and a recurrence through the step. When every use of the pointer between the
//! first access and the step is an access at a constant offset, each access can step the
//! pointer to the next one instead (`x = DM(p, 1); y = DM(p, 1)`, PGR 9-17: the 6-bit
//! post-modify immediate of type 4): every access then reads the same word as before and the
//! pointer ends where the step left it.

use crate::mir::{Addr, Class, MFunc, Reg, MI};

/// A chain: the positions of its accesses in program order, their offsets, the position of
/// the step and its amount.
struct Chain {
    at: Vec<usize>,
    offs: Vec<i32>,
    step_at: usize,
    step: i32,
}

// TRLC-LINKS: REQ-TC-428
/// The pointer and offset of `mi` when it is a data-register access `DM(o, p)` (type 4, so
/// the data operand must be a data register, PGR 9-17) that does not move `p` itself.
fn access(mf: &MFunc, mi: &MI) -> Option<(Reg, i32)> {
    match mi {
        MI::Ld(r, _, Addr::Off(p @ Reg::V(_), o)) | MI::St(r, _, Addr::Off(p @ Reg::V(_), o))
            if r != p && mf.class_of(*r) == Some(Class::R) =>
        {
            Some((*p, *o))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-428
/// Whether `mi` names `p` at all.
fn names(mi: &MI, p: Reg) -> bool {
    let (d, u) = mi.defs_uses();
    d.contains(&p) || u.contains(&p)
}

// TRLC-LINKS: REQ-TC-428
/// The chain of pointer `p` that starts with the access at `i` (offset 0): the next uses
/// of `p` are accesses at constant offsets, then `MODIFY(p, c)`. At least two accesses.
fn chain_at(mf: &MFunc, ops: &[MI], (i, p): (usize, Reg)) -> Option<Chain> {
    let mut c = Chain {
        at: vec![i],
        offs: vec![0],
        step_at: 0,
        step: 0,
    };
    for (k, mi) in ops.iter().enumerate().skip(i + 1) {
        if !names(mi, p) {
            continue;
        }
        if let MI::Modify(a, b, s) = mi {
            (c.step_at, c.step) = (k, *s);
            return (*a == p && *b == p && c.at.len() > 1).then_some(c);
        }
        let (_, o) = access(mf, mi).filter(|(q, _)| *q == p)?;
        c.at.push(k);
        c.offs.push(o);
    }
    None
}

// TRLC-LINKS: REQ-TC-428
/// The post-modify amounts of chain `c`: each access steps to the next one's word, the last
/// to where the step left the pointer; `None` unless each fits the 6-bit immediate.
fn deltas(c: &Chain) -> Option<Vec<i32>> {
    let next = c
        .offs
        .iter()
        .skip(1)
        .copied()
        .chain(std::iter::once(c.step));
    let d: Vec<i32> = c.offs.iter().zip(next).map(|(o, n)| n - o).collect();
    d.iter().all(|x| (-32..=31).contains(x)).then_some(d)
}

// TRLC-LINKS: REQ-TC-428
/// The chain of the access at `i` when it reads or writes at offset 0, with its pointer.
fn chain_from(mf: &MFunc, ops: &[MI], i: usize) -> Option<(Reg, Chain)> {
    let (p, o) = access(mf, &ops[i])?;
    if o != 0 {
        return None;
    }
    Some((p, chain_at(mf, ops, (i, p))?))
}

// TRLC-LINKS: REQ-TC-428
/// Rewrites chain `c` of pointer `p` in `ops` to post-modify accesses (removing its step);
/// false if an amount does not fit.
fn apply(ops: &mut Vec<MI>, (p, c): (Reg, Chain)) -> bool {
    let Some(d) = deltas(&c) else {
        return false;
    };
    for (k, dk) in c.at.iter().zip(d) {
        if let MI::Ld(_, _, a) | MI::St(_, _, a) = &mut ops[*k] {
            *a = Addr::PostImm(p, dk);
        }
    }
    ops.remove(c.step_at);
    true
}

// TRLC-LINKS: REQ-TC-428
/// Rewrites the post-modify chains of `ops` (module doc); the steps they absorb are removed.
pub(super) fn fold_chains(mf: &MFunc, ops: &mut Vec<MI>) {
    let mut i = 0;
    while i < ops.len() {
        if let Some(pc) = chain_from(mf, ops, i) {
            apply(ops, pc);
        }
        i += 1;
    }
}

// TRLC-LINKS: REQ-TC-428
/// Folds the post-modify chains (and single post-modifies) of every innermost straight-line
/// hardware loop body of `mf` in place, whether or not the loop is pipelined afterwards: an
/// unpipelined body keeps the shorter form too.
pub(super) fn fold_loops(mf: &mut MFunc) {
    let mut done = std::collections::BTreeSet::new();
    while let Some((d, e, _, end)) = super::next_loop(mf, &done) {
        done.insert(end);
        if super::body_ops(mf, d, e).is_none() {
            continue;
        }
        let mut body = mf.insts[d + 1..e].to_vec();
        super::fold_post_modify(mf, &mut body);
        fold_chains(mf, &mut body);
        mf.insts.splice(d + 1..e, body);
    }
}
