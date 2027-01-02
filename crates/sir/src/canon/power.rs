// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-LOOPOPT
//! Loops that step by a power of two known only at run time, as those of a fast Fourier
//! transform do: `for (i = j; i < n; i += m)` with `m = 1 << stage`, or with the `m` of an outer
//! `for (m = 2; m <= n; m <<= 1)`. Their trip count is a shift, so it is worth computing for the
//! loop hardware; with any other step it would be a division. Around another loop the test of a
//! round hardly counts, and the trip count would take more words than it saves.
//!
//! The step is taken as positive. A bit shifted out of an `int` is undefined (C11 §6.5.7p4), and
//! with a step of 0 a loop that is entered never ends, which C lets us exclude when it accesses
//! no volatile object (§6.8.5p6).

use super::*;

// TRLC-LINKS: REQ-TC-208
/// The step `m` of `next = iv + m` if it is a power of two from outside the loop.
pub(super) fn step(f: &Function, body: &[bool], (iv, next): (Value, Value)) -> Option<Value> {
    let (b, k) = def_of(f, next)?;
    let add = &f.blocks[b].insts[k];
    let m = match add.args[..] {
        [a, m] | [m, a] if a == iv => word(f, m),
        _ => return None,
    };
    let plain = body[b] && add.op == Opcode::Add && !add.flags.sat;
    (plain && !defined_in(f, body, m) && is_power(f, m, &mut Vec::new())).then_some(m)
}

// TRLC-LINKS: REQ-TC-208
/// The value that `v` is the same word as, without changes of its type.
fn word(f: &Function, v: Value) -> Value {
    let whole = |v| matches!(f.ty(v), Type::I32 | Type::U32);
    match def_of(f, v).map(|(b, k)| &f.blocks[b].insts[k]) {
        Some(i) if same_word(i.op) && whole(v) && whole(i.args[0]) => word(f, i.args[0]),
        _ => v,
    }
}

// TRLC-LINKS: REQ-TC-208
/// Whether `op` gives the word of its operand when both are 32-bit integers.
fn same_word(op: Opcode) -> bool {
    matches!(op, Opcode::Bitcast | Opcode::Conv)
}

// TRLC-LINKS: REQ-TC-208
/// Whether `v` is a power of two: a constant one, one shifted to the left, or a block parameter
/// that only gets such values. `seen`: the parameters under examination.
fn is_power(f: &Function, v: Value, seen: &mut Vec<Value>) -> bool {
    let v = word(f, v);
    if seen.contains(&v) {
        return true;
    }
    if let Some((b, k)) = def_of(f, v) {
        let i = &f.blocks[b].insts[k];
        return match (i.op, &i.imm) {
            (Opcode::Const, Imm::Int(n)) => (*n as u32).is_power_of_two(),
            (Opcode::Shl, _) => !i.flags.sat && is_power(f, i.args[0], seen),
            _ => false,
        };
    }
    seen.push(v);
    let given = incoming(f, v);
    !given.is_empty() && given.iter().all(|a| is_power(f, *a, seen))
}

// TRLC-LINKS: REQ-TC-208
/// What the branches to its block pass for the parameter `p` (nothing for the function's own).
fn incoming(f: &Function, p: Value) -> Vec<Value> {
    let place = |b: &BlockData| b.params.iter().position(|q| *q == p);
    let mut blocks = f.blocks.iter().enumerate();
    let Some((b, k)) = blocks.find_map(|(b, d)| Some((b, place(d)?))) else {
        return Vec::new();
    };
    let targets = f.blocks.iter().flat_map(|d| d.term.targets());
    let here = targets.filter(|t| t.block.0 as usize == b);
    here.map(|t| t.args[k]).collect()
}

// TRLC-LINKS: REQ-TC-208
/// Whether there is no loop in `l`.
fn innermost(f: &Function, l: &Counted) -> bool {
    loop_edges(f, l.h).is_some_and(|(_, _, body)| !has_inner_loop(f, l.h, &body))
}

// TRLC-LINKS: REQ-TC-208
/// Gives `l`, which steps up by the power of two `m`, a new counter from 0 by 1. An `int`
/// counter passes its bound without an overflow because the program has none; a `u32` one does
/// for every `m` if the bound is at most 2^31.
pub(super) fn canon(f: &mut Function, l: &Counted, m: Value) -> bool {
    let bound = const_of(f, l.bound);
    let passes = f.ty(l.iv) == Type::I32 || bound.is_some_and(|n| n as u32 <= 1 << 31);
    let ends = l.ends_at_test && !l.volatile;
    let pays = l.cond == Cond::Lt && innermost(f, l);
    if !ends || !passes || !pays {
        return false;
    }
    let (top, topi) = mk(f, (Type::I32, Opcode::Const, Imm::Int(31)), vec![]);
    let (zeros, zi) = mk(f, (Type::I32, Opcode::Clz, Imm::None), vec![m]);
    let (exp, ei) = mk(f, (Type::I32, Opcode::Sub, Imm::None), vec![top, zeros]);
    let mut pre = vec![topi, zi, ei];
    let ends = ((l.i0, const_of(f, l.i0)), (l.bound, bound));
    let trips = trip_count(f, &mut pre, (ends.0, ends.1, Divisor::Power(exp)));
    add_counter(f, l, (pre, trips));
    true
}
