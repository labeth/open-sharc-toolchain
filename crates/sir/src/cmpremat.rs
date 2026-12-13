// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Compares recomputed in the blocks that use them (docs/faust.md, event regions). An `i1` that
//! lives from one block into
//! another is a 0/1 word in a register (`d = 0; COMP; IF cc d = d + 1`, three instructions)
//! that each use tests again (`PASS d`). Faust's crossing flags are like that: `iTemp15 =
//! iTemp13 != 0` guards the block's event region and, further down, the pest selects.
//! A compare whose every use is the condition of a select or a branch is instead copied to the
//! start of every other block that uses it, so sharc-cc defers each copy to its uses (a compare
//! beside the select or branch that reads the flags, `isel::defer_compares`) and nothing is
//! materialised. The copy computes the same function of the same operands, which dominate the
//! use block because the original compare does, so every use sees the same bit.
//! The operands' registers live longer instead of the flag's. With one non-constant operand
//! that is one value either way; with two (Faust's `env > thr` activity tests, which the event
//! guard and its event path both read: trk's per-band flags) the second operand is usually
//! live into the use block already. `SIR_CMP_REMAT2=0` keeps the one-operand rule.
//! Design: research asm-ref/trk/GAP2.md row E (E2, `x != 0` to flags); decision
//! ADR-TC-BOOKKEEP-VALUES.

mod pressure;

use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Where a value is used: blocks with an instruction or `cbr` use, and whether a use is
/// anything but the condition of a select or a `cbr` (a block argument, an operand), which
/// would need the flag as a 0/1 word anyway.
#[derive(Default)]
struct Uses {
    blocks: BTreeSet<usize>,
    word: bool,
}

// TRLC-LINKS: REQ-TC-313, REQ-TC-582
/// Copies single-operand compares into their other use blocks and runs intra-block
/// register-pressure reduction; returns whether anything changed.
pub fn remat_compares(f: &mut Function) -> bool {
    let mut changed = remat_only(f);
    changed |= pressure::reduce_pressure(f);
    changed
}

// TRLC-LINKS: REQ-TC-313
fn remat_only(f: &mut Function) -> bool {
    if std::env::var("SIR_CMP_REMAT").is_ok_and(|v| v == "0") {
        return false;
    }
    let todo = candidates(f);
    for (cmp, others) in &todo {
        for u in others {
            copy_into(f, cmp, *u);
        }
    }
    if !todo.is_empty() {
        // Originals whose own block does not use them.
        crate::opt::dce(f);
    }
    !todo.is_empty()
}

// TRLC-LINKS: REQ-TC-313
/// The compares to copy, each with the blocks other than its own that use it.
fn candidates(f: &Function) -> Vec<(Inst, Vec<usize>)> {
    let konst: BTreeSet<Value> = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter(|i| i.op == Opcode::Const)
        .filter_map(|i| i.result)
        .collect();
    let uses = uses_of(f);
    let cmps = f.blocks.iter().enumerate().flat_map(|(b, bd)| {
        bd.insts
            .iter()
            .filter(|i| i.op == Opcode::Cmp && few_operands(i, &konst))
            .map(move |i| (b, i))
    });
    cmps.map(|(b, i)| (i.clone(), other_blocks(f, (i, b), &uses)))
        .filter(|(_, others)| !others.is_empty())
        .collect()
}

// TRLC-LINKS: REQ-TC-313
/// The blocks other than `b` that use the result of `i`; none if a use needs it as a word,
/// or if one of them lies in a loop that `b` is not in (the copy would run, and fetch its
/// constant, on every iteration of a loop the compare stays outside of).
fn other_blocks(f: &Function, (i, b): (&Inst, usize), uses: &BTreeMap<Value, Uses>) -> Vec<usize> {
    let Some(u) = i.result.and_then(|r| uses.get(&r)).filter(|u| !u.word) else {
        return Vec::new();
    };
    let others: Vec<usize> = u.blocks.iter().copied().filter(|x| *x != b).collect();
    if others.iter().any(|x| cycles_without(f, *x, b)) {
        return Vec::new();
    }
    others
}

// TRLC-LINKS: REQ-TC-313
/// Block `u` lies on a cycle that does not pass through block `b`.
fn cycles_without(f: &Function, u: usize, b: usize) -> bool {
    let succ = |x: usize| {
        f.blocks[x]
            .term
            .targets()
            .into_iter()
            .map(|t| t.block.0 as usize)
    };
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    let mut stack: Vec<usize> = succ(u).collect();
    while let Some(x) = stack.pop() {
        if x == u {
            return true;
        }
        if x != b && seen.insert(x) {
            stack.extend(succ(x));
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-313
/// At most two operands of compare `i` are not constants (one with `SIR_CMP_REMAT2=0`).
fn few_operands(i: &Inst, konst: &BTreeSet<Value>) -> bool {
    let two = !std::env::var("SIR_CMP_REMAT2").is_ok_and(|v| v == "0");
    let max = if two { 2 } else { 1 };
    i.args.iter().filter(|a| !konst.contains(a)).count() <= max
}

// TRLC-LINKS: REQ-TC-313
/// The condition (or returned value) a terminator reads, if any.
fn term_value(t: &mut Term) -> Option<&mut Value> {
    match t {
        Term::CondBr(c, ..) | Term::Switch(c, ..) | Term::Ret(Some(c)) => Some(c),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-313
/// The uses of every value: their blocks, and whether one needs the value as a word.
fn uses_of(f: &Function) -> BTreeMap<Value, Uses> {
    let mut out: BTreeMap<Value, Uses> = BTreeMap::new();
    for (b, bd) in f.blocks.iter().enumerate() {
        for i in &bd.insts {
            note_inst(&mut out, b, i);
        }
        note_term(&mut out, b, &bd.term);
    }
    out
}

// TRLC-LINKS: REQ-TC-313
/// The uses instruction `i` of block `b` makes: only a select's condition (not also one of
/// its operands) needs no word.
fn note_inst(out: &mut BTreeMap<Value, Uses>, b: usize, i: &Inst) {
    for (k, a) in i.args.iter().enumerate() {
        let cond = i.op == Opcode::Select && k == 0 && !i.args[1..].contains(a);
        let u = out.entry(*a).or_default();
        u.blocks.insert(b);
        u.word |= !cond;
    }
}

// TRLC-LINKS: REQ-TC-313
/// The uses terminator `t` of block `b` makes: a `cbr` condition needs no word; switch and
/// return values and block arguments do.
fn note_term(out: &mut BTreeMap<Value, Uses>, b: usize, t: &Term) {
    let mut term = t.clone();
    if let Some(c) = term_value(&mut term) {
        let u = out.entry(*c).or_default();
        u.blocks.insert(b);
        u.word |= !matches!(t, Term::CondBr(..));
    }
    for a in t.targets().into_iter().flat_map(|x| x.args.iter()) {
        out.entry(*a).or_default().word = true;
    }
}

// TRLC-LINKS: REQ-TC-313
/// Puts a copy of `cmp` at the start of block `u` and renames the block's uses to it.
fn copy_into(f: &mut Function, cmp: &Inst, u: usize) {
    let old = cmp.result.unwrap();
    let new = f.new_value(Type::I1);
    let bd = &mut f.blocks[u];
    let args = bd.insts.iter_mut().flat_map(|i| i.args.iter_mut());
    for a in args.chain(term_value(&mut bd.term)).filter(|a| **a == old) {
        *a = new;
    }
    let copy = Inst {
        result: Some(new),
        ..cmp.clone()
    };
    bd.insts.insert(0, copy);
}
