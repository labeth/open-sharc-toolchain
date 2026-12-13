// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-LOOPOPT
//! Constant offsets of integer additions combined: `(x + c1) - c2` becomes `x + (c1 - c2)`
//! (and every other mix of `+` and `-` of two constants around one value, either operand
//! order of the inner `+`). C index expressions such as `e[AMP_OS_T + i - AMP_OS_K]` lower to
//! such chains; combined, the index is `i + c`, which strength reduction turns into a pointer
//! stepped by post-modify instead of an index register loaded every iteration. Only a chain
//! whose inner step has no other use: otherwise both values stay live and the combined
//! constant costs a register (`e` beside `e + 1`, which needs none).
//!
//! Exact: `i32` and `u32` arithmetic in `sir` wraps modulo 2^32 (interp; for C's unsigned
//! types C11 §6.2.5p9, and C's signed overflow is undefined, §6.5p5), so the sum of the two
//! constants taken modulo 2^32 gives the same result for every `x`. Saturating operations are left
//! alone. The combined constant goes into the entry block, where it dominates every use and
//! stays loop-invariant. A chain whose constants cancel forwards `x`.

use crate::ir::*;
use crate::opt::{const_of, def_of};
use std::collections::BTreeMap;

/// One side of a chain: `x + c` with the signed constant `c` (a `sub` negates it).
struct Lin {
    x: Value,
    c: i64,
}

// TRLC-LINKS: REQ-TC-235
/// Whether `i` is a wrapping 32-bit integer `add` or `sub`.
fn wrapping(i: &Inst) -> bool {
    let shape = (i.ty, i.op, i.flags.sat, i.args.len());
    matches!(
        shape,
        (
            Some(Type::I32 | Type::U32),
            Opcode::Add | Opcode::Sub,
            false,
            2
        )
    )
}

// TRLC-LINKS: REQ-TC-235
/// `i` as `x + c`: `add x, c`, `add c, x` or `sub x, c` with a constant `c` and a
/// non-constant `x`.
fn lin(f: &Function, i: &Inst) -> Option<Lin> {
    if !wrapping(i) {
        return None;
    }
    let (a, b) = (i.args[0], i.args[1]);
    match (i.op, const_of(f, a), const_of(f, b)) {
        (Opcode::Add, None, Some(c)) => Some(Lin { x: a, c }),
        (Opcode::Add, Some(c), None) => Some(Lin { x: b, c }),
        (Opcode::Sub, None, Some(c)) => Some(Lin {
            x: a,
            c: c.wrapping_neg(),
        }),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-235
/// The chain `(x + c1) + c2` that instruction `i` ends, as `x + (c1 + c2)`; `None` unless
/// its non-constant operand is itself an `x + c1` of the same type.
fn chain(f: &Function, i: &Inst, uses: &BTreeMap<Value, usize>) -> Option<Lin> {
    let outer = lin(f, i)?;
    // The inner step must die: a value used twice (`e` and `e + 1`) keeps it, and the sum
    // would need a constant register where `x + 1` needs none.
    if uses.get(&outer.x) != Some(&1) {
        return None;
    }
    let (b, k) = def_of(f, outer.x)?;
    let inner = &f.blocks[b].insts[k];
    let inner_lin = lin(f, inner).filter(|_| inner.ty == i.ty)?;
    Some(Lin {
        x: inner_lin.x,
        c: inner_lin.c.wrapping_add(outer.c),
    })
}

// TRLC-LINKS: REQ-TC-235
/// How often each value is an operand (instructions and terminators).
fn use_counts(f: &Function) -> BTreeMap<Value, usize> {
    let mut n: BTreeMap<Value, usize> = BTreeMap::new();
    for b in &f.blocks {
        let args = b.insts.iter().flat_map(|i| i.args.iter().copied());
        for v in args.chain(b.term.uses()) {
            *n.entry(v).or_default() += 1;
        }
    }
    n
}

// TRLC-LINKS: REQ-TC-235
/// The constant `c` of type `t` reduced to 32 bits as the interpreter keeps it.
fn wrap32(t: Type, c: i64) -> i64 {
    match t {
        Type::U32 => c as u32 as i64,
        _ => c as i32 as i64,
    }
}

// TRLC-LINKS: REQ-TC-235
/// A constant `c` of type `t` (placed by the caller).
fn konst(f: &mut Function, t: Type, c: i64) -> (Value, Inst) {
    let r = f.new_value(t);
    let k = Inst {
        result: Some(r),
        ty: Some(t),
        op: Opcode::Const,
        flags: Flags::default(),
        imm: Imm::Int(wrap32(t, c)),
        args: vec![],
    };
    (r, k)
}

// TRLC-LINKS: REQ-TC-235
/// Combines the constants of every two-step chain (module doc); true if any changed. Each
/// chain is read before any is rewritten, so every rewrite holds on its own; longer chains
/// fold a step per call.
pub fn combine_offsets(f: &mut Function) -> bool {
    let uses = use_counts(f);
    let found: Vec<(usize, usize, Lin)> = f
        .blocks
        .iter()
        .enumerate()
        .flat_map(|(b, blk)| {
            let hits: Vec<_> = blk
                .insts
                .iter()
                .enumerate()
                .filter_map(|(k, i)| chain(f, i, &uses).map(|l| (b, k, l)))
                .collect();
            hits
        })
        .collect();
    let mut fwd: BTreeMap<Value, Value> = BTreeMap::new();
    let mut consts = Vec::new();
    let any = !found.is_empty();
    for (b, k, l) in found {
        consts.extend(rewrite(f, ((b, k), l), &mut fwd));
    }
    f.blocks[0].insts.splice(0..0, consts);
    crate::opt::apply_subst(f, &fwd);
    any
}

// TRLC-LINKS: REQ-TC-235
/// Instruction `at = (block, index)` becomes `add x, c` with the new constant returned for
/// the entry block, or forwards `x` through `fwd` when `c` is zero modulo 2^32 (then dead).
fn rewrite(
    f: &mut Function,
    (at, l): ((usize, usize), Lin),
    fwd: &mut BTreeMap<Value, Value>,
) -> Option<Inst> {
    let (b, k) = at;
    let t = f.blocks[b].insts[k].ty.unwrap_or(Type::I32);
    if wrap32(t, l.c) == 0 {
        let r = f.blocks[b].insts[k].result?;
        fwd.insert(r, l.x);
        return None;
    }
    let (c, ci) = konst(f, t, l.c);
    let i = &mut f.blocks[b].insts[k];
    i.op = Opcode::Add;
    i.args = vec![l.x, c];
    Some(ci)
}
