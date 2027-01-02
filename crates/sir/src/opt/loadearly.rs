// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! A load before the store it follows, where the two never reach the same word: in
//! `y[k] = x[k] * g[n * i + k]` for some `k` in a row, each product can then be stored while
//! the next is computed. Only for an index that a loop counter in a known range gives
//! (crate::span): strength reduction makes a pointer of such an address, and nobody can tell it
//! from the store's afterwards. Constant offsets and masked indices stay comparable, and such
//! accesses stay where they are. No program can tell the order of two accesses that share no word,
//! unless they are volatile (C11 §5.1.2.3p4, p6), and those stay too.

use super::mem::{address_keys, masked_spans, span_misses, Root};
use super::util::{def_of, int_consts};
use crate::ir::*;
use std::collections::BTreeMap;

/// How many instructions after the store the load may stand: the store of one product and the
/// address and the load of the next factor. From further away the two values would only need
/// their registers for longer.
const NEAR: usize = 4;

/// How many operations deep an address is looked at.
const DEPTH: usize = 8;

/// The addresses of a function: a root and an offset, or a root and a range.
struct Words {
    keys: BTreeMap<Value, (Root, i64)>,
    spans: BTreeMap<Value, (Root, i64, i64)>,
}

impl Words {
    // TRLC-LINKS: REQ-TC-144
    fn of(f: &Function) -> Words {
        let consts = int_consts(f);
        let keys = address_keys(f, &consts);
        let key = |v: Value| keys.get(&v).cloned().unwrap_or((Root::Val(v), 0));
        let spans = masked_spans(f, &consts, &key);
        Words { keys, spans }
    }

    // TRLC-LINKS: REQ-TC-144
    /// The range of one of the two addresses misses the other one.
    fn apart(&self, (a, wa): (Value, i64), (b, wb): (Value, i64)) -> bool {
        let misses = |(a, wa): (Value, i64), (b, wb): (Value, i64)| {
            let root = (Root::Val(a), 0);
            let key = self.keys.get(&a).unwrap_or(&root);
            !self.spans.contains_key(&a)
                && span_misses(&self.spans, (key, wa), (b, wb)) == Some(true)
        };
        misses((a, wa), (b, wb)) || misses((b, wb), (a, wa))
    }
}

// TRLC-LINKS: REQ-TC-144
/// Whether `v` is a sum or a multiple of block parameters, at most `depth` operations deep: in an
/// address an index that strength reduction takes.
fn counts(f: &Function, v: Value, depth: usize) -> bool {
    use Opcode::{Add, Addr, Bitcast, Const, Conv, Mul, PtrAdd, Shl, Sub};
    let Some((b, k)) = def_of(f, v) else {
        return true;
    };
    let i = &f.blocks[b].insts[k];
    let linear = matches!(
        i.op,
        Add | Sub | Mul | Shl | Conv | Bitcast | PtrAdd | Addr | Const
    );
    linear && depth > 0 && i.args.iter().all(|a| counts(f, *a, depth - 1))
}

// TRLC-LINKS: REQ-TC-144
/// Whether `i` may access memory.
fn in_memory(i: &Inst) -> bool {
    i.op == Opcode::Load || i.op.has_side_effects()
}

// TRLC-LINKS: REQ-TC-144
/// Where in block `b` the load stands that may come before the store `s`.
fn passes(f: &Function, words: &Words, (b, s): (usize, usize)) -> Option<usize> {
    let insts = &f.blocks[b].insts;
    let near = insts[s + 1..].iter().take(NEAR);
    let l = s + 1 + near.into_iter().position(in_memory)?;
    let (store, load) = (&insts[s], &insts[l]);
    let plain = store.op == Opcode::Store && load.op == Opcode::Load;
    if !plain || store.flags.vol || load.flags.vol {
        return None;
    }
    let stored = (store.args[0], f.ty(store.args[1]).words() as i64);
    let loaded = (load.args[0], load.ty?.words() as i64);
    let walk = [stored.0, loaded.0].iter().all(|a| counts(f, *a, DEPTH));
    (walk && words.apart(stored, loaded)).then_some(l)
}

// TRLC-LINKS: REQ-TC-144
/// [`load_early`] in block `b`.
fn reorder(f: &mut Function, words: &Words, b: usize) -> bool {
    let mut changed = false;
    for s in (0..f.blocks[b].insts.len()).rev() {
        if let Some(l) = passes(f, words, (b, s)) {
            f.blocks[b].insts[s..=l].rotate_left(1);
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-144
/// Moves every store behind the load that follows it closely, if they are apart.
pub(super) fn load_early(f: &mut Function) -> bool {
    let words = Words::of(f);
    (0..f.blocks.len()).fold(false, |any, b| any | reorder(f, &words, b))
}
