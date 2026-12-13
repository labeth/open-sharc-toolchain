// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! What the optimiser may conclude from `noalias N` on a pointer parameter ([`crate::facts`]).
//!
//! The promise: during a call, the N words from the argument are accessed only through
//! pointers based on that parameter, where "based on" is the interpreter's provenance
//! ([`crate::facts::Checker`]): derived by pointer arithmetic, selects and block arguments,
//! or loaded from memory where such a pointer was stored during the call.
//!
//! So an access at a constant offset of parameter `k` inside its N words and an access
//! through a pointer that cannot be based on `k` touch different words: either the second
//! one misses the object, or it breaks the promise. A pointer can be based on `k` only if it
//! is derived from `k` ([`NoAlias::of`] over-approximates that set: every result computed
//! from a value of the set, except loaded values) or loaded from memory where a pointer
//! derived from `k` was stored. A parameter whose derived values are stored to memory or
//! passed to calls or intrinsics (an escape) is therefore not used at all: a loaded pointer
//! could then be based on it.
//!
//! Users: promotion, load CSE and loop versioning ([`crate::opt`]), demotion
//! ([`crate::demote`]). The facts stay assumptions: the interpreter checks them
//! (`--check-facts`), sir-tv reports a counterexample that breaks one as unknown.
//!
//! Sources: "based on" is the LLVM Language Reference's definition for `noalias` arguments
//! (§ Pointer Aliasing Rules), as in [`crate::facts`]; the facts are those of the Faust backend
//! design (research note compiler-ideas/faust-backend/DESIGN.md §2).

use crate::ir::*;
use crate::opt::Root;

/// A `noalias` parameter that does not escape: its value, its extent in words, and the set
/// of values that may be derived from it.
#[derive(Clone, Debug)]
struct Param {
    value: Value,
    words: i64,
    may: Vec<bool>,
}

/// The usable `noalias` facts of a function.
#[derive(Clone, Debug, Default)]
pub(crate) struct NoAlias {
    params: Vec<Param>,
}

impl NoAlias {
    // TRLC-LINKS: REQ-TC-154
    /// The non-escaping `noalias` parameters of `f` (none when the facts are switched off
    /// with `SIR_NO_FACTS` containing `noalias`).
    pub(crate) fn of(f: &Function) -> NoAlias {
        if crate::facts::fact_off("noalias") {
            return NoAlias::default();
        }
        let params = f
            .attrs
            .noalias
            .iter()
            .filter_map(|&(k, n)| {
                let value = *f.blocks.first()?.params.get(k as usize)?;
                let may = derived(f, value)?;
                Some(Param {
                    value,
                    words: i64::from(n),
                    may,
                })
            })
            .collect();
        NoAlias { params }
    }

    // TRLC-LINKS: REQ-TC-154
    /// Whether the `wa` words at key `ka` lie inside a non-escaping `noalias` object that a
    /// pointer with root `rb` cannot be based on: then no access through `rb` touches them.
    pub(crate) fn separates(&self, ka: &(Root, i64), wa: i64, rb: &Root) -> bool {
        let Root::Val(pa) = &ka.0 else {
            return false;
        };
        self.params
            .iter()
            .any(|p| p.value == *pa && p.inside(ka.1, wa) && !p.may_base(rb))
    }

    // TRLC-LINKS: REQ-TC-154
    /// [`NoAlias::separates`] in either direction: the access of `wa` words at `ka` and the
    /// one of `wb` words at `kb`.
    pub(crate) fn apart(
        &self,
        (ka, wa): (&(Root, i64), i64),
        (kb, wb): (&(Root, i64), i64),
    ) -> bool {
        self.separates(ka, wa, &kb.0) || self.separates(kb, wb, &ka.0)
    }
}

impl Param {
    // TRLC-LINKS: REQ-TC-154
    /// Whether words `off..off + words` lie inside the object.
    fn inside(&self, off: i64, words: i64) -> bool {
        (0..=self.words - words).contains(&off)
    }

    // TRLC-LINKS: REQ-TC-154
    /// Whether a pointer with root `r` may be based on this parameter.
    fn may_base(&self, r: &Root) -> bool {
        match r {
            Root::Sym(_) => false,
            Root::Val(v) => self.may.get(v.0 as usize).copied().unwrap_or(true),
        }
    }
}

// TRLC-LINKS: REQ-TC-154
/// The values of `f` that may be derived from `p` (every result of an instruction with such
/// an argument, except a loaded value, and the block parameters they reach); `None` when one
/// escapes (stored as data, passed to a call or intrinsic).
fn derived(f: &Function, p: Value) -> Option<Vec<bool>> {
    let mut may = vec![false; f.values.len()];
    may[p.0 as usize] = true;
    while sweep(f, &mut may)? {}
    Some(may)
}

// TRLC-LINKS: REQ-TC-154
/// One pass of [`derived`] over the blocks: whether it marked a new value (`None`: escape).
fn sweep(f: &Function, may: &mut [bool]) -> Option<bool> {
    let mut changed = false;
    for b in &f.blocks {
        for i in &b.insts {
            changed |= step(i, may)?.is_some_and(|r| mark(may, r));
        }
        changed |= pass_args(f, b, may);
    }
    Some(changed)
}

// TRLC-LINKS: REQ-TC-154
/// Marks `v` as derived; true when it was not yet.
fn mark(may: &mut [bool], v: Value) -> bool {
    !std::mem::replace(&mut may[v.0 as usize], true)
}

// TRLC-LINKS: REQ-TC-154
/// What instruction `i` does with derived values: `None` if it lets one escape, else the
/// result it derives (if any).
fn step(i: &Inst, may: &[bool]) -> Option<Option<Value>> {
    let is = |v: &Value| may[v.0 as usize];
    match i.op {
        // The address of an access: the loaded value is not derived.
        Opcode::Load => Some(None),
        Opcode::Store if is(&i.args[1]) => None,
        Opcode::Store => Some(None),
        Opcode::Call | Opcode::CallInd | Opcode::Intrin if i.args.iter().any(is) => None,
        _ if i.args.iter().any(is) => Some(i.result),
        _ => Some(None),
    }
}

// TRLC-LINKS: REQ-TC-154
/// Marks the block parameters that block `b`'s jumps pass derived values to; true when one
/// was new.
fn pass_args(f: &Function, b: &BlockData, may: &mut [bool]) -> bool {
    let reached: Vec<Value> = b
        .term
        .targets()
        .iter()
        .flat_map(|t| t.args.iter().zip(&f.blocks[t.block.0 as usize].params))
        .filter(|(a, _)| may[a.0 as usize])
        .map(|(_, q)| *q)
        .collect();
    reached.into_iter().fold(false, |c, q| mark(may, q) || c)
}
