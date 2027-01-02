// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! One pointer for one integer. Code whose addresses are integers (what sharc-cxx writes for
//! C++ references) casts an address anew at every access. Each cast is a value of its own, and
//! everything that compares addresses by their root (redundant loads, promotion, versioning)
//! would take two fields of one object for strangers. Equal integers give equal pointers: here a
//! pointer is its word address (C11 §6.3.2.3p5 leaves the mapping to us).

use super::util::apply_subst;
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// The casts of a function by the integer and the type of the pointer.
type Casts = BTreeMap<(Value, Type), Vec<Value>>;

// TRLC-LINKS: REQ-TC-053
/// The integer and the type of pointer of a cast between them.
fn cast(f: &Function, i: &Inst) -> Option<(Value, Type)> {
    let to = i.ty.filter(|t| matches!(t, Type::Ptr(_)))?;
    let word = matches!(f.ty(*i.args.first()?), Type::I32 | Type::U32);
    (i.op == Opcode::Bitcast && word).then_some((i.args[0], to))
}

// TRLC-LINKS: REQ-TC-053
/// The integers that `f` casts to one type of pointer more than once.
fn repeated(f: &Function) -> Casts {
    let mut casts = Casts::new();
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Some(key) = cast(f, i) {
            casts.entry(key).or_default().extend(i.result);
        }
    }
    casts.retain(|_, all| all.len() > 1);
    casts
}

// TRLC-LINKS: REQ-TC-053
/// Takes the `casts` out of `f`: for each integer the first cast of it to each type.
fn take(f: &mut Function, casts: &Casts) -> BTreeMap<Value, Vec<Inst>> {
    let firsts: BTreeSet<Value> = casts.values().map(|all| all[0]).collect();
    let all: BTreeSet<Value> = casts.values().flatten().copied().collect();
    let mut kept: BTreeMap<Value, Vec<Inst>> = BTreeMap::new();
    for b in &mut f.blocks {
        b.insts.retain(|i| {
            if i.result.is_some_and(|r| firsts.contains(&r)) {
                kept.entry(i.args[0]).or_default().push(i.clone());
            }
            !i.result.is_some_and(|r| all.contains(&r))
        });
    }
    kept
}

// TRLC-LINKS: REQ-TC-053
/// Casts each integer to a pointer once, where it is defined.
pub(super) fn one_pointer(f: &mut Function) -> bool {
    let casts = repeated(f);
    if casts.is_empty() {
        return false;
    }
    let mut kept = take(f, &casts);
    for b in &mut f.blocks {
        let old = std::mem::take(&mut b.insts);
        for p in &b.params {
            b.insts.extend(kept.remove(p).into_iter().flatten());
        }
        for i in old {
            let own = i.result.and_then(|r| kept.remove(&r));
            b.insts.push(i);
            b.insts.extend(own.into_iter().flatten());
        }
    }
    let same = casts.values().flat_map(|all| {
        let (first, others) = (all[0], &all[1..]);
        others.iter().map(move |v| (*v, first))
    });
    apply_subst(f, &same.collect());
    true
}
