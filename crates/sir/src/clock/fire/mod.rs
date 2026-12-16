// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Fast-fire exact iteration and demand-driven table refill (`SIR_CLOCK_FAST_FIRE=1`,
//! REQ-TC-951..955; docs/design/clocking.md section 4.21).
//!
//! When enabled, replaces the default cloned-CFG exact iteration and [`super::bind::Cx::fill`]
//! with an equation-driven staged exact function (for exit guards, [`Form::Whole`]) or a
//! shadow-promoted cloned-CFG routine (for call guards, [`Form::Rest`], and integer-div
//! fallbacks), finishing with a demand-driven store-as-you-go table refill.

mod budget;
mod emit;
mod fill;
mod graph;
mod plan;
mod rest;
mod sched;
mod short;
mod slice;
mod whole;

pub(crate) use budget::{
    advance_epoch_on_commit, extra_words as budget_extra_words, init_horizons,
};
pub use slice::{
    assoc_or_obligation, comm_obligation, one_mul_obligation, select_nest_comm_obligation,
    zero_absorb_obligation, zero_id_obligation, COMM_OPS, SELECT_COMM_TYS, ZERO_ABSORB_OPS,
    ZERO_ID_OPS,
};

use super::bind::{push, Cx, Form, Head, Kernel, Routine, TableWord, R};
use super::expr::{Dag, Id, Key};
use super::plan::Plan;
use crate::ir::*;
use plan::GuardKey;
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-951, REQ-TC-1005
/// Builds the fast-fire routine function: equation-driven for [`Form::Whole`] (falling back
/// to the cloned-CFG path if an integer division or remainder is present), and for
/// [`Form::Rest`] shadow-promoted cloned-CFG with demand-driven refill or, with
/// `cx.fire.rest_eq` (clocking.md 4.28), the equation-driven rest when it has fewer
/// instructions.
pub(super) fn exact_fast(
    (f, cx): (&Function, &Cx),
    (name, env, form): (&str, bool, Form),
    tables: &[TableWord],
) -> R<Routine> {
    match form {
        Form::Whole => {
            if let Some(r) = whole::exact_whole_fast((f, cx), (name, env), tables)? {
                return Ok(r);
            }
        }
        Form::Rest(old) if cx.fire.rest_eq => {
            if let Some(r) = whole::exact_rest_eq((f, cx), (name, env, old), tables)? {
                return Ok(shorter_rest((f, cx), (name, env, form), (tables, r)));
            }
        }
        Form::Rest(_) => {}
    }
    rest::exact_rest_fast((f, cx), (name, env, form), tables)
}

// TRLC-LINKS: REQ-TC-1005
/// The rest from the equations `eq`, or the copy of the blocks when that is shorter: the
/// copy branches on what the hot iteration found, which can be less than the equations
/// recompute. `eq` alone for the probe ([`super::bind::rest_of`], `rest_only`).
fn shorter_rest(
    (f, cx): (&Function, &Cx),
    shape: (&str, bool, Form),
    (tables, eq): (&[TableWord], Routine),
) -> Routine {
    if cx.fire.rest_only {
        return eq;
    }
    let size = |r: &Routine| r.func.blocks.iter().map(|b| b.insts.len()).sum::<usize>();
    match rest::exact_rest_fast((f, cx), shape, tables) {
        Ok(copy) if size(&copy) < size(&eq) => copy,
        _ => eq,
    }
}

// TRLC-LINKS: REQ-TC-952
/// Appends an instruction with a result to block `b` of `c`.
fn bpush((c, b): (&mut Function, Block), head: Head, args: (Imm, Vec<Value>)) -> Value {
    push((c, b.0 as usize), head, args)
}

// TRLC-LINKS: REQ-TC-952
/// Appends a store instruction to block `b` of `c`.
fn bstore((c, b): (&mut Function, Block), (addr, val): (Value, Value)) {
    c.block_mut(b).insts.push(Inst {
        result: None,
        ty: None,
        op: Opcode::Store,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![addr, val],
    });
}

// TRLC-LINKS: REQ-TC-952
/// Appends the address `base + off` in DM to block `b` of `c`.
fn baddr((c, b): (&mut Function, Block), (base, off): (Value, i64)) -> Value {
    let k = bpush((c, b), (Opcode::Const, Type::I32), (Imm::Int(off), vec![]));
    let ty = c.ty(base);
    bpush((c, b), (Opcode::PtrAdd, ty), (Imm::None, vec![base, k]))
}

// TRLC-LINKS: REQ-TC-954
/// Appends the address of word `(w, pm)` of kernel instance `k` to block `b` of `c`.
fn bpart_word((c, b): (&mut Function, Block), k: Kernel, (w, pm): (u32, bool)) -> R<Value> {
    match (pm, k.1) {
        (false, _) => Ok(baddr((c, b), (k.0, i64::from(w)))),
        (true, Some((p, base))) => {
            let off = i64::from(base) + i64::from(w);
            let k = bpush((c, b), (Opcode::Const, Type::I32), (Imm::Int(off), vec![]));
            let ty = Type::Ptr(Space::Pm);
            Ok(bpush((c, b), (Opcode::PtrAdd, ty), (Imm::None, vec![p, k])))
        }
        (true, None) => Err("a word of a part in program memory the instance has not".into()),
    }
}

// TRLC-LINKS: REQ-TC-954
/// Builds the [`Kernel`] handle in block `b` of `c`, loading the PM part pointer once if
/// `cx.pm` is set.
fn bkernel((c, b): (&mut Function, Block), (cx, k): (&Cx, Value)) -> Kernel {
    let pm = cx.pm.map(|(at, base)| {
        let a = baddr((c, b), (cx.inst, i64::from(at)));
        let part = bpush(
            (c, b),
            (Opcode::Load, Type::Ptr(Space::Pm)),
            (Imm::None, vec![a]),
        );
        (part, base)
    });
    (k, pm)
}

// TRLC-LINKS: REQ-TC-952
/// Converts an integer or `i1` value `v` of type `ty` into an `i1` non-zero test.
fn to_nonzero((c, b): (&mut Function, Block), (v, ty): (Value, Type)) -> Value {
    if ty == Type::I1 {
        return v;
    }
    let zero = bpush((c, b), (Opcode::Const, ty), (Imm::Int(0), vec![]));
    bpush(
        (c, b),
        (Opcode::Cmp, Type::I1),
        (Imm::Cond(Cond::Ne), vec![v, zero]),
    )
}

// TRLC-LINKS: REQ-TC-952
/// Converts evaluated guard value `v` (of type `ty`) into the `i1` condition of `gk`.
fn guard_to_i1((c, b): (&mut Function, Block), (v, ty): (Value, Type), gk: GuardKey) -> Value {
    match (gk, ty) {
        (GuardKey::Nz(_), Type::I1) => v,
        (GuardKey::Zero(_), Type::I1) => {
            bpush((c, b), (Opcode::Not, Type::I1), (Imm::None, vec![v]))
        }
        (GuardKey::Nz(_), _) => {
            let z = bpush((c, b), (Opcode::Const, ty), (Imm::Int(0), vec![]));
            bpush(
                (c, b),
                (Opcode::Cmp, Type::I1),
                (Imm::Cond(Cond::Ne), vec![v, z]),
            )
        }
        (GuardKey::Zero(_), _) => {
            let z = bpush((c, b), (Opcode::Const, ty), (Imm::Int(0), vec![]));
            bpush(
                (c, b),
                (Opcode::Cmp, Type::I1),
                (Imm::Cond(Cond::Eq), vec![v, z]),
            )
        }
    }
}

// TRLC-LINKS: REQ-TC-952
/// Follows `map` from `start` until reaching a non-shadow home word or a cycle.
fn resolve_shadow(map: &BTreeMap<Key, Key>, start: &Key) -> Key {
    let mut cur = map[start].clone();
    while let Some(next) = map.get(&cur) {
        if *next == cur || *next == *start {
            break;
        }
        cur = next.clone();
    }
    cur
}

// TRLC-LINKS: REQ-TC-952
/// Canonical map from each shadow word of `plan` to its non-shadow home word.
fn shadow_map_of(plan: &Plan) -> BTreeMap<Key, Key> {
    let mut map: BTreeMap<Key, Key> = plan.shadows.iter().cloned().collect();
    let keys: Vec<Key> = map.keys().cloned().collect();
    for k in keys {
        let home = resolve_shadow(&map, &k);
        map.insert(k, home);
    }
    map
}

// TRLC-LINKS: REQ-TC-952
/// Whether DAG node `n` is a non-constant computed operation eligible for `stored_word`
/// reuse without turning constants or leaves into memory loads.
fn is_computed_op(dag: &Dag, n: Id) -> bool {
    dag.as_op(n).is_some_and(|(i, _)| i.op != Opcode::Const)
}

// TRLC-LINKS: REQ-TC-952
/// Walks `roots` in `dag`, stopping at nodes in `stop` and invoking `visit` on every
/// reached node (including stopped nodes).
fn walk_until((dag, stop): (&Dag, &BTreeSet<Id>), roots: &[Id], visit: impl FnMut(Id)) {
    walk_until_fn((dag, roots), (|id| stop.contains(&id), visit));
}

// TRLC-LINKS: REQ-TC-952
/// Appends `n`'s children to `work` unless `stop_at(n)` stops traversal.
fn push_kids((dag, n): (&Dag, Id), stop_at: &mut impl FnMut(Id) -> bool, work: &mut Vec<Id>) {
    if !stop_at(n) {
        work.extend_from_slice(dag.kids(n));
    }
}

// TRLC-LINKS: REQ-TC-952
/// Walks `roots` in `dag`, invoking `visit` on every reached node and stopping traversal
/// whenever `stop_at(id)` returns `true`.
fn walk_until_fn(
    (dag, roots): (&Dag, &[Id]),
    (mut stop_at, mut visit): (impl FnMut(Id) -> bool, impl FnMut(Id)),
) {
    let mut seen = BTreeSet::new();
    let mut work: Vec<Id> = roots.to_vec();
    while let Some(n) = work.pop() {
        if !seen.insert(n) {
            continue;
        }
        visit(n);
        push_kids((dag, n), &mut stop_at, &mut work);
    }
}
