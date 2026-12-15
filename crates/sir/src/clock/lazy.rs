// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Lazy counters and lazy latches for clocked loops (docs/design/clocking.md sections 4.19
//! and 4.20, REQ-TC-937, REQ-TC-938).
//!
//! When `SIR_CLOCK_LAZY=1` (off by default):
//! - Qualifying counter deadline tests (`super::deadline`) move out of the hot loop body
//!   into a single carried integer budget word `D = min_i J_i`. The kernel runs at most `D`
//!   hot iterations per segment and forces a fire when the budget runs out.
//! - A stepping `i32` counter (`Prev(k) + 1`) whose hot value is read only by its own store
//!   becomes *lazy*: its load, increment and store leave the hot path and it is brought up
//!   to date (`c += elapsed`, wrapping `i32`) at each fire and at the end of the call.
//! - A frozen latch (`super::freeze::latch`) whose stored word `Prev(k)` is not read on the
//!   hot path becomes *lazy*: its per-sample store leaves the hot path and it is stored
//!   from its carried edge word only at commit when `elapsed > 0`.
//!
//! Every step is backed by an SMT obligation discharged through the proof ledger:
//! [`counter_step_obligation`], [`budget_min_obligation`], [`budget_sub_obligation`], and
//! [`latch_obligation`]. Any transformation whose obligation is not discharged keeps
//! today's form.

use super::deadline::BIG;
use super::expr::{Dag, Id, Key, Node};
use super::table::{self, Ob, Sink};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

thread_local! {
    /// Whether plans made on this thread use lazy counters, lazy latches and segment
    /// budgets; unset: as the environment says.
    static LAZY: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-937
/// Whether lazy counters, lazy latches and segment budgets are enabled: what [`with_lazy`]
/// set, else `SIR_CLOCK_LAZY=1`.
pub(super) fn enabled() -> bool {
    let env = || std::env::var("SIR_CLOCK_LAZY").is_ok_and(|v| v == "1");
    LAZY.with(|c| c.get()).unwrap_or_else(env)
}

// TRLC-LINKS: REQ-TC-937
/// Runs `f` with the plans of this thread using lazy counters and latches (`on`) or not,
/// whatever the environment says.
pub(crate) fn with_lazy<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let prev = LAZY.with(|c| c.replace(Some(on)));
    let r = f();
    LAZY.with(|c| c.set(prev));
    r
}

/// All `(type, true_arm_other)` combinations for [`latch_obligation`].
pub const LATCH_KINDS: [(Type, bool); 6] = [
    (Type::F32, true),
    (Type::F32, false),
    (Type::I32, true),
    (Type::I32, false),
    (Type::U32, true),
    (Type::U32, false),
];

// TRLC-LINKS: REQ-TC-938
/// Appends an `i32` constant to `ob`.
fn i32_c(ob: &mut Ob, n: i64) -> Value {
    ob.push((Opcode::Const, Type::I32), Imm::Int(n), vec![])
}

// TRLC-LINKS: REQ-TC-938
/// Appends a binary `i32` operation to `ob`.
fn iop(ob: &mut Ob, op: Opcode, (a, b): (Value, Value)) -> Value {
    ob.push((op, Type::I32), Imm::None, vec![a, b])
}

// TRLC-LINKS: REQ-TC-938
/// Appends a compare with condition `c` to `ob`.
fn cmp(ob: &mut Ob, c: Cond, (a, b): (Value, Value)) -> Value {
    ob.push((Opcode::Cmp, Type::I1), Imm::Cond(c), vec![a, b])
}

// TRLC-LINKS: REQ-TC-938
/// Appends a binary `i1` logic op to `ob`.
fn bop(ob: &mut Ob, op: Opcode, (a, b): (Value, Value)) -> Value {
    ob.push((op, Type::I1), Imm::None, vec![a, b])
}

// TRLC-LINKS: REQ-TC-938
/// Proof obligation for lazy counter stepping and commit: for all `i32` `(c, e)`,
/// `c + 0 == c` and `(c + e) + 1 == c + (e + 1)` in 32-bit wrapping arithmetic.
/// By induction on `e >= 0`, `e` hot steps of `+1` equal `c + e`. Discharged when UNSAT.
pub fn counter_step_obligation() -> Function {
    let dag = Dag::default();
    let mut ob = Ob::new(&dag);
    let (c, e) = (ob.param(Type::I32), ob.param(Type::I32));
    let zero = i32_c(&mut ob, 0);
    let one = i32_c(&mut ob, 1);
    let c0 = iop(&mut ob, Opcode::Add, (c, zero));
    let bad_base = cmp(&mut ob, Cond::Ne, (c0, c));
    let ce = iop(&mut ob, Opcode::Add, (c, e));
    let lhs = iop(&mut ob, Opcode::Add, (ce, one));
    let e1 = iop(&mut ob, Opcode::Add, (e, one));
    let rhs = iop(&mut ob, Opcode::Add, (c, e1));
    let bad_step = cmp(&mut ob, Cond::Ne, (lhs, rhs));
    let bad = bop(&mut ob, Opcode::Or, (bad_base, bad_step));
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-938
/// Proof obligation for folding multiple counter horizons `J_i` into a segment budget
/// `J* = min(J_1, ...)`: for all `i32` `(a, b)`, `0 <= a <= 2^24 && 0 <= b <= 2^24` implies
/// `0 <= min(a, b) <= 2^24 && min(a, b) <= a && min(a, b) <= b`. Discharged when UNSAT.
pub fn budget_min_obligation() -> Function {
    let dag = Dag::default();
    let mut ob = Ob::new(&dag);
    let (a, b) = (ob.param(Type::I32), ob.param(Type::I32));
    let zero = i32_c(&mut ob, 0);
    let big = i32_c(&mut ob, BIG);
    let a_lo = cmp(&mut ob, Cond::Ge, (a, zero));
    let a_hi = cmp(&mut ob, Cond::Le, (a, big));
    let b_lo = cmp(&mut ob, Cond::Ge, (b, zero));
    let b_hi = cmp(&mut ob, Cond::Le, (b, big));
    let a_ok = bop(&mut ob, Opcode::And, (a_lo, a_hi));
    let b_ok = bop(&mut ob, Opcode::And, (b_lo, b_hi));
    let hyp = bop(&mut ob, Opcode::And, (a_ok, b_ok));
    let m = iop(&mut ob, Opcode::Min, (a, b));
    let m_lo = cmp(&mut ob, Cond::Ge, (m, zero));
    let m_hi = cmp(&mut ob, Cond::Le, (m, big));
    let m_a = cmp(&mut ob, Cond::Le, (m, a));
    let m_b = cmp(&mut ob, Cond::Le, (m, b));
    let c1 = bop(&mut ob, Opcode::And, (m_lo, m_hi));
    let c2 = bop(&mut ob, Opcode::And, (m_a, m_b));
    let ok = bop(&mut ob, Opcode::And, (c1, c2));
    let not_ok = ob.push((Opcode::Not, Type::I1), Imm::None, vec![ok]);
    let bad = bop(&mut ob, Opcode::And, (hyp, not_ok));
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-938
/// Proof obligation for decrementing a resident segment budget across consecutive kernel
/// calls (`D' = D - e` with counters committed to `c' = c + e`): for all `i32` `(c, d, e, k)`,
/// `0 <= e <= d <= 2^24` implies `0 <= d - e <= 2^24`, and further `1 <= k <= d - e`
/// implies `1 <= e + k <= d` and `(c + e) + k == c + (e + k)`. Discharged when UNSAT.
pub fn budget_sub_obligation() -> Function {
    let dag = Dag::default();
    let mut ob = Ob::new(&dag);
    let (c, d, e, k) = (
        ob.param(Type::I32),
        ob.param(Type::I32),
        ob.param(Type::I32),
        ob.param(Type::I32),
    );
    let zero = i32_c(&mut ob, 0);
    let one = i32_c(&mut ob, 1);
    let big = i32_c(&mut ob, BIG);
    let e_lo = cmp(&mut ob, Cond::Ge, (e, zero));
    let e_hi = cmp(&mut ob, Cond::Le, (e, d));
    let d_hi = cmp(&mut ob, Cond::Le, (d, big));
    let h1 = bop(&mut ob, Opcode::And, (e_lo, e_hi));
    let hyp_range = bop(&mut ob, Opcode::And, (h1, d_hi));
    let rem = iop(&mut ob, Opcode::Sub, (d, e));
    let r_lo = cmp(&mut ob, Cond::Ge, (rem, zero));
    let r_hi = cmp(&mut ob, Cond::Le, (rem, big));
    let rem_ok = bop(&mut ob, Opcode::And, (r_lo, r_hi));
    let not_rem = ob.push((Opcode::Not, Type::I1), Imm::None, vec![rem_ok]);
    let bad_rem = bop(&mut ob, Opcode::And, (hyp_range, not_rem));

    let k_lo = cmp(&mut ob, Cond::Ge, (k, one));
    let k_hi = cmp(&mut ob, Cond::Le, (k, rem));
    let k_ok = bop(&mut ob, Opcode::And, (k_lo, k_hi));
    let step_hyp = bop(&mut ob, Opcode::And, (hyp_range, k_ok));
    let ek = iop(&mut ob, Opcode::Add, (e, k));
    let ek_lo = cmp(&mut ob, Cond::Ge, (ek, one));
    let ek_hi = cmp(&mut ob, Cond::Le, (ek, d));
    let ce = iop(&mut ob, Opcode::Add, (c, e));
    let lhs = iop(&mut ob, Opcode::Add, (ce, k));
    let rhs = iop(&mut ob, Opcode::Add, (c, ek));
    let eq = cmp(&mut ob, Cond::Eq, (lhs, rhs));
    let s1 = bop(&mut ob, Opcode::And, (ek_lo, ek_hi));
    let step_ok = bop(&mut ob, Opcode::And, (s1, eq));
    let not_step = ob.push((Opcode::Not, Type::I1), Imm::None, vec![step_ok]);
    let bad_step = bop(&mut ob, Opcode::And, (step_hyp, not_step));

    let bad = bop(&mut ob, Opcode::Or, (bad_rem, bad_step));
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-938
/// Bit-exact equality of two values of type `ty` (bitcasting `f32` to `i32` so NaNs and
/// signed zeros are compared bit-for-bit).
fn bit_eq(ob: &mut Ob, ty: Type, (a, b): (Value, Value)) -> Value {
    let (a, b) = if ty == Type::F32 {
        (
            ob.push((Opcode::Bitcast, Type::I32), Imm::None, vec![a]),
            ob.push((Opcode::Bitcast, Type::I32), Imm::None, vec![b]),
        )
    } else {
        (a, b)
    };
    cmp(ob, Cond::Eq, (a, b))
}

// TRLC-LINKS: REQ-TC-938
/// Proof obligation for a lazy frozen latch of type `ty` (`true_arm_other`: true for
/// `select(c, a, x)`, false for `select(c, x, a)`):
/// 1. Idempotence: applying the select twice yields the exact same bits `L2 == L`;
/// 2. Commit: `commit = select(e > 0, L, x)` equals `x` bit-for-bit when `e == 0` and
///    equals `L` bit-for-bit when `e > 0`.
///
/// Discharged when UNSAT.
pub fn latch_obligation(ty: Type, true_arm_other: bool) -> Function {
    let dag = Dag::default();
    let mut ob = Ob::new(&dag);
    let (cond, a, x, e) = (
        ob.param(Type::I1),
        ob.param(ty),
        ob.param(ty),
        ob.param(Type::I32),
    );
    let step = |ob: &mut Ob, cur: Value| {
        let args = if true_arm_other {
            vec![cond, a, cur]
        } else {
            vec![cond, cur, a]
        };
        ob.push((Opcode::Select, ty), Imm::None, args)
    };
    let l1 = step(&mut ob, x);
    let l2 = step(&mut ob, l1);
    let idem = bit_eq(&mut ob, ty, (l2, l1));
    let bad_idem = ob.push((Opcode::Not, Type::I1), Imm::None, vec![idem]);

    let zero = i32_c(&mut ob, 0);
    let pos = cmp(&mut ob, Cond::Gt, (e, zero));
    let is_zero = cmp(&mut ob, Cond::Eq, (e, zero));
    let committed = ob.push((Opcode::Select, ty), Imm::None, vec![pos, l1, x]);
    let eq_x = bit_eq(&mut ob, ty, (committed, x));
    let ne_x = ob.push((Opcode::Not, Type::I1), Imm::None, vec![eq_x]);
    let bad_zero = bop(&mut ob, Opcode::And, (is_zero, ne_x));
    let eq_l = bit_eq(&mut ob, ty, (committed, l1));
    let ne_l = ob.push((Opcode::Not, Type::I1), Imm::None, vec![eq_l]);
    let bad_pos = bop(&mut ob, Opcode::And, (pos, ne_l));

    let b1 = bop(&mut ob, Opcode::Or, (bad_idem, bad_zero));
    let bad = bop(&mut ob, Opcode::Or, (b1, bad_pos));
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-938
/// Whether the segment-budget obligations (`budget_min` and `budget_sub`) are discharged.
pub(super) fn budget_proved() -> bool {
    let min_ob = budget_min_obligation();
    if !table::proved(&min_ob) {
        unproved("budget_min", &min_ob);
        return false;
    }
    let sub_ob = budget_sub_obligation();
    if !table::proved(&sub_ob) {
        unproved("budget_sub", &sub_ob);
        return false;
    }
    true
}

/// Other hot roots whose cones forbid making a candidate word lazy.
pub(super) type HotUses<'a> = (&'a [Id], &'a [(Id, Id)], &'a [Id], &'a [(Id, Id)]);

/// Candidate stepping counters (`key -> (next, prev)`).
type CandCounters = BTreeMap<Key, (Id, Id)>;

/// Candidate frozen latches (`key -> (Word node, ty, true_arm_other)`).
type CandLatches = BTreeMap<Key, (Id, Type, bool)>;

// TRLC-LINKS: REQ-TC-937
/// Stepping counter and frozen latch candidates present in `stores`.
fn candidates(
    dag: &Dag,
    stores: &BTreeMap<Key, Id>,
    latches: &CandLatches,
) -> (CandCounters, CandLatches) {
    let counters = super::deadline::stepping_counters(dag, stores);
    let cand_counters = stores
        .iter()
        .filter_map(|(k, &next)| Some((k.clone(), (next, *counters.get(&next)?))))
        .collect();
    let cand_latches = latches
        .iter()
        .filter(|(k, (w, ty, _))| {
            stores.get(*k) == Some(w) && matches!(ty, Type::F32 | Type::I32 | Type::U32)
        })
        .map(|(k, v)| (k.clone(), *v))
        .collect();
    (cand_counters, cand_latches)
}

// TRLC-LINKS: REQ-TC-937
/// Nodes and `Prev` keys reachable from every hot root outside `cand_counters` and
/// `cand_latches`.
fn hot_used(
    dag: &Dag,
    (stores, (carried, outs, test_vals, deadline)): (&BTreeMap<Key, Id>, HotUses<'_>),
    (cand_counters, cand_latches): (&CandCounters, &CandLatches),
) -> (BTreeSet<Id>, BTreeSet<Key>) {
    let mut roots: Vec<Id> = stores
        .iter()
        .filter(|(k, _)| !cand_counters.contains_key(*k) && !cand_latches.contains_key(*k))
        .map(|(_, &v)| v)
        .collect();
    roots.extend_from_slice(carried);
    roots.extend(outs.iter().flat_map(|(a, v)| [*a, *v]));
    roots.extend_from_slice(test_vals);
    roots.extend(deadline.iter().flat_map(|(n, b)| [*n, *b]));
    let used: BTreeSet<Id> = dag.cone(&roots).into_iter().collect();
    let used_prev = used
        .iter()
        .filter_map(|&n| match dag.node(n) {
            Node::Prev(k) => Some(k.clone()),
            _ => None,
        })
        .collect();
    (used, used_prev)
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-938
/// Accepted lazy counters among `cands` when `counter_step_obligation` is discharged.
fn proved_counters(
    cands: &BTreeMap<Key, (Id, Id)>,
    (used, used_prev): (&BTreeSet<Id>, &BTreeSet<Key>),
) -> Vec<Key> {
    if cands.is_empty() {
        return Vec::new();
    }
    let step_ob = counter_step_obligation();
    if !table::proved(&step_ob) {
        unproved("counter_step", &step_ob);
        return Vec::new();
    }
    cands
        .iter()
        .filter(|(k, (next, prev))| {
            !used.contains(next) && !used.contains(prev) && !used_prev.contains(*k)
        })
        .map(|(k, _)| k.clone())
        .collect()
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-938
/// Accepted lazy latches among `cands` whose `latch_obligation` is discharged.
fn proved_latches(
    cands: &BTreeMap<Key, (Id, Type, bool)>,
    used_prev: &BTreeSet<Key>,
) -> Vec<(Key, Id)> {
    let mut out = Vec::new();
    for (k, &(word, ty, true_arm_other)) in cands {
        if used_prev.contains(k) {
            continue;
        }
        let ob = latch_obligation(ty, true_arm_other);
        if table::proved(&ob) {
            out.push((k.clone(), word));
        } else {
            unproved("latch", &ob);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-937, REQ-TC-938
/// Extracts lazy counters and lazy latches from `stores`, removing accepted words from
/// `stores`. A word is made lazy only when no other hot root reads its `Prev(k)` (or hot
/// next value) and its SMT obligation is discharged.
pub(super) fn extract(
    (dag, stores): (&Dag, &mut BTreeMap<Key, Id>),
    hot: HotUses<'_>,
    latches: &BTreeMap<Key, (Id, Type, bool)>,
) -> (Vec<Key>, Vec<(Key, Id)>) {
    let (cand_counters, cand_latches) = candidates(dag, stores, latches);
    if cand_counters.is_empty() && cand_latches.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let (used, used_prev) = hot_used(dag, (stores, hot), (&cand_counters, &cand_latches));
    let lazy_counters = proved_counters(&cand_counters, (&used, &used_prev));
    let lazy_latches = proved_latches(&cand_latches, &used_prev);
    for k in &lazy_counters {
        stores.remove(k);
    }
    for (k, _) in &lazy_latches {
        stores.remove(k);
    }
    (lazy_counters, lazy_latches)
}

// TRLC-LINKS: REQ-TC-938
/// `SIR_CLOCK_TRACE=2`: a lazy-counter or lazy-latch obligation that was not proved.
fn unproved(kind: &str, ob: &Function) {
    if std::env::var("SIR_CLOCK_TRACE").is_ok_and(|v| v == "2") {
        eprintln!("clock: lazy {kind} not proved:\n{ob}");
    }
}
