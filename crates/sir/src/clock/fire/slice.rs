// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Static source-change classification, mode-off invariance, and cross-stage reuse for
//! sliced fast-fire routines (`SIR_CLOCK_SLICE=1`, REQ-TC-957, REQ-TC-958, REQ-TC-980,
//! REQ-TC-981).
//!
//! ## Table invariant
//!
//! Every skip emitted under `SIR_CLOCK_SLICE=1` relies on the following invariant:
//!
//! > At every entry of the exact iteration function (`_exact`), every moving table word `t`
//! > in the kernel instance `k` already holds its exact post-edge value `f_t(S_0)`, where
//! > `S_0` is the program instance state at the start of the current hot segment (before
//! > the `elapsed` hot iterations of that segment).
//!
//! Where this invariant is established and maintained:
//! 1. **Non-resident kernel (`cx.place == None`)**: `Site::setup` fills every table word
//!    from `S_0` before each kernel call.
//! 2. **Resident kernel (`cx.place == Some(base)`)**: non-resident table words (`self.each`)
//!    are filled on every call by `Site::setup`. Resident table words (`self.once`) depend
//!    only on instance words modified by `init` functions and the bound loop itself
//!    (`resident::Survey`): every `init` function clears the dirty word to `0`
//!    (`mark_inits`), the fallback loop clears it to `0` (`Site::clear`), and whenever
//!    `dirty == 0`, `Site::setup` branches to `Site::refill` to fill every word of
//!    `self.once` and set `dirty = 1`. Between consecutive kernel calls with `dirty == 1`,
//!    non-hot-stored non-lazy words do not change, lazy counters and latches are committed
//!    at `Site::commit`, and a resident budget/epoch advances via `epoch_sub_obligation`.
//! 3. **Every fire**: the exact iteration updates every table word whose post-fire value
//!    `f_t(S_next)` is not statically proved equal to `f_t(S_0)`, re-establishing
//!    `k[t] == f_t(S_next)` before returning to the kernel.
//!
//! ## Exactness
//!
//! Every static skip is proved either by hash-consed DAG identity under guard specialization
//! or by universal `i32` algebraic identities (`zero_id_obligation`, `zero_absorb_obligation`)
//! discharged through the `sir-smt` proof ledger. Any table word whose invariance claim is
//! not discharged stays unconditional.

use super::super::bind::Cx;
use super::super::expr::{Dag, Id, Key, Node};
use super::super::plan::Plan;
use super::super::table::{self, ModeDnf, Ob, Sink};
use super::plan::{norm_cond, GuardKey};
use super::shadow_map_of;
use super::short::collect_or_terms;
use super::whole::WholePlan;
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Maximum number of change-guard atoms tracked in one signed `i32` `event_mask`.
const MAX_ATOMS: usize = 30;

/// Integer ops proved to satisfy `x op 0 == x` (and `0 op x == x` for commutative ops).
pub const ZERO_ID_OPS: [Opcode; 4] = [Opcode::Sub, Opcode::Add, Opcode::Or, Opcode::Xor];

/// Integer ops proved to satisfy `x op 0 == 0 && 0 op x == 0`.
pub const ZERO_ABSORB_OPS: [Opcode; 2] = [Opcode::Mul, Opcode::And];

/// Integer ops proved to satisfy commutativity `a op b == b op a`.
pub const COMM_OPS: [Opcode; 5] = [
    Opcode::Add,
    Opcode::Mul,
    Opcode::Or,
    Opcode::And,
    Opcode::Xor,
];

/// Scalar types proved to satisfy nested zero-arm select commutativity
/// `select(a, select(b, x, z), z) == select(b, select(a, x, z), z)`.
pub const SELECT_COMM_TYS: [Type; 2] = [Type::I32, Type::F32];

// TRLC-LINKS: REQ-TC-958
/// Appends an `i32` constant to `ob`.
fn ob_i32(ob: &mut Ob, n: i64) -> Value {
    ob.push((Opcode::Const, Type::I32), Imm::Int(n), vec![])
}

// TRLC-LINKS: REQ-TC-958
/// Appends a binary `i32` operation to `ob`.
fn ob_iop(ob: &mut Ob, op: Opcode, (a, b): (Value, Value)) -> Value {
    ob.push((op, Type::I32), Imm::None, vec![a, b])
}

// TRLC-LINKS: REQ-TC-958
/// Appends a compare instruction to `ob`.
fn ob_cmp(ob: &mut Ob, c: Cond, (a, b): (Value, Value)) -> Value {
    ob.push((Opcode::Cmp, Type::I1), Imm::Cond(c), vec![a, b])
}

// TRLC-LINKS: REQ-TC-958
/// Proof obligation for `i32` zero-identity of `op` (`Sub`: `x - 0 == x`; `Add`, `Or`,
/// `Xor`: `x op 0 == x && 0 op x == x`). Discharged when UNSAT.
pub fn zero_id_obligation(op: Opcode) -> Function {
    let dag = Dag::default();
    let mut ob = Ob::new(&dag);
    let x = ob.param(Type::I32);
    let zero = ob_i32(&mut ob, 0);
    let r = ob_iop(&mut ob, op, (x, zero));
    let bad_r = ob_cmp(&mut ob, Cond::Ne, (r, x));
    let bad = if op == Opcode::Sub {
        bad_r
    } else {
        let l = ob_iop(&mut ob, op, (zero, x));
        let bad_l = ob_cmp(&mut ob, Cond::Ne, (l, x));
        ob.push((Opcode::Or, Type::I1), Imm::None, vec![bad_r, bad_l])
    };
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-958
/// Proof obligation for `i32` zero-absorption of `op` (`Mul`, `And`:
/// `x op 0 == 0 && 0 op x == 0`). Discharged when UNSAT.
pub fn zero_absorb_obligation(op: Opcode) -> Function {
    let dag = Dag::default();
    let mut ob = Ob::new(&dag);
    let x = ob.param(Type::I32);
    let zero = ob_i32(&mut ob, 0);
    let r = ob_iop(&mut ob, op, (x, zero));
    let l = ob_iop(&mut ob, op, (zero, x));
    let bad_r = ob_cmp(&mut ob, Cond::Ne, (r, zero));
    let bad_l = ob_cmp(&mut ob, Cond::Ne, (l, zero));
    let bad = ob.push((Opcode::Or, Type::I1), Imm::None, vec![bad_r, bad_l]);
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-958
/// Proof obligation for `i32` multiplicative unit identity (`x * 1 == x && 1 * x == x`).
/// Discharged when UNSAT.
pub fn one_mul_obligation() -> Function {
    let dag = Dag::default();
    let mut ob = Ob::new(&dag);
    let x = ob.param(Type::I32);
    let one = ob_i32(&mut ob, 1);
    let r = ob_iop(&mut ob, Opcode::Mul, (x, one));
    let l = ob_iop(&mut ob, Opcode::Mul, (one, x));
    let bad_r = ob_cmp(&mut ob, Cond::Ne, (r, x));
    let bad_l = ob_cmp(&mut ob, Cond::Ne, (l, x));
    let bad = ob.push((Opcode::Or, Type::I1), Imm::None, vec![bad_r, bad_l]);
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-981
/// Proof obligation for `i32` commutativity of `op` (`a op b == b op a`). Discharged when
/// UNSAT.
pub fn comm_obligation(op: Opcode) -> Function {
    let dag = Dag::default();
    let mut ob = Ob::new(&dag);
    let (a, b) = (ob.param(Type::I32), ob.param(Type::I32));
    let ab = ob_iop(&mut ob, op, (a, b));
    let ba = ob_iop(&mut ob, op, (b, a));
    let bad = ob_cmp(&mut ob, Cond::Ne, (ab, ba));
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-981
/// Proof obligation for `i32` associativity of bitwise `Or` (`(a | b) | c == a | (b | c)`).
/// Discharged when UNSAT.
pub fn assoc_or_obligation() -> Function {
    let dag = Dag::default();
    let mut ob = Ob::new(&dag);
    let (a, b, c) = (
        ob.param(Type::I32),
        ob.param(Type::I32),
        ob.param(Type::I32),
    );
    let ab = ob_iop(&mut ob, Opcode::Or, (a, b));
    let lhs = ob_iop(&mut ob, Opcode::Or, (ab, c));
    let bc = ob_iop(&mut ob, Opcode::Or, (b, c));
    let rhs = ob_iop(&mut ob, Opcode::Or, (a, bc));
    let bad = ob_cmp(&mut ob, Cond::Ne, (lhs, rhs));
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-981
/// Proof obligation for bit-exact commutativity of nested same-else selects of type `ty`:
/// `select(a, select(b, x, z), z) == select(b, select(a, x, z), z)`. Discharged when UNSAT.
pub fn select_nest_comm_obligation(ty: Type) -> Function {
    let dag = Dag::default();
    let mut ob = Ob::new(&dag);
    let (a, b, x, z) = (
        ob.param(Type::I1),
        ob.param(Type::I1),
        ob.param(ty),
        ob.param(ty),
    );
    let bx = ob.push((Opcode::Select, ty), Imm::None, vec![b, x, z]);
    let lhs = ob.push((Opcode::Select, ty), Imm::None, vec![a, bx, z]);
    let ax = ob.push((Opcode::Select, ty), Imm::None, vec![a, x, z]);
    let rhs = ob.push((Opcode::Select, ty), Imm::None, vec![b, ax, z]);
    let (l, r) = if ty == Type::F32 {
        (
            ob.push((Opcode::Bitcast, Type::I32), Imm::None, vec![lhs]),
            ob.push((Opcode::Bitcast, Type::I32), Imm::None, vec![rhs]),
        )
    } else {
        (lhs, rhs)
    };
    let bad = ob_cmp(&mut ob, Cond::Ne, (l, r));
    ob.finish(bad)
}

/// Ledger-verified algebraic simplification and canonicalization flags for [`SlicePlan`].
#[derive(Clone, Copy, Default)]
struct AlgProofs {
    zero_id: [bool; 4],
    zero_absorb: [bool; 2],
    one_mul: bool,
    comm: [bool; 5],
    assoc_or: bool,
    select_comm: [bool; 2],
}

impl AlgProofs {
    // TRLC-LINKS: REQ-TC-958, REQ-TC-981
    /// Checks all algebraic simplification and canonicalization obligations against the ledger.
    fn check() -> Self {
        let mut out = Self::default();
        for (i, &op) in ZERO_ID_OPS.iter().enumerate() {
            out.zero_id[i] = table::proved(&zero_id_obligation(op));
        }
        for (i, &op) in ZERO_ABSORB_OPS.iter().enumerate() {
            out.zero_absorb[i] = table::proved(&zero_absorb_obligation(op));
        }
        out.one_mul = table::proved(&one_mul_obligation());
        for (i, &op) in COMM_OPS.iter().enumerate() {
            out.comm[i] = table::proved(&comm_obligation(op));
        }
        out.assoc_or = table::proved(&assoc_or_obligation());
        for (i, &ty) in SELECT_COMM_TYS.iter().enumerate() {
            out.select_comm[i] = table::proved(&select_nest_comm_obligation(ty));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-958
    /// Whether `zero_id_obligation(op)` is discharged.
    fn has_zero_id(self, op: Opcode) -> bool {
        ZERO_ID_OPS
            .iter()
            .position(|&o| o == op)
            .is_some_and(|i| self.zero_id[i])
    }

    // TRLC-LINKS: REQ-TC-958
    /// Whether `zero_absorb_obligation(op)` is discharged.
    fn has_zero_absorb(self, op: Opcode) -> bool {
        ZERO_ABSORB_OPS
            .iter()
            .position(|&o| o == op)
            .is_some_and(|i| self.zero_absorb[i])
    }

    // TRLC-LINKS: REQ-TC-981
    /// Whether `comm_obligation(op)` is discharged.
    fn has_comm(self, op: Opcode) -> bool {
        COMM_OPS
            .iter()
            .position(|&o| o == op)
            .is_some_and(|i| self.comm[i])
    }

    // TRLC-LINKS: REQ-TC-981
    /// Whether both `assoc_or_obligation` and `comm_obligation(Opcode::Or)` are discharged.
    fn has_or_assoc_comm(self) -> bool {
        self.assoc_or && self.has_comm(Opcode::Or)
    }

    // TRLC-LINKS: REQ-TC-981
    /// Whether `select_nest_comm_obligation(ty)` is discharged (`U32` shares `I32` bits).
    fn has_select_comm(self, ty: Type) -> bool {
        match ty {
            Type::I32 | Type::U32 => self.select_comm[0],
            Type::F32 => self.select_comm[1],
            _ => false,
        }
    }
}

/// One guard event tracked as a single bit in `event_mask: i32`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ChangeAtom {
    /// Guarded group `(stage, group_idx)` in `WholePlan::stages`.
    Group(usize, usize),
}

/// One short-circuited `Or` chain emitted during `exact_whole_fast` whose `done_blk`
/// parameters dominate `fill_fast`.
pub(super) struct RecordedOr {
    pub(super) root_id: Id,
    pub(super) res_val: Value,
    pub(super) terms: Vec<(Id, Value)>,
    /// When the outer gate was a disjunction of positive integer `Prev(k)` loads, `(home
    /// keys, any_nz)` so `fill_sliced` can reuse the already-computed `any_mode_nz`.
    pub(super) any_gate_nz: Option<(BTreeSet<Key>, Value)>,
    /// Raw bitwise integer `Or` value (`w_0 | ... | w_{k-1}`) before `to_nonzero`, when
    /// available from fast integer gating, for cheap integer-OR combining in dispatch.
    pub(super) any_gate_raw: Option<(BTreeSet<Key>, Value, Type)>,
}

/// One term of a refill `Or` chain matched to an already-emitted `exact_whole_fast` term.
pub(super) struct OrReuseTerm {
    pub(super) plan_term_id: Id,
    pub(super) reused_val: Value,
    pub(super) diff_mask: u32,
}

/// Cross-stage reuse plan for a refill `Or` chain whose terms match a [`RecordedOr`]
/// whenever `diff_mask` bits are clear.
pub(super) struct OrReusePlan {
    pub(super) all_diff_mask: u32,
    pub(super) root_val: Value,
    pub(super) terms: Vec<OrReuseTerm>,
}

/// Cross-stage reuse of a plain coefficient value from `exact_whole_fast` under `mask == 0`
/// (and also whenever all `mode_words` are 0 post-iteration if `mode_off_ok` is true).
#[derive(Clone, Debug)]
pub(super) enum NodeReuse {
    /// Already in SSA value `Value` (dominating `fill_fast`).
    Val(u32, bool, Value),
    /// Already stored in post-iteration instance word `Key`.
    StoredWord(u32, bool, Key),
}

/// Proved mode-off invariance set: when all `mode_words` are 0 and `(event_mask &
/// mode_change_mask) == 0`, every word in `mode_words` and `unchanged_latches` equals its
/// `S_0` value; `always_zero_latches` hold whenever all `mode_words` are 0 before AND after.
pub(super) struct ModeOffPlan {
    pub(super) mode_words: Vec<Key>,
    pub(super) mode_change_mask: u32,
    pub(super) unchanged_latches: BTreeSet<Key>,
    pub(super) always_zero_latches: BTreeSet<Key>,
}

/// Specialization environment for proving hash-consed DAG identity.
#[derive(Default)]
struct SpecEnv {
    false_guards: BTreeSet<GuardKey>,
    replace: BTreeMap<Id, Id>,
    assume: Option<GuardKey>,
}

impl SpecEnv {
    // TRLC-LINKS: REQ-TC-958
    /// Whether guard `gk` is assumed true in `self`.
    fn is_true(&self, gk: GuardKey) -> bool {
        self.false_guards.contains(&gk.neg()) || self.assume == Some(gk)
    }

    // TRLC-LINKS: REQ-TC-958
    /// Whether guard `gk` is assumed false in `self`.
    fn is_false(&self, gk: GuardKey) -> bool {
        self.false_guards.contains(&gk) || self.assume == Some(gk.neg())
    }
}

/// Static change analysis, mode-off plan, and unified DAG for one sliced fast-fire routine.
pub(super) struct SlicePlan {
    pub(super) dag: Dag,
    alg: AlgProofs,
    wp_next: BTreeMap<Key, Id>,
    shadow_map: BTreeMap<Key, Key>,
    pub(super) atoms: Vec<ChangeAtom>,
    group_bit: BTreeMap<(usize, usize), u32>,
    guard_bit: BTreeMap<GuardKey, u32>,
    group_origs: Vec<Vec<(Key, Id)>>,
    word_change: BTreeMap<Key, Option<u32>>,
    pub(super) mode_off: Option<ModeOffPlan>,
}

// TRLC-LINKS: REQ-TC-958
/// Whether `key` can change during hot iterations or lazy commits (`plan.stores`,
/// `plan.lazy_counters`, or `plan.lazy_latches`).
pub(super) fn hot_or_lazy_changed(plan: &Plan, key: &Key) -> bool {
    plan.stores.contains_key(key)
        || plan.lazy_counters.contains(key)
        || plan.lazy_latches.iter().any(|(lk, _)| lk == key)
}

// TRLC-LINKS: REQ-TC-958
/// Whether a pure scalar op on constant operands may be folded with `interp::eval_pure`.
fn can_const_fold((dag, n): (&Dag, Id), (i, args): (&Inst, &[Id])) -> bool {
    let bad_op = i.op.has_side_effects()
        || matches!(
            i.op,
            Opcode::Const
                | Opcode::Load
                | Opcode::Div
                | Opcode::Rem
                | Opcode::Stack
                | Opcode::Addr
                | Opcode::PtrAdd
                | Opcode::PtrDiff
                | Opcode::VSplat
                | Opcode::VBuild
                | Opcode::VGet
                | Opcode::AccZero
                | Opcode::AccMac
                | Opcode::AccRnd
                | Opcode::AccSat
                | Opcode::AccGet
        );
    if bad_op || args.is_empty() {
        return false;
    }
    let ok_ty = |t: Type| matches!(t, Type::I1 | Type::I32 | Type::U32 | Type::F32);
    ok_ty(dag.ty(n))
        && args
            .iter()
            .all(|&a| ok_ty(dag.ty(a)) && dag.const_of(a).is_some())
}

// TRLC-LINKS: REQ-TC-958
/// Constant-folds `i` applied to constant `args` via `crate::interp::eval_pure`.
fn fold_const_op((dag, n): (&mut Dag, Id), (i, args): (&Inst, &[Id])) -> Option<Id> {
    if !can_const_fold((dag, n), (i, args)) {
        return None;
    }
    let vals: Vec<crate::interp::Val> = args
        .iter()
        .map(|&a| crate::interp::Val::W(dag.const_of(a).unwrap() as u32))
        .collect();
    let tys: Vec<Type> = args.iter().map(|&a| dag.ty(a)).collect();
    let rt = dag.ty(n);
    let res = crate::interp::eval_pure(i, (&vals, &tys), rt).w();
    let imm = match rt {
        Type::I32 => i64::from(res as i32),
        _ => i64::from(res),
    };
    Some(dag.konst(rt, imm))
}

// TRLC-LINKS: REQ-TC-958
/// Returns `args[0]` when `flag1` holds, else `args[1]` when `flag0` holds.
fn pick_other_if((flag0, flag1): (bool, bool), args: [Id; 2]) -> Option<Id> {
    if flag1 {
        Some(args[0])
    } else if flag0 {
        Some(args[1])
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-958
/// Applies proved `i32`/`u32` zero-identity laws (`x - 0 == x`, `x op 0 == x`, `0 op x == x`).
fn apply_int_zero_id(
    alg: AlgProofs,
    (op, z0, z1): (Opcode, bool, bool),
    args: [Id; 2],
) -> Option<Id> {
    if !alg.has_zero_id(op) {
        return None;
    }
    match op {
        Opcode::Sub => z1.then_some(args[0]),
        Opcode::Add | Opcode::Or | Opcode::Xor => pick_other_if((z0, z1), args),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-958
/// Applies proved `i32`/`u32` zero-absorption (`Mul`, `And`) and multiplicative-unit laws.
fn apply_int_mul_and(
    dag: &mut Dag,
    alg: AlgProofs,
    (ty, op, args): (Type, Opcode, [Id; 2]),
) -> Option<Id> {
    let any_zero = dag.const_of(args[0]) == Some(0) || dag.const_of(args[1]) == Some(0);
    if alg.has_zero_absorb(op) && any_zero {
        return Some(dag.konst(ty, 0));
    }
    if op != Opcode::Mul || !alg.one_mul {
        return None;
    }
    let (o0, o1) = (
        dag.const_of(args[0]) == Some(1),
        dag.const_of(args[1]) == Some(1),
    );
    pick_other_if((o0, o1), args)
}

// TRLC-LINKS: REQ-TC-958
/// Applies boolean `i1` identity and absorption laws for `And` and `Or`.
fn apply_i1_alg(dag: &mut Dag, op: Opcode, args: [Id; 2]) -> Option<Id> {
    let (z0, z1) = (
        dag.const_of(args[0]) == Some(0),
        dag.const_of(args[1]) == Some(0),
    );
    let (o0, o1) = (
        dag.const_of(args[0]) == Some(1),
        dag.const_of(args[1]) == Some(1),
    );
    match op {
        Opcode::And => (z0 || z1)
            .then(|| dag.konst(Type::I1, 0))
            .or_else(|| pick_other_if((o0, o1), args)),
        Opcode::Or => (o0 || o1)
            .then(|| dag.konst(Type::I1, 1))
            .or_else(|| pick_other_if((z0, z1), args)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-958
/// Applies ledger-proved algebraic zero and unit rules to `(i, args)` in `dag`.
fn apply_alg(dag: &mut Dag, alg: AlgProofs, (ty, i, args): (Type, &Inst, &[Id])) -> Option<Id> {
    let [a0, a1] = *args else {
        return None;
    };
    if ty == Type::I1 {
        return apply_i1_alg(dag, i.op, [a0, a1]);
    }
    if !matches!(ty, Type::I32 | Type::U32) {
        return None;
    }
    let (z0, z1) = (dag.const_of(a0) == Some(0), dag.const_of(a1) == Some(0));
    apply_int_zero_id(alg, (i.op, z0, z1), [a0, a1])
        .or_else(|| apply_int_mul_and(dag, alg, (ty, i.op, [a0, a1])))
}

// TRLC-LINKS: REQ-TC-981
/// Flattens an `i32`/`u32` `Or` tree rooted at `id` into leaf operands for canonical sorting.
fn flatten_or_i32(dag: &Dag, id: Id, out: &mut Vec<Id>) {
    if matches!(dag.ty(id), Type::I32 | Type::U32) {
        if let Some([a, b]) = dag.args_of(id, Opcode::Or) {
            flatten_or_i32(dag, *a, out);
            flatten_or_i32(dag, *b, out);
            return;
        }
    }
    out.push(id);
}

// TRLC-LINKS: REQ-TC-981
/// Canonicalizes an `i32`/`u32` `Or` node by flattening and sorting its leaf operands.
fn canon_or_i32(dag: &mut Dag, i: &Inst, args: [Id; 2]) -> Id {
    let mut leaves = Vec::new();
    flatten_or_i32(dag, args[0], &mut leaves);
    flatten_or_i32(dag, args[1], &mut leaves);
    leaves.sort_unstable();
    let mut acc = leaves[0];
    for &leaf in &leaves[1..] {
        acc = dag.op(i, vec![acc, leaf]);
    }
    acc
}

// TRLC-LINKS: REQ-TC-981
/// Canonicalizes nested same-else selects `Select(c_1, Select(c_2, ..., x, z), z)` by
/// sorting their guard conditions in ascending `Id` order (proved by `select_nest_comm`).
fn canon_select_nest(dag: &mut Dag, i: &Inst, args: [Id; 3]) -> Id {
    let [c0, mut inner, z] = args;
    let mut conds = vec![c0];
    while let Some([ck, tk, ek]) = dag.args_of(inner, Opcode::Select) {
        if *ek != z {
            break;
        }
        conds.push(*ck);
        inner = *tk;
    }
    if conds.len() < 2 {
        return dag.op(i, vec![c0, args[1], z]);
    }
    conds.sort_unstable();
    let mut cur = inner;
    for &c in conds.iter().rev() {
        cur = dag.op(i, vec![c, cur, z]);
    }
    cur
}

// TRLC-LINKS: REQ-TC-981
/// Returns `n` if canonicalized operands `na` match `orig`, else interns `dag.op(i, na)`.
fn finish_canon_op(dag: &mut Dag, (n, i): (Id, &Inst), (orig, na): (&[Id], Vec<Id>)) -> Id {
    if na == orig {
        n
    } else {
        dag.op(i, na)
    }
}

// TRLC-LINKS: REQ-TC-981
/// Canonicalizes a binary `i32`/`u32` op under proved `Or` associativity or commutativity.
fn canon_int_bin(
    (dag, alg): (&mut Dag, AlgProofs),
    (n, i): (Id, &Inst),
    (orig, na): (&[Id], &[Id]),
) -> Option<Id> {
    let [a, b] = *na else {
        return None;
    };
    if !matches!(dag.ty(n), Type::I32 | Type::U32) {
        return None;
    }
    if i.op == Opcode::Or && alg.has_or_assoc_comm() {
        return Some(canon_or_i32(dag, i, [a, b]));
    }
    if !alg.has_comm(i.op) {
        return None;
    }
    let pair = if a > b { vec![b, a] } else { vec![a, b] };
    Some(finish_canon_op(dag, (n, i), (orig, pair)))
}

// TRLC-LINKS: REQ-TC-981
/// Applies proved algebraic canonicalization to a `Node::Op` whose arguments are already
/// canonicalized as `na`.
fn canon_op(
    (dag, alg): (&mut Dag, AlgProofs),
    (n, i): (Id, &Inst),
    (orig, na): (&[Id], Vec<Id>),
) -> Id {
    if let Some(res) = canon_int_bin((dag, alg), (n, i), (orig, &na)) {
        return res;
    }
    let can_sel = i.op == Opcode::Select && alg.has_select_comm(dag.ty(n));
    if can_sel && na.len() == 3 {
        return canon_select_nest(dag, i, [na[0], na[1], na[2]]);
    }
    finish_canon_op(dag, (n, i), (orig, na))
}

// TRLC-LINKS: REQ-TC-981
/// Canonicalizes DAG node `n` bottom-up using ledger-proved commutativity (`Add`, `Mul`,
/// `Or`, `And`, `Xor`), `Or` associativity, and nested same-else `Select` commutativity.
fn canon_node((dag, alg): (&mut Dag, AlgProofs), n: Id, memo: &mut BTreeMap<Id, Id>) -> Id {
    if let Some(&r) = memo.get(&n) {
        return r;
    }
    let res = match dag.node(n).clone() {
        Node::Op(i, args) => {
            let na: Vec<Id> = args
                .iter()
                .map(|&a| canon_node((dag, alg), a, memo))
                .collect();
            canon_op((dag, alg), (n, &i), (&args, na))
        }
        _ => n,
    };
    memo.insert(n, res);
    res
}

/// Memoization table for [`spec_node`] keyed by `(node_id, active_branch_assumption)`.
type SpecMemo = BTreeMap<(Id, Option<GuardKey>), Id>;

// TRLC-LINKS: REQ-TC-958
/// Returns `Some(true)`/`Some(false)` when select condition `c2` is already determined by a
/// constant or `env`.
fn known_select_arm(dag: &Dag, c2: Id, env: &SpecEnv) -> Option<bool> {
    match dag.const_of(c2) {
        Some(1) => return Some(true),
        Some(0) => return Some(false),
        _ => {}
    }
    let kt = norm_cond(dag, c2, true);
    if env.is_true(kt) {
        Some(true)
    } else if env.is_false(kt) {
        Some(false)
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-958
/// Specializes the true/false arms `(t, e)` of a `Select`, assuming `kt`/`kt.neg()` when
/// `env.assume` is unset.
fn spec_select_arms(
    (dag, alg, memo): (&mut Dag, AlgProofs, &mut SpecMemo),
    (kt, t, e): (GuardKey, Id, Id),
    env: &SpecEnv,
) -> (Id, Id) {
    let t0 = spec_node((dag, alg, memo), t, env);
    let e0 = spec_node((dag, alg, memo), e, env);
    if env.assume.is_some() {
        return (t0, e0);
    }
    let env_t = SpecEnv {
        false_guards: env.false_guards.clone(),
        replace: env.replace.clone(),
        assume: Some(kt),
    };
    let env_e = SpecEnv {
        false_guards: env.false_guards.clone(),
        replace: env.replace.clone(),
        assume: Some(kt.neg()),
    };
    (
        spec_node((dag, alg, memo), t0, &env_t),
        spec_node((dag, alg, memo), e0, &env_e),
    )
}

// TRLC-LINKS: REQ-TC-958
/// Specializes a `Select` node under `env` and `alg`.
fn spec_select(
    (dag, alg, memo): (&mut Dag, AlgProofs, &mut SpecMemo),
    (n, i, args): (Id, &Inst, [Id; 3]),
    env: &SpecEnv,
) -> Id {
    let [c, t, e] = args;
    let c2 = spec_node((dag, alg, memo), c, env);
    if let Some(take_true) = known_select_arm(dag, c2, env) {
        let arm = if take_true { t } else { e };
        return spec_node((dag, alg, memo), arm, env);
    }
    let kt = norm_cond(dag, c2, true);
    let (t2, e2) = spec_select_arms((dag, alg, memo), (kt, t, e), env);
    if t2 == e2 {
        t2
    } else if (c2, t2, e2) == (c, t, e) {
        n
    } else {
        dag.op(i, vec![c2, t2, e2])
    }
}

// TRLC-LINKS: REQ-TC-958
/// Specializes a `Node::Op` node under `env` and proved algebraic zero rules `alg`.
fn spec_op(
    (dag, alg, memo): (&mut Dag, AlgProofs, &mut SpecMemo),
    (n, i, args): (Id, &Inst, &[Id]),
    env: &SpecEnv,
) -> Id {
    if i.op == Opcode::Select && args.len() == 3 {
        return spec_select((dag, alg, memo), (n, i, [args[0], args[1], args[2]]), env);
    }
    let na: Vec<Id> = args
        .iter()
        .map(|&a| spec_node((dag, alg, memo), a, env))
        .collect();
    let ty = dag.ty(n);
    if let Some(f) = fold_const_op((dag, n), (i, &na)) {
        return f;
    }
    if let Some(a) = apply_alg(dag, alg, (ty, i, &na)) {
        return a;
    }
    if na == args {
        n
    } else {
        dag.op(i, na)
    }
}

// TRLC-LINKS: REQ-TC-958
/// Specializes DAG node `n` under `env` and proved algebraic zero rules `alg`.
fn spec_node((dag, alg, memo): (&mut Dag, AlgProofs, &mut SpecMemo), n: Id, env: &SpecEnv) -> Id {
    if let Some(&r) = memo.get(&(n, env.assume)) {
        return r;
    }
    if let Some(&r) = env.replace.get(&n) {
        let r = env.replace.get(&r).copied().unwrap_or(r);
        memo.insert((n, env.assume), r);
        return r;
    }
    let is_int = matches!(dag.ty(n), Type::I1 | Type::I32 | Type::U32);
    if is_int && env.is_false(GuardKey::Nz(n)) {
        let z = dag.konst(dag.ty(n), 0);
        memo.insert((n, env.assume), z);
        return z;
    }
    let res = match dag.node(n).clone() {
        Node::Op(i, args) => spec_op((dag, alg, memo), (n, &i, &args), env),
        _ => n,
    };
    memo.insert((n, env.assume), res);
    res
}

/// Collected change atoms and index tables built by [`collect_atoms`].
struct CollectedAtoms {
    atoms: Vec<ChangeAtom>,
    group_bit: BTreeMap<(usize, usize), u32>,
    guard_bit: BTreeMap<GuardKey, u32>,
    group_origs: Vec<Vec<(Key, Id)>>,
}

// TRLC-LINKS: REQ-TC-958
/// Collects tracked guarded-group change atoms from `wp` (up to `MAX_ATOMS`), leaving hot
/// unconditional blocks (`B0`) completely free of guard-sampling overhead.
fn collect_atoms(wp: &WholePlan) -> CollectedAtoms {
    let mut atoms = Vec::new();
    let mut group_bit = BTreeMap::new();
    let mut guard_bit = BTreeMap::new();
    let mut group_origs = Vec::new();
    let groups = wp
        .stages
        .iter()
        .enumerate()
        .flat_map(|(s, sg)| sg.iter().enumerate().map(move |(gi, g)| (s, gi, g)));
    for (s, gi, g) in groups.take(MAX_ATOMS) {
        let bit = 1u32 << atoms.len();
        atoms.push(ChangeAtom::Group(s, gi));
        group_bit.insert((s, gi), bit);
        guard_bit.entry(g.guard).or_insert(bit);
        group_origs.push(g.words.iter().map(|w| (w.key.clone(), w.orig)).collect());
    }
    CollectedAtoms {
        atoms,
        group_bit,
        guard_bit,
        group_origs,
    }
}

impl SlicePlan {
    // TRLC-LINKS: REQ-TC-958, REQ-TC-980
    /// Builds the static change analysis and mode-off plan for `(cx, wp)`.
    pub(super) fn build(cx: &Cx, wp: &WholePlan) -> Self {
        let alg = AlgProofs::check();
        let shadow_map = shadow_map_of(cx.plan);
        let c = collect_atoms(wp);
        let mut plan = Self {
            dag: wp.dag.clone(),
            alg,
            wp_next: wp.next.clone(),
            shadow_map,
            atoms: c.atoms,
            group_bit: c.group_bit,
            guard_bit: c.guard_bit,
            group_origs: c.group_origs,
            word_change: BTreeMap::new(),
            mode_off: None,
        };
        plan.classify_words(cx);
        plan.mode_off = plan.build_mode_off(cx);
        plan
    }

    // TRLC-LINKS: REQ-TC-958, REQ-TC-980
    /// Returns the mode DNF of a non-Rule-1 non-noop single-case guarded test coefficient.
    fn non_rule1_guarded_dnf<'a>(&self, dag: &Dag, coef: &'a table::Coef) -> Option<&'a ModeDnf> {
        if coef.cases.len() != 1 || self.coef_rule1_mask(dag, coef).is_some() {
            return None;
        }
        let (dnf, src) = &coef.cases[0];
        if dnf.is_empty() || dnf.iter().any(|c| c.is_empty()) {
            return None;
        }
        if matches!(src, table::Src::Bits(b) if *b == coef.off) {
            return None;
        }
        Some(dnf)
    }

    // TRLC-LINKS: REQ-TC-958, REQ-TC-980
    /// Returns the home key of `n` when it is a guarded integer `Prev` mode-word candidate.
    fn mode_word_of_lit(&self, cx: &Cx, n: Id) -> Option<Key> {
        let Node::Prev(k) = cx.plan.dag.node(n) else {
            return None;
        };
        let home = self.shadow_map.get(k).unwrap_or(k);
        let is_int = matches!(cx.plan.dag.ty(n), Type::I32 | Type::U32 | Type::I1);
        let guarded = !hot_or_lazy_changed(cx.plan, home) && self.word_guard_mask(home).is_some();
        (is_int && guarded).then(|| home.clone())
    }

    // TRLC-LINKS: REQ-TC-958, REQ-TC-980
    /// Collects positive guarded mode-word literals from one test coefficient into `out`.
    fn collect_coef_mode_words(&self, cx: &Cx, coef: &table::Coef, out: &mut BTreeSet<Key>) {
        let Some(dnf) = self.non_rule1_guarded_dnf(&cx.plan.dag, coef) else {
            return;
        };
        for &(n, pos) in dnf.iter().flatten() {
            if let Some(k) = pos.then(|| self.mode_word_of_lit(cx, n)).flatten() {
                out.insert(k);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-958, REQ-TC-980
    /// Collects candidate integer level-mode words from `cx.plan`: positive mode literals of
    /// non-Rule-1 single-case guarded test coefficients whose words are guarded-group words.
    fn candidate_mode_words(&self, cx: &Cx) -> BTreeSet<Key> {
        let mut out = BTreeSet::new();
        for coef in cx.plan.tests.iter().flat_map(|t| &t.coefs) {
            self.collect_coef_mode_words(cx, coef, &mut out);
        }
        out
    }

    // TRLC-LINKS: REQ-TC-981
    /// Canonicalizes `n` in `self.dag` using ledger-proved algebraic laws.
    fn canon(&mut self, n: Id) -> Id {
        let mut memo = BTreeMap::new();
        canon_node((&mut self.dag, self.alg), n, &mut memo)
    }

    // TRLC-LINKS: REQ-TC-981
    /// Specializes `n` under `env`, canonicalizes via proved algebraic identities, and
    /// re-specializes if canonicalization exposed a matching nested select.
    fn norm_spec(&mut self, n: Id, env: &SpecEnv) -> Id {
        let a = self.specialize(n, env);
        let b = self.canon(a);
        if b == a {
            return b;
        }
        let c = self.specialize(b, env);
        self.canon(c)
    }

    // TRLC-LINKS: REQ-TC-958
    /// Event-mask bit assigned to guarded group `(stage, group_idx)`.
    pub(super) fn group_bit(&self, stage: usize, gi: usize) -> Option<u32> {
        self.group_bit.get(&(stage, gi)).copied()
    }

    // TRLC-LINKS: REQ-TC-958
    /// Re-interns node `n` of `plan_dag` into `self.dag`, remapping shadow reads to home words.
    pub(super) fn reintern_plan(&mut self, plan_dag: &Dag, n: Id) -> Id {
        let mut memo = BTreeMap::new();
        self.reintern_rec(plan_dag, n, &mut memo)
    }

    // TRLC-LINKS: REQ-TC-958
    fn reintern_rec(&mut self, plan_dag: &Dag, n: Id, memo: &mut BTreeMap<Id, Id>) -> Id {
        if let Some(&r) = memo.get(&n) {
            return r;
        }
        let ty = plan_dag.ty(n);
        let res = match plan_dag.node(n).clone() {
            Node::Leaf(v) => self.dag.leaf(v, ty),
            Node::Prev(k) => {
                let home = self.shadow_map.get(&k).cloned().unwrap_or(k);
                self.dag.prev(&home, ty)
            }
            Node::Word(ix) => self.dag.word(ix, ty),
            Node::Op(i, args) => {
                let na: Vec<Id> = args
                    .iter()
                    .map(|&a| self.reintern_rec(plan_dag, a, memo))
                    .collect();
                self.dag.op(&i, na)
            }
        };
        memo.insert(n, res);
        res
    }

    // TRLC-LINKS: REQ-TC-981
    /// Substitutes every `Prev(k)` in `n` (within `self.dag`) with `self.wp_next[k]`,
    /// translating a post-iteration (`S_next`) refill expression into `wp.dag`'s `S_prev`
    /// frame.
    fn subst_next(&mut self, n: Id) -> Id {
        let mut memo = BTreeMap::new();
        self.subst_next_rec(n, &mut memo)
    }

    // TRLC-LINKS: REQ-TC-981
    fn subst_next_rec(&mut self, n: Id, memo: &mut BTreeMap<Id, Id>) -> Id {
        if let Some(&r) = memo.get(&n) {
            return r;
        }
        let res = match self.dag.node(n).clone() {
            Node::Prev(k) => {
                let home = self.shadow_map.get(&k).unwrap_or(&k);
                self.wp_next.get(home).copied().unwrap_or(n)
            }
            Node::Op(i, args) => {
                let na: Vec<Id> = args.iter().map(|&a| self.subst_next_rec(a, memo)).collect();
                if na == args {
                    n
                } else {
                    self.dag.op(&i, na)
                }
            }
            _ => n,
        };
        memo.insert(n, res);
        res
    }

    // TRLC-LINKS: REQ-TC-958
    /// Adds false-guard and `orig -> Prev` replacements for tracked atom `idx` to `env`.
    fn add_false_atom(&mut self, idx: usize, env: &mut SpecEnv) {
        let ChangeAtom::Group(_, _) = self.atoms[idx];
        for (k, orig) in &self.group_origs[idx] {
            let p = self.dag.prev(k, self.dag.ty(*orig));
            env.replace.insert(*orig, p);
        }
        if let Some((&gk, _)) = self.guard_bit.iter().find(|(_, &b)| b == (1u32 << idx)) {
            env.false_guards.insert(gk);
        }
    }

    // TRLC-LINKS: REQ-TC-958
    /// Builds a [`SpecEnv`] assuming every atom bit in `mask` is FALSE.
    fn env_for_mask(&mut self, mask: u32) -> SpecEnv {
        let mut env = SpecEnv::default();
        for idx in 0..self.atoms.len() {
            if mask & (1u32 << idx) != 0 {
                self.add_false_atom(idx, &mut env);
            }
        }
        env
    }

    // TRLC-LINKS: REQ-TC-958
    /// Specializes `n` under `env` inside `self.dag`.
    fn specialize(&mut self, n: Id, env: &SpecEnv) -> Id {
        let mut memo = BTreeMap::new();
        spec_node((&mut self.dag, self.alg, &mut memo), n, env)
    }

    // TRLC-LINKS: REQ-TC-958
    /// Collects all atom bits whose guard node or group `orig` appears in `n`'s cone.
    fn relevant_atoms(&self, n: Id) -> u32 {
        let cone: BTreeSet<Id> = self.dag.cone(&[n]).into_iter().collect();
        let guard_mask = self
            .guard_bit
            .iter()
            .filter(|(gk, _)| cone.contains(&gk.node()))
            .fold(0u32, |m, (_, &bit)| m | bit);
        self.group_origs
            .iter()
            .enumerate()
            .filter(|(_, origs)| origs.iter().any(|(_, orig)| cone.contains(orig)))
            .fold(guard_mask, |m, (idx, _)| m | (1u32 << idx))
    }

    // TRLC-LINKS: REQ-TC-958
    /// Greedily shrinks `mask` while predicate `holds(self, m)` remains true.
    fn shrink_mask(&mut self, mut mask: u32, mut holds: impl FnMut(&mut Self, u32) -> bool) -> u32 {
        for idx in 0..self.atoms.len() {
            let bit = 1u32 << idx;
            if mask & bit != 0 && holds(self, mask & !bit) {
                mask &= !bit;
            }
        }
        mask
    }

    // TRLC-LINKS: REQ-TC-958
    /// Classifies every non-shadow instance word in `cx.lf.word_ty` by the minimal change
    /// guard mask under which `wp_next[k] == Prev(k)` is proved.
    fn classify_words(&mut self, cx: &Cx) {
        let keys: Vec<(Key, Type)> = cx
            .lf
            .word_ty
            .iter()
            .filter(|(k, _)| !self.shadow_map.contains_key(*k))
            .map(|(k, &ty)| (k.clone(), ty))
            .collect();
        for (k, ty) in keys {
            if hot_or_lazy_changed(cx.plan, &k) {
                self.word_change.insert(k, None);
                continue;
            }
            let Some(&rhs) = self.wp_next.get(&k) else {
                self.word_change.insert(k, Some(0));
                continue;
            };
            let prev = self.dag.prev(&k, ty);
            if rhs == prev {
                self.word_change.insert(k, Some(0));
                continue;
            }
            let cand = self.relevant_atoms(rhs);
            let holds = |this: &mut Self, m: u32| {
                let env = this.env_for_mask(m);
                this.specialize(rhs, &env) == prev
            };
            if holds(self, cand) {
                let min_mask = self.shrink_mask(cand, holds);
                self.word_change.insert(k, Some(min_mask));
            } else {
                self.word_change.insert(k, None);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-959
    /// Proves a minimal guard mask `m` under which stepping counter `key` advances by `+1`
    /// (`wp_next[key] == Add(Prev(key), 1)` or `Add(1, Prev(key))`).
    pub(super) fn prove_counter_step_mask(&mut self, key: &Key) -> Option<u32> {
        let home = self.shadow_map.get(key).unwrap_or(key).clone();
        let rhs = *self.wp_next.get(&home)?;
        let prev = self.dag.prev(&home, Type::I32);
        let one = self.dag.konst(Type::I32, 1);
        let is_step = |dag: &Dag, id: Id| match dag.args_of(id, Opcode::Add) {
            Some([a, b]) => (*a, *b) == (prev, one) || (*a, *b) == (one, prev),
            _ => false,
        };
        let cand = self.relevant_atoms(rhs);
        let holds = |this: &mut Self, m: u32| {
            let env = this.env_for_mask(m);
            let s = this.specialize(rhs, &env);
            is_step(&this.dag, s)
        };
        holds(self, cand).then(|| self.shrink_mask(cand, holds))
    }

    // TRLC-LINKS: REQ-TC-958
    /// Proved Rule-1 change mask for instance word `key` (`Some(0)` if read-only, `Some(m)`
    /// if guarded by `event_mask & m`, `None` if always changing).
    pub(super) fn word_guard_mask(&self, key: &Key) -> Option<u32> {
        let home = self.shadow_map.get(key).unwrap_or(key);
        // A word the classification did not see may change on any fire.
        self.word_change.get(home).copied().flatten()
    }

    // TRLC-LINKS: REQ-TC-958
    /// Proved Rule-1 change mask for `plan_dag` node `n`: `Some(OR_k mask(k))` iff every
    /// `Prev(k)` leaf in `n`'s cone is statically guarded.
    pub(super) fn plan_node_rule1_mask(&self, plan_dag: &Dag, n: Id) -> Option<u32> {
        let mut mask = 0u32;
        for id in plan_dag.cone(&[n]) {
            if let Node::Prev(k) = plan_dag.node(id) {
                mask |= self.word_guard_mask(k)?;
            }
        }
        Some(mask)
    }

    // TRLC-LINKS: REQ-TC-958
    /// Proved Rule-1 change mask for a `ModeDnf` condition in `plan_dag`.
    pub(super) fn dnf_rule1_mask(&self, plan_dag: &Dag, d: &ModeDnf) -> Option<u32> {
        let mut mask = 0u32;
        for conj in d {
            for &(n, _) in conj {
                mask |= self.plan_node_rule1_mask(plan_dag, n)?;
            }
        }
        Some(mask)
    }

    // TRLC-LINKS: REQ-TC-958
    /// Proved Rule-1 change mask for coefficient word `coef` across all case conditions and
    /// value nodes.
    pub(super) fn coef_rule1_mask(&self, plan_dag: &Dag, coef: &table::Coef) -> Option<u32> {
        let mut mask = 0u32;
        for (dnf, src) in &coef.cases {
            mask |= self.dnf_rule1_mask(plan_dag, dnf)?;
            if let table::Src::Node(n) = *src {
                mask |= self.plan_node_rule1_mask(plan_dag, n)?;
            }
        }
        Some(mask)
    }

    // TRLC-LINKS: REQ-TC-980
    /// Builds a [`SpecEnv`] setting every mode word in `modes` to constant `0` and every
    /// atom in `mode_change_mask` to FALSE.
    fn mode_zero_env(&mut self, modes: &[Key], mode_change_mask: u32, cx: &Cx) -> SpecEnv {
        let mut env = self.env_for_mask(mode_change_mask);
        for m in modes {
            let ty = cx.lf.word_ty[m];
            let p = self.dag.prev(m, ty);
            let z = self.dag.konst(ty, 0);
            env.replace.insert(p, z);
        }
        env
    }

    // TRLC-LINKS: REQ-TC-980
    /// Builds a [`SpecEnv`] setting every post-iteration mode word (`wp_next[m]`, or `Prev(m)`
    /// if unwritten) to constant `0`.
    fn mode_post_zero_env(&mut self, modes: &[Key], cx: &Cx) -> SpecEnv {
        let mut env = SpecEnv::default();
        for m in modes {
            let ty = cx.lf.word_ty[m];
            let z = self.dag.konst(ty, 0);
            if let Some(&wn) = self.wp_next.get(m) {
                env.replace.insert(wn, z);
            } else {
                let p = self.dag.prev(m, ty);
                env.replace.insert(p, z);
            }
        }
        env
    }

    // TRLC-LINKS: REQ-TC-980
    /// Builds a [`SpecEnv`] setting every mode word in `modes` to constant `0` both before
    /// (`Prev(m)`) and after (`wp_next[m]`) the iteration.
    fn mode_zero_both_env(&mut self, modes: &[Key], cx: &Cx) -> SpecEnv {
        let mut env = self.mode_post_zero_env(modes, cx);
        for m in modes {
            let ty = cx.lf.word_ty[m];
            let p = self.dag.prev(m, ty);
            let z = self.dag.konst(ty, 0);
            env.replace.insert(p, z);
        }
        env
    }

    // TRLC-LINKS: REQ-TC-980
    /// Whether lazy latch `lk` (with edge expression `edge_in` and previous node `prev_lk`)
    /// evaluates to `prev_lk` on both edge and next-state equations under `env`.
    fn latch_unchanged_in(
        &mut self,
        (lk, edge_in, prev_lk): (&Key, Id, Id),
        env: &SpecEnv,
    ) -> bool {
        let edge_off = self.specialize(edge_in, env);
        let next_off = self
            .wp_next
            .get(lk)
            .copied()
            .map_or(prev_lk, |wn| self.specialize(wn, env));
        edge_off == prev_lk && next_off == prev_lk
    }

    // TRLC-LINKS: REQ-TC-980
    /// Extracts the unconditional edge DAG node for lazy latch `word_id` from `all_coefs`.
    fn latch_edge_node(dag: &Dag, all_coefs: &[(&table::Coef, Type)], word_id: Id) -> Option<Id> {
        let Node::Word(ix) = *dag.node(word_id) else {
            return None;
        };
        let &(coef, _) = all_coefs.get(ix as usize)?;
        match super::fill::always_src(coef)? {
            table::Src::Node(edge_n) => Some(edge_n),
            table::Src::Bits(_) => None,
        }
    }

    // TRLC-LINKS: REQ-TC-980
    /// Classifies lazy latches invariant under `env` (`unchanged_latches`) and under
    /// `both_env` (`always_zero_latches`).
    fn collect_mode_off_latches(
        &mut self,
        cx: &Cx,
        (env, both_env): (&SpecEnv, &SpecEnv),
    ) -> (BTreeSet<Key>, BTreeSet<Key>) {
        let all_coefs: Vec<(&table::Coef, Type)> = cx.plan.coefs().collect();
        let mut unchanged = BTreeSet::new();
        let mut always_zero = BTreeSet::new();
        for (lk, word_id) in &cx.plan.lazy_latches {
            let Some(edge_n) = Self::latch_edge_node(&cx.plan.dag, &all_coefs, *word_id) else {
                continue;
            };
            let edge_in = self.reintern_plan(&cx.plan.dag, edge_n);
            let prev_lk = self.dag.prev(lk, cx.lf.word_ty[lk]);
            if self.latch_unchanged_in((lk, edge_in, prev_lk), env) {
                unchanged.insert(lk.clone());
            }
            if self.latch_unchanged_in((lk, edge_in, prev_lk), both_env) {
                always_zero.insert(lk.clone());
            }
        }
        (unchanged, always_zero)
    }

    // TRLC-LINKS: REQ-TC-980
    /// Discovers the proved mode-off set and lazy latches invariant when all mode words are 0.
    fn build_mode_off(&mut self, cx: &Cx) -> Option<ModeOffPlan> {
        let cands = self.candidate_mode_words(cx);
        let mut mode_words = Vec::new();
        let mut mode_change_mask = 0u32;
        for m in cands {
            if let Some(bit_mask) = self.word_guard_mask(&m) {
                mode_words.push(m);
                mode_change_mask |= bit_mask;
            }
        }
        if mode_words.is_empty() {
            return None;
        }
        let env = self.mode_zero_env(&mode_words, mode_change_mask, cx);
        let both_env = self.mode_zero_both_env(&mode_words, cx);
        let (unchanged_latches, always_zero_latches) =
            self.collect_mode_off_latches(cx, (&env, &both_env));
        Some(ModeOffPlan {
            mode_words,
            mode_change_mask,
            unchanged_latches,
            always_zero_latches,
        })
    }

    // TRLC-LINKS: REQ-TC-980
    /// Whether `plan_dag` node `n` is statically proved unchanged from `S_0` whenever all
    /// `mode_off.mode_words` are `0` and `(event_mask & total_mask) == 0`. Also returns
    /// `zero_stay_mask` (the non-mode guard bits needed when all `mode_words` are 0 both
    /// before and after the fire, e.g. proved via disjoint off-sentinels).
    pub(super) fn plan_node_mode_off_mask(&mut self, cx: &Cx, n: Id) -> Option<(u32, Option<u32>)> {
        let mo = self.mode_off.as_ref()?;
        let mode_words = mo.mode_words.clone();
        let base_mask = mo.mode_change_mask;
        let unchanged_latches = mo.unchanged_latches.clone();
        let always_zero_latches = mo.always_zero_latches.clone();
        let env = self.mode_zero_env(&mode_words, 0, cx);
        let in_dag = self.reintern_plan(&cx.plan.dag, n);
        let spec = self.specialize(in_dag, &env);
        let mut mask = base_mask;
        let mut zero_stay: Option<u32> = Some(0);
        for id in self.dag.cone(&[spec]) {
            let Node::Prev(k) = self.dag.node(id) else {
                continue;
            };
            if !unchanged_latches.contains(k) {
                mask |= self.word_guard_mask(k)?;
            }
            if !always_zero_latches.contains(k) {
                zero_stay = zero_stay.and_then(|z| self.word_guard_mask(k).map(|m| z | m));
            }
        }
        Some((mask, zero_stay))
    }

    // TRLC-LINKS: REQ-TC-980
    /// Whether `ModeDnf` `d` is guaranteed false whenever all `mode_off.mode_words` are `0`.
    pub(super) fn dnf_is_false_when_modes_off(&self, plan_dag: &Dag, d: &ModeDnf) -> bool {
        let Some(mo) = &self.mode_off else {
            return false;
        };
        if d.is_empty() {
            return true;
        }
        d.iter().all(|conj| {
            conj.iter().any(|&(n, pos)| {
                pos && matches!(plan_dag.node(n), Node::Prev(k) if {
                    let home = self.shadow_map.get(k).unwrap_or(k);
                    mo.mode_words.contains(home)
                })
            })
        })
    }

    // TRLC-LINKS: REQ-TC-981
    /// Bitmask of all tracked `Group` atoms (used as the candidate mask for cross-stage reuse).
    fn all_group_mask(&self) -> u32 {
        self.group_bit.values().copied().fold(0u32, |a, b| a | b)
    }

    // TRLC-LINKS: REQ-TC-981
    /// Matches one post-iteration `Or` term `pt_post` against `rec_terms`, returning the
    /// matched SSA value and minimal group-guard `diff_mask`.
    fn match_one_or_term(
        &mut self,
        (pt_post, all_groups): (Id, u32),
        rec_terms: &[(Id, Value)],
    ) -> Option<(Value, u32)> {
        for &(rec_tid, rec_val) in rec_terms {
            let cand = (self.relevant_atoms(pt_post) | self.relevant_atoms(rec_tid)) & all_groups;
            let holds = |this: &mut Self, m: u32| {
                let env = this.env_for_mask(m);
                this.norm_spec(pt_post, &env) == this.norm_spec(rec_tid, &env)
            };
            if holds(self, cand) {
                return Some((rec_val, self.shrink_mask(cand, holds)));
            }
        }
        None
    }

    // TRLC-LINKS: REQ-TC-981
    /// Attempts to match every term of `(plan_terms, post_terms)` against one [`RecordedOr`].
    fn match_recorded_or(
        &mut self,
        (plan_terms, post_terms): (&[Id], &[Id]),
        (rec, all_groups): (&RecordedOr, u32),
    ) -> Option<OrReusePlan> {
        if rec.terms.len() != plan_terms.len() {
            return None;
        }
        let mut matched = Vec::with_capacity(plan_terms.len());
        let mut all_mask = 0u32;
        for (&pt_plan, &pt_post) in plan_terms.iter().zip(post_terms) {
            let (reused_val, diff_mask) =
                self.match_one_or_term((pt_post, all_groups), &rec.terms)?;
            all_mask |= diff_mask;
            matched.push(OrReuseTerm {
                plan_term_id: pt_plan,
                reused_val,
                diff_mask,
            });
        }
        Some(OrReusePlan {
            all_diff_mask: all_mask,
            root_val: rec.res_val,
            terms: matched,
        })
    }

    // TRLC-LINKS: REQ-TC-981
    /// Matches refill `Or` chain `plan_or_root` (in `cx.plan.dag`) against `recorded_ors`
    /// from `exact_whole_fast`, proving per-term bit-identity under minimal group-guard masks.
    pub(super) fn match_or_reuse(
        &mut self,
        cx: &Cx,
        plan_or_root: Id,
        recorded_ors: &[RecordedOr],
    ) -> Option<OrReusePlan> {
        let plan_terms = collect_or_terms(&cx.plan.dag, plan_or_root);
        if plan_terms.len() < 2 {
            return None;
        }
        let post_terms: Vec<Id> = plan_terms
            .iter()
            .map(|&t| {
                let r = self.reintern_plan(&cx.plan.dag, t);
                self.subst_next(r)
            })
            .collect();
        let all_groups = self.all_group_mask();
        recorded_ors
            .iter()
            .find_map(|rec| self.match_recorded_or((&plan_terms, &post_terms), (rec, all_groups)))
    }

    // TRLC-LINKS: REQ-TC-981
    /// Candidate group-guard masks to probe for cross-stage node reuse (earlier stages first,
    /// then all tracked groups).
    fn reuse_candidate_masks(&self) -> Vec<u32> {
        let max_s = self.group_bit.keys().map(|&(s, _)| s).max().unwrap_or(0);
        let earlier: u32 = self
            .group_bit
            .iter()
            .filter(|&(&(s, _), _)| s < max_s)
            .map(|(_, &b)| b)
            .fold(0u32, |a, b| a | b);
        let all = self.all_group_mask();
        if earlier != 0 && earlier != all {
            vec![earlier, all]
        } else {
            vec![all]
        }
    }

    // TRLC-LINKS: REQ-TC-981
    /// Shrinks `cand_groups` for a proved match `wp_id == post` and checks mode-off equivalence.
    fn finalize_node_reuse(
        &mut self,
        (post, wp_id, cand_groups): (Id, Id, u32),
        mode_off: Option<(&SpecEnv, Id)>,
    ) -> (u32, bool) {
        let min_m = self.shrink_mask(cand_groups, |this, m| {
            let e = this.env_for_mask(m);
            this.norm_spec(post, &e) == this.norm_spec(wp_id, &e)
        });
        let mo_ok = mode_off.is_some_and(|(ze, pmo)| self.norm_spec(wp_id, ze) == pmo);
        (min_m, mo_ok)
    }

    // TRLC-LINKS: REQ-TC-981
    /// Searches `vals` for a matching SSA value under `env` and returns a [`NodeReuse::Val`].
    fn find_val_reuse(
        &mut self,
        probe: &ReuseProbe<'_>,
        (env, spec_post): (&SpecEnv, Id),
        vals: &BTreeMap<Id, Value>,
    ) -> Option<NodeReuse> {
        for (&wp_id, &val) in vals {
            if self.dag.ty(wp_id) != probe.ty || self.norm_spec(wp_id, env) != spec_post {
                continue;
            }
            let (min_m, mo_ok) =
                self.finalize_node_reuse((probe.post, wp_id, probe.cand_groups), probe.mode_off);
            return Some(NodeReuse::Val(min_m, mo_ok, val));
        }
        None
    }

    // TRLC-LINKS: REQ-TC-981
    /// Searches `stored` for a matching post-iteration stored word under `env` and returns a
    /// [`NodeReuse::StoredWord`].
    fn find_stored_reuse(
        &mut self,
        probe: &ReuseProbe<'_>,
        (env, spec_post): (&SpecEnv, Id),
        stored: &BTreeMap<Id, Key>,
    ) -> Option<NodeReuse> {
        for (&wp_id, key) in stored {
            if self.dag.ty(wp_id) != probe.ty || self.norm_spec(wp_id, env) != spec_post {
                continue;
            }
            let (min_m, mo_ok) =
                self.finalize_node_reuse((probe.post, wp_id, probe.cand_groups), probe.mode_off);
            return Some(NodeReuse::StoredWord(min_m, mo_ok, key.clone()));
        }
        None
    }

    // TRLC-LINKS: REQ-TC-981
    /// Matches a refill plain-coefficient node `plan_node` (in `cx.plan.dag`) against an
    /// already-emitted `stage_end_vals` SSA value or post-iteration `stored_word` when all
    /// bits in `reuse_mask` are clear.
    pub(super) fn match_node_reuse(
        &mut self,
        cx: &Cx,
        plan_node: Id,
        (stage_end_vals, stored_word): (&BTreeMap<Id, Value>, &BTreeMap<Id, Key>),
    ) -> Option<NodeReuse> {
        let in_dag = self.reintern_plan(&cx.plan.dag, plan_node);
        let post = self.subst_next(in_dag);
        let ty = self.dag.ty(post);
        let masks = self.reuse_candidate_masks();
        let mode_zenv = self
            .mode_off
            .as_ref()
            .map(|mo| mo.mode_words.clone())
            .map(|mw| self.mode_post_zero_env(&mw, cx));
        let post_mode_off = mode_zenv.as_ref().map(|ze| self.norm_spec(post, ze));
        let mode_off = mode_zenv.as_ref().zip(post_mode_off);
        for cand_groups in masks {
            let env = self.env_for_mask(cand_groups);
            let spec_post = self.norm_spec(post, &env);
            let probe = ReuseProbe {
                post,
                ty,
                cand_groups,
                mode_off,
            };
            if let Some(found) = self
                .find_val_reuse(&probe, (&env, spec_post), stage_end_vals)
                .or_else(|| self.find_stored_reuse(&probe, (&env, spec_post), stored_word))
            {
                return Some(found);
            }
        }
        None
    }
}

/// Shared query parameters while probing cross-stage node reuse under one group mask.
struct ReuseProbe<'a> {
    post: Id,
    ty: Type,
    cand_groups: u32,
    mode_off: Option<(&'a SpecEnv, Id)>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clock::deadline::{edge_steps, CmpKind};
    use crate::clock::table::{ModeConj, ModeDnf};
    use crate::opt::Root;

    // TRLC-LINKS: REQ-TC-958, REQ-TC-981
    /// All-proved [`AlgProofs`] fixture for unit tests.
    fn all_alg_proved() -> AlgProofs {
        AlgProofs {
            zero_id: [true; 4],
            zero_absorb: [true; 2],
            one_mul: true,
            comm: [true; 5],
            assoc_or: true,
            select_comm: [true; 2],
        }
    }

    // TRLC-LINKS: REQ-TC-981
    /// Asserts swapped nested zero-selects and commuted `Mul` canonicalize identically.
    fn assert_canon_swapped_selects(dag: &mut Dag, alg: AlgProofs) {
        let z0 = dag.konst(Type::I32, 0);
        let g_a = dag.leaf(Value(10), Type::I1);
        let g_b = dag.leaf(Value(11), Type::I1);
        let m_x = dag.leaf(Value(12), Type::I32);
        let m_y = dag.leaf(Value(13), Type::I32);
        let xy = dag.plain((Opcode::Mul, Type::I32), Imm::None, vec![m_x, m_y]);
        let yx = dag.plain((Opcode::Mul, Type::I32), Imm::None, vec![m_y, m_x]);
        let s1 = dag.plain((Opcode::Select, Type::I32), Imm::None, vec![g_b, xy, z0]);
        let lhs = dag.plain((Opcode::Select, Type::I32), Imm::None, vec![g_a, s1, z0]);
        let s2 = dag.plain((Opcode::Select, Type::I32), Imm::None, vec![g_a, yx, z0]);
        let rhs = dag.plain((Opcode::Select, Type::I32), Imm::None, vec![g_b, s2, z0]);
        let mut cm = BTreeMap::new();
        assert_eq!(
            canon_node((dag, alg), lhs, &mut cm),
            canon_node((dag, alg), rhs, &mut cm),
            "swapped zero-selects and commuted mul must canonicalize identically"
        );
    }

    // TRLC-LINKS: REQ-TC-959
    /// Asserts a `deadline::edge_steps` leaf with a shadow counter in its guess parses.
    fn assert_shadowed_horizon_parses(dag: &mut Dag, inst: Value, (ck, c_shadow): (Key, Key)) {
        let c_prev = dag.prev(&ck, Type::I32);
        let c_sh_prev = dag.prev(&c_shadow, Type::I32);
        let pk: Key = (Root::Val(inst), 236);
        let mk: Key = (Root::Val(inst), 25);
        let p_edge = dag.prev(&pk, Type::F32);
        let m_prev = dag.prev(&mk, Type::I32);
        let f_c = dag.plain((Opcode::Conv, Type::F32), Imm::None, vec![c_sh_prev]);
        let guess = dag.plain(
            (Opcode::Cmp, Type::I1),
            Imm::Cond(Cond::Lt),
            vec![f_c, p_edge],
        );
        let mut on = ModeDnf::new();
        let mut conj = ModeConj::new();
        conj.insert((m_prev, true));
        on.insert(conj);
        let leaf = edge_steps(
            dag,
            (c_prev, p_edge, guess, &on),
            CmpKind {
                counter_left: true,
                cond: Cond::Lt,
            },
        );
        let mut shadow_map = BTreeMap::new();
        shadow_map.insert(c_shadow, ck);
        let parsed = super::super::budget::parse_horizon_leaf_dag(dag, &shadow_map, leaf);
        assert!(
            parsed.is_some(),
            "shadowed horizon leaf must parse: {}",
            dag.show(leaf, 6)
        );
    }

    // TRLC-LINKS: REQ-TC-958, REQ-TC-959
    #[test]
    fn spec_sub_zero_and_horizon_shape() {
        let mut dag = Dag::default();
        let inst = Value(0);
        let wk: Key = (Root::Val(inst), 91);
        let prev_w = dag.prev(&wk, Type::I32);
        let arm = dag.leaf(Value(1), Type::I1);
        let cross = dag.leaf(Value(2), Type::I32);
        let one = dag.konst(Type::I32, 1);
        let sub = dag.plain((Opcode::Sub, Type::I32), Imm::None, vec![prev_w, cross]);
        let next_w = dag.plain((Opcode::Select, Type::I32), Imm::None, vec![arm, one, sub]);
        let mut env = SpecEnv::default();
        env.false_guards.insert(GuardKey::Nz(arm));
        env.false_guards.insert(GuardKey::Nz(cross));
        let alg = all_alg_proved();
        let mut memo = BTreeMap::new();
        assert_eq!(
            spec_node((&mut dag, alg, &mut memo), next_w, &env),
            prev_w,
            "Sub(Prev(w), 0) must collapse to Prev(w)"
        );

        let one_minus = dag.plain((Opcode::Sub, Type::I32), Imm::None, vec![one, cross]);
        let mul_keep = dag.plain((Opcode::Mul, Type::I32), Imm::None, vec![prev_w, one_minus]);
        let next_w_mul = dag.plain(
            (Opcode::Select, Type::I32),
            Imm::None,
            vec![arm, one, mul_keep],
        );
        let mut memo_mul = BTreeMap::new();
        assert_eq!(
            spec_node((&mut dag, alg, &mut memo_mul), next_w_mul, &env),
            prev_w,
            "Mul(Prev(w), 1 - 0) must collapse to Prev(w)"
        );

        let ck: Key = (Root::Val(inst), 99);
        let c_shadow: Key = (Root::Val(inst), 97);
        let c_prev = dag.prev(&ck, Type::I32);
        let c_step = dag.plain((Opcode::Add, Type::I32), Imm::None, vec![c_prev, one]);
        let c_next = dag.plain((Opcode::Mul, Type::I32), Imm::None, vec![one_minus, c_step]);
        let mut memo_c = BTreeMap::new();
        assert_eq!(
            spec_node((&mut dag, alg, &mut memo_c), c_next, &env),
            c_step,
            "Mul(1 - 0, c + 1) must collapse to c + 1"
        );
        assert_canon_swapped_selects(&mut dag, alg);
        assert_shadowed_horizon_parses(&mut dag, inst, (ck, c_shadow));
    }
}
