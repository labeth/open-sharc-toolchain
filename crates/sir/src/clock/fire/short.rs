// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Mode-product and zero-gated `Select` `Or`-chain short-circuiting with two-tier
//! branching (docs/design/clocking.md section 4.21, REQ-TC-953).

use super::super::bind::R;
use super::super::expr::{Dag, Id, Key, Node};
use super::emit::{DagEmitter, EmitCache};
use super::plan::{norm_cond, GuardKey, PromotedEmit};
use super::slice::{OrReusePlan, RecordedOr};
use super::{bpush, guard_to_i1, to_nonzero, walk_until};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// One term of a short-circuitable `Or` chain of mode-gated products or zero-gated selects.
pub(super) struct OrTerm {
    pub(super) id: Id,
    pub(super) mul_op: Opcode,
    pub(super) select_cheap: Vec<GuardKey>,
    pub(super) select_exp: Vec<GuardKey>,
    pub(super) mul_cheap: Vec<Id>,
    pub(super) mul_exp: Vec<Id>,
}

/// Read-only DAG and cache view used by `Or`-chain planning and cost checks.
pub(super) struct OrEnv<'a> {
    pub(super) dag: &'a Dag,
    pub(super) vals: &'a BTreeMap<Id, Value>,
    pub(super) stored: &'a BTreeMap<Id, Key>,
    pub(super) promoted: &'a BTreeMap<Id, PromotedEmit>,
}

impl OrEnv<'_> {
    // TRLC-LINKS: REQ-TC-953
    /// Whether `f` is already available or a single cheap integer/boolean load.
    fn is_cheap(&self, f: Id) -> bool {
        if self.promoted.contains_key(&f) {
            return false;
        }
        if self.vals.contains_key(&f) || self.dag.const_of(f).is_some() {
            return true;
        }
        let int_ty = matches!(self.dag.ty(f), Type::I32 | Type::U32 | Type::I1);
        int_ty && (matches!(self.dag.node(f), Node::Prev(_)) || self.stored.contains_key(&f))
    }

    // TRLC-LINKS: REQ-TC-953
    /// Combined stop set of already-emitted, stored, and promoted nodes.
    fn stop_set(&self) -> BTreeSet<Id> {
        let mut stop: BTreeSet<Id> = self.vals.keys().copied().collect();
        stop.extend(self.stored.keys().copied());
        stop.extend(self.promoted.keys().copied());
        stop
    }
}

/// Outer integer/boolean wrapper around a short-circuitable `Or` chain.
enum OrWrap {
    Unary(Inst, Id),
    CmpZero {
        inst: Inst,
        inner: Id,
        zero_left: bool,
    },
}

// TRLC-LINKS: REQ-TC-953
/// Matches `Cmp(Ne/Eq, x, 0)` on an integer/boolean operand `x`.
fn match_cmp_zero_wrapper(dag: &Dag, i: &Inst, args: &[Id]) -> Option<OrWrap> {
    if i.op != Opcode::Cmp || args.len() != 2 {
        return None;
    }
    if !matches!(i.imm, Imm::Cond(Cond::Ne | Cond::Eq)) {
        return None;
    }
    let z0 = dag.const_of(args[0]) == Some(0);
    if z0 == (dag.const_of(args[1]) == Some(0)) {
        return None;
    }
    let inner = if z0 { args[1] } else { args[0] };
    matches!(dag.ty(inner), Type::I32 | Type::U32 | Type::I1).then(|| OrWrap::CmpZero {
        inst: i.clone(),
        inner,
        zero_left: z0,
    })
}

// TRLC-LINKS: REQ-TC-953
/// Matches one outer `Conv`, `Not`, or `Cmp(Ne/Eq, x, 0)` wrapper around an integer/bool
/// node `n`.
fn match_or_wrapper(dag: &Dag, n: Id) -> Option<OrWrap> {
    let (i, args) = dag.as_op(n)?;
    if i.op == Opcode::Conv && args.len() == 1 {
        let int = matches!(dag.ty(args[0]), Type::I32 | Type::U32 | Type::I1);
        return int.then(|| OrWrap::Unary(i.clone(), args[0]));
    }
    if i.op == Opcode::Not && args.len() == 1 && dag.ty(n) == Type::I1 {
        return Some(OrWrap::Unary(i.clone(), args[0]));
    }
    match_cmp_zero_wrapper(dag, i, args)
}

// TRLC-LINKS: REQ-TC-953
/// Unwraps outer `Conv`, `Cmp(Ne/Eq, x, 0)`, and `Not` nodes around an integer or boolean
/// expression so callers can recognize wrapped `Or` chains.
pub(super) fn unwrap_or_root(dag: &Dag, mut n: Id) -> Id {
    while let Some(w) = match_or_wrapper(dag, n) {
        n = match w {
            OrWrap::Unary(_, inner) | OrWrap::CmpZero { inner, .. } => inner,
        };
    }
    n
}

// TRLC-LINKS: REQ-TC-953
/// Expands one `Or` node or records a distinct leaf term.
fn step_or_term(
    dag: &Dag,
    cur: Id,
    (stack, seen, terms): (&mut Vec<Id>, &mut BTreeSet<Id>, &mut Vec<Id>),
) {
    if let Some([a, b]) = dag.args_of(cur, Opcode::Or) {
        stack.push(*b);
        stack.push(*a);
    } else if seen.insert(cur) {
        terms.push(cur);
    }
}

// TRLC-LINKS: REQ-TC-953
/// Flattens an `Or` tree rooted at `n` into distinct leaf terms in left-to-right order.
pub(super) fn collect_or_terms(dag: &Dag, n: Id) -> Vec<Id> {
    let mut terms = Vec::new();
    let mut stack = vec![n];
    let mut seen = BTreeSet::new();
    while let Some(cur) = stack.pop() {
        step_or_term(dag, cur, (&mut stack, &mut seen, &mut terms));
    }
    terms
}

// TRLC-LINKS: REQ-TC-953
/// Matches a zero-gating `Select(c, x, 0)` or `Select(c, 0, x)` and returns `(guard, inner)`.
fn peel_zero_select(dag: &Dag, cur: Id) -> Option<(GuardKey, Id)> {
    let [c, a, b] = dag.args_of(cur, Opcode::Select)? else {
        return None;
    };
    if dag.const_of(*b) == Some(0) {
        return Some((norm_cond(dag, *c, true), *a));
    }
    (dag.const_of(*a) == Some(0)).then(|| (norm_cond(dag, *c, false), *b))
}

// TRLC-LINKS: REQ-TC-953
/// Splits `cur` when it is a `Mul`/`And` compatible with `mul_op` and type `ty`.
fn split_mul_and(
    dag: &Dag,
    cur: Id,
    (ty, mul_op): (Type, Option<Opcode>),
) -> Option<(Opcode, Id, Id)> {
    let (i, args) = dag.as_op(cur).filter(|(_, a)| a.len() == 2)?;
    let op = match (i.op, mul_op) {
        (Opcode::Mul, None | Some(Opcode::Mul)) if ty != Type::I1 => Opcode::Mul,
        (Opcode::And, None | Some(Opcode::And)) => Opcode::And,
        _ => return None,
    };
    Some((op, args[0], args[1]))
}

/// Mutable accumulator while peeling one [`OrTerm`].
#[derive(Default)]
struct PeelState {
    select_cheap: Vec<GuardKey>,
    select_exp: Vec<GuardKey>,
    factors: Vec<Id>,
    mul_op: Option<Opcode>,
}

impl PeelState {
    // TRLC-LINKS: REQ-TC-953
    /// Records one peeled zero-select guard into `select_cheap` or `select_exp`.
    fn push_select_guard(&mut self, cheap: bool, gk: GuardKey) {
        if cheap {
            self.select_cheap.push(gk);
        } else {
            self.select_exp.push(gk);
        }
    }
}

// TRLC-LINKS: REQ-TC-953
/// Processes one popped node `cur` during [`peel_or_term`].
fn peel_term_step(env: &OrEnv, (cur, ty): (Id, Type), (st, work): (&mut PeelState, &mut Vec<Id>)) {
    if let Some((gk, inner)) = peel_zero_select(env.dag, cur) {
        st.push_select_guard(env.is_cheap(gk.node()), gk);
        work.push(inner);
        return;
    }
    if let Some((op, a, b)) = split_mul_and(env.dag, cur, (ty, st.mul_op)) {
        st.mul_op = Some(op);
        work.push(b);
        work.push(a);
        return;
    }
    st.factors.push(cur);
}

// TRLC-LINKS: REQ-TC-953
/// Peels one `Or` term `t` of type `ty` into cheap/expensive selects and product factors.
fn peel_or_term(env: &OrEnv, t: Id, ty: Type) -> Option<OrTerm> {
    let mut work = vec![t];
    let mut st = PeelState::default();
    while let Some(cur) = work.pop() {
        peel_term_step(env, (cur, ty), (&mut st, &mut work));
    }
    if st.factors.is_empty() || st.factors.iter().any(|f| env.dag.const_of(*f) == Some(0)) {
        return None;
    }
    let mul_op = st.mul_op.unwrap_or(if ty == Type::I1 {
        Opcode::And
    } else {
        Opcode::Mul
    });
    let (mul_cheap, mul_exp): (Vec<Id>, Vec<Id>) =
        st.factors.into_iter().partition(|&f| env.is_cheap(f));
    let has_gate = st
        .select_cheap
        .iter()
        .any(|g| env.dag.const_of(g.node()).is_none())
        || mul_cheap.iter().any(|f| env.dag.const_of(*f).is_none());
    has_gate.then_some(OrTerm {
        id: t,
        mul_op,
        select_cheap: st.select_cheap,
        select_exp: st.select_exp,
        mul_cheap,
        mul_exp,
    })
}

// TRLC-LINKS: REQ-TC-953
/// Expensive root ids of `term` (`mul_exp` plus `select_exp` guard nodes).
fn term_exp_roots(term: &OrTerm) -> Vec<Id> {
    term.mul_exp
        .iter()
        .copied()
        .chain(term.select_exp.iter().map(|g| g.node()))
        .collect()
}

// TRLC-LINKS: REQ-TC-953
/// Tests whether node `n` is an `Or` chain of `>= 2` mode-gated `Mul`/`And`/zero-gated
/// `Select` terms where every term has a non-constant cheap gate and at least two terms
/// carry non-trivial guarded work.
pub(super) fn plan_or_short(env: &OrEnv, n: Id) -> Option<Vec<OrTerm>> {
    let ty = env.dag.ty(n);
    if !matches!(ty, Type::I32 | Type::U32 | Type::I1) {
        return None;
    }
    env.dag.args_of(n, Opcode::Or)?;
    let terms = collect_or_terms(env.dag, n);
    if terms.len() < 2 {
        return None;
    }
    let mut plan = Vec::with_capacity(terms.len());
    let mut exp_terms = 0usize;
    for t in terms {
        let term = peel_or_term(env, t, ty)?;
        let exp_roots = term_exp_roots(&term);
        if !exp_roots.is_empty() && exp_is_nontrivial(env, &exp_roots) {
            exp_terms += 1;
        }
        plan.push(term);
    }
    (exp_terms >= 2).then_some(plan)
}

// TRLC-LINKS: REQ-TC-953
/// Counts `(non_const_ops, has_heavy_op)` over `roots` under `env`, using predicate `is_heavy`.
fn measure_exp(env: &OrEnv, roots: &[Id], is_heavy: impl Fn(Opcode) -> bool) -> (usize, bool) {
    let stop = env.stop_set();
    let (mut ops, mut heavy) = (0usize, false);
    walk_until((env.dag, &stop), roots, |id| {
        if env.promoted.contains_key(&id) {
            ops += 3;
        } else if let Some((i, _)) = env.dag.as_op(id).filter(|_| !stop.contains(&id)) {
            heavy |= is_heavy(i.op);
            ops += usize::from(i.op != Opcode::Const);
        }
    });
    (ops, heavy)
}

// TRLC-LINKS: REQ-TC-953
/// Whether evaluating `exp` requires enough work (a float/conv/cmp/call/div op, a promoted
/// select, or at least two non-constant ops) to justify an outer short-circuit branch.
fn exp_is_nontrivial(env: &OrEnv, exp: &[Id]) -> bool {
    let (ops, heavy) = measure_exp(env, exp, |op| {
        matches!(
            op,
            Opcode::Conv | Opcode::Cmp | Opcode::Div | Opcode::Rem | Opcode::Call
        )
    });
    heavy || ops >= 2
}

// TRLC-LINKS: REQ-TC-953, REQ-TC-981
/// Whether evaluating one `OrTerm`'s unshared expensive cone inside `slow_blk` warrants a
/// per-term branch. Under default fast-fire (`!slice`), requires `Div`/`Rem`/`Call` or at
/// least 12 non-constant ops; under `SIR_CLOCK_SLICE=1` (`slice`), also branches on terms
/// with `Conv`/`Cmp`/promoted selects or at least 4 ops so inactive lanes are skipped.
fn term_is_heavy(env: &OrEnv, term: &OrTerm, slice: bool) -> bool {
    let roots = term_exp_roots(term);
    if slice {
        let (ops, heavy) = measure_exp(env, &roots, |op| {
            matches!(
                op,
                Opcode::Div | Opcode::Rem | Opcode::Call | Opcode::Conv | Opcode::Cmp
            )
        });
        return heavy || ops >= 4;
    }
    let (ops, heavy) = measure_exp(env, &roots, |op| {
        matches!(op, Opcode::Div | Opcode::Rem | Opcode::Call)
    });
    heavy || ops >= 12
}

// TRLC-LINKS: REQ-TC-953
/// Increments `counts` for each unstopped node reachable from `term`'s expensive roots.
fn count_term_exp(
    env: &OrEnv,
    stop: &BTreeSet<Id>,
    (term, counts): (&OrTerm, &mut BTreeMap<Id, usize>),
) {
    let roots = term_exp_roots(term);
    if roots.is_empty() {
        return;
    }
    let mut seen = BTreeSet::new();
    walk_until((env.dag, stop), &roots, |id| {
        if !stop.contains(&id) && seen.insert(id) {
            *counts.entry(id).or_default() += 1;
        }
    });
}

// TRLC-LINKS: REQ-TC-953
/// Unemitted pure non-call nodes shared by at least two terms' expensive cones, in
/// topological id order, for hoisting to the top of the slow block.
fn shared_exp_nodes(env: &OrEnv, plan: &[OrTerm]) -> Vec<Id> {
    let stop = env.stop_set();
    let mut counts: BTreeMap<Id, usize> = BTreeMap::new();
    for term in plan {
        count_term_exp(env, &stop, (term, &mut counts));
    }
    let ok = |(id, c): &(Id, usize)| {
        *c >= 2
            && !matches!(
                env.dag.as_op(*id).map(|(i, _)| i.op),
                Some(Opcode::Call | Opcode::Div | Opcode::Rem | Opcode::Const)
            )
    };
    counts.into_iter().filter(ok).map(|(id, _)| id).collect()
}

// TRLC-LINKS: REQ-TC-953
/// Orders the zero constant `zv` and inner value `iv` for a `Cmp(_, 0)` wrapper.
fn cmp_zero_args(zero_left: bool, zv: Value, iv: Value) -> Vec<Value> {
    if zero_left {
        vec![zv, iv]
    } else {
        vec![iv, zv]
    }
}

/// Block, scalar type, zero constant, and slice flag shared across `Or`-chain emission.
#[derive(Clone, Copy)]
struct OrSpan {
    blk: Block,
    ty: Type,
    zero: Value,
    slice: bool,
}

/// One `OrTerm` paired with its pre-emitted cheap gate values.
struct TermGate<'a> {
    term: &'a OrTerm,
    bv: Option<Value>,
    gi1: Option<Value>,
}

/// Mutable emission cache and optional slice-recording sink for `Or`-chain lowering.
struct OrEmitState<'a> {
    cache: &'a mut EmitCache,
    recorded: &'a mut Option<RecordedOr>,
}

/// Parameters controlling diff-guarded cross-stage reuse of one `Or` term.
#[derive(Clone, Copy)]
struct ReuseTermSpec {
    event_mask: Value,
    reused_val: Value,
    diff_mask: u32,
}

/// Allocated blocks and join parameter for a diff-guarded reused `Or` term.
struct ReuseBlocks {
    chg_blk: Block,
    eval_blk: Block,
    join_blk: Block,
    tp: Value,
}

/// Emitted outer-gate values for a short-circuitable `Or` chain.
struct GateValues {
    any_nz: Value,
    any_raw: Option<(Value, Type)>,
    base_vals: Vec<Option<Value>>,
    gate_i1s: Vec<Option<Value>>,
}

impl<F: FnMut(&mut Function, Value) -> R<()>> DagEmitter<'_, F> {
    // TRLC-LINKS: REQ-TC-953
    /// Builds an [`OrEnv`] snapshot against `vals`.
    fn or_env<'a>(&'a self, vals: &'a BTreeMap<Id, Value>) -> OrEnv<'a> {
        OrEnv {
            dag: self.dag,
            vals,
            stored: self.stored_word,
            promoted: self.promoted_emit,
        }
    }

    // TRLC-LINKS: REQ-TC-953
    /// Builds the `(Inst, args)` pair reapplying outer wrapper `wrap` to inner value `iv`.
    fn wrap_or_inst(&mut self, nb: Block, wrap: OrWrap, iv: Value) -> (Inst, Vec<Value>) {
        match wrap {
            OrWrap::Unary(inst_cl, _) => (inst_cl, vec![iv]),
            OrWrap::CmpZero {
                inst,
                inner,
                zero_left,
            } => {
                let ity = self.dag.ty(inner);
                let zv = bpush((self.c, nb), (Opcode::Const, ity), (Imm::Int(0), vec![]));
                (inst, cmp_zero_args(zero_left, zv, iv))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-953
    /// If `n` wraps a short-circuitable `Or` chain in `Conv`/`Not`/`Cmp(_, 0)`, emits the
    /// inner chain short-circuited and reapplies the wrapper in the resulting block.
    fn try_emit_wrapped_or(
        &mut self,
        b: Block,
        st: &mut OrEmitState<'_>,
        (n, slice): (Id, bool),
    ) -> R<Option<(Value, Block)>> {
        let Some(wrap) = match_or_wrapper(self.dag, n) else {
            return Ok(None);
        };
        let inner = match &wrap {
            OrWrap::Unary(_, i) | OrWrap::CmpZero { inner: i, .. } => *i,
        };
        let root = unwrap_or_root(self.dag, inner);
        if plan_or_short(&self.or_env(&st.cache.vals), root).is_none() {
            return Ok(None);
        }
        let (iv, nb) = self.emit_node_or_short_inner(b, st, (inner, slice))?;
        let (inst_cl, args) = self.wrap_or_inst(nb, wrap, iv);
        let r = self.c.new_value(self.dag.ty(n));
        self.c.block_mut(nb).insts.push(Inst {
            result: Some(r),
            args,
            ..inst_cl
        });
        st.cache.vals.insert(n, r);
        Ok(Some((r, nb)))
    }

    // TRLC-LINKS: REQ-TC-953
    /// Emits the cheap product factors of `term`, returning `(base_val, has_nonconst)`.
    fn emit_cheap_muls(
        &mut self,
        (b, ty): (Block, Type),
        cache: &mut EmitCache,
        term: &OrTerm,
    ) -> R<(Option<Value>, bool)> {
        let mut bv: Option<Value> = None;
        let mut has_nonconst = false;
        for &f in &term.mul_cheap {
            has_nonconst |= self.dag.const_of(f).is_none();
            let fv = self.emit_node(b, cache, f)?;
            bv = Some(match bv {
                None => fv,
                Some(acc) => bpush((self.c, b), (term.mul_op, ty), (Imm::None, vec![acc, fv])),
            });
        }
        Ok((bv, has_nonconst))
    }

    // TRLC-LINKS: REQ-TC-953
    /// Emits fast integer-OR outer gates when every term has only `mul_cheap` factors.
    fn emit_fast_int_gates(
        &mut self,
        (b, ty): (Block, Type),
        cache: &mut EmitCache,
        plan: &[OrTerm],
    ) -> R<GateValues> {
        let mut base_vals = Vec::with_capacity(plan.len());
        let mut any_gate: Option<Value> = None;
        for term in plan {
            let (bv, _) = self.emit_cheap_muls((b, ty), cache, term)?;
            let gv = bv.unwrap();
            base_vals.push(Some(gv));
            any_gate = Some(match any_gate {
                None => gv,
                Some(acc) => bpush((self.c, b), (Opcode::Or, ty), (Imm::None, vec![acc, gv])),
            });
        }
        let raw = any_gate.unwrap();
        let any_nz = to_nonzero((self.c, b), (raw, ty));
        Ok(GateValues {
            any_nz,
            any_raw: Some((raw, ty)),
            base_vals,
            gate_i1s: vec![None; plan.len()],
        })
    }

    // TRLC-LINKS: REQ-TC-953
    /// Conjoins `ci` onto optional `i1` accumulator `acc` in block `b`.
    fn and_i1(&mut self, b: Block, acc: Option<Value>, ci: Value) -> Value {
        match acc {
            None => ci,
            Some(a) => bpush(
                (self.c, b),
                (Opcode::And, Type::I1),
                (Imm::None, vec![a, ci]),
            ),
        }
    }

    // TRLC-LINKS: REQ-TC-953
    /// Emits one term's general `i1` cheap gate from `select_cheap` and `mul_cheap`.
    fn emit_one_general_gate(
        &mut self,
        (b, ty): (Block, Type),
        cache: &mut EmitCache,
        term: &OrTerm,
    ) -> R<(Option<Value>, Value)> {
        let (bv, has_nonconst) = self.emit_cheap_muls((b, ty), cache, term)?;
        let mut gi1: Option<Value> = None;
        for &gk in &term.select_cheap {
            let gv = self.emit_node(b, cache, gk.node())?;
            let ci = guard_to_i1((self.c, b), (gv, self.dag.ty(gk.node())), gk);
            gi1 = Some(self.and_i1(b, gi1, ci));
        }
        if has_nonconst {
            let ci = to_nonzero((self.c, b), (bv.unwrap(), ty));
            gi1 = Some(self.and_i1(b, gi1, ci));
        }
        Ok((bv, gi1.unwrap()))
    }

    // TRLC-LINKS: REQ-TC-953
    /// Emits general `i1` outer gates across `plan`.
    fn emit_general_gates(
        &mut self,
        (b, ty): (Block, Type),
        cache: &mut EmitCache,
        plan: &[OrTerm],
    ) -> R<GateValues> {
        let mut base_vals = Vec::with_capacity(plan.len());
        let mut gate_i1s = Vec::with_capacity(plan.len());
        let mut any: Option<Value> = None;
        for term in plan {
            let (bv, gi1) = self.emit_one_general_gate((b, ty), cache, term)?;
            base_vals.push(bv);
            gate_i1s.push(Some(gi1));
            any = Some(match any {
                None => gi1,
                Some(acc) => bpush(
                    (self.c, b),
                    (Opcode::Or, Type::I1),
                    (Imm::None, vec![acc, gi1]),
                ),
            });
        }
        Ok(GateValues {
            any_nz: any.unwrap(),
            any_raw: None,
            base_vals,
            gate_i1s,
        })
    }

    // TRLC-LINKS: REQ-TC-953
    /// Multiplies `acc` by `term.mul_exp` and applies `term.select_exp` zero-gating selects.
    fn apply_term_exp(
        &mut self,
        (b, ty, zero): (Block, Type, Value),
        cache: &mut EmitCache,
        (term, mut acc): (&OrTerm, Option<Value>),
    ) -> R<Value> {
        for &e in &term.mul_exp {
            let ev = self.emit_node(b, cache, e)?;
            acc = Some(match acc {
                None => ev,
                Some(a) => bpush((self.c, b), (term.mul_op, ty), (Imm::None, vec![a, ev])),
            });
        }
        let mut tv = acc.unwrap();
        for &gk in &term.select_exp {
            let gv = self.emit_node(b, cache, gk.node())?;
            let ci = guard_to_i1((self.c, b), (gv, self.dag.ty(gk.node())), gk);
            tv = bpush(
                (self.c, b),
                (Opcode::Select, ty),
                (Imm::None, vec![ci, tv, zero]),
            );
        }
        Ok(tv)
    }

    // TRLC-LINKS: REQ-TC-953
    /// Hoists pure non-call nodes shared by at least two terms of `plan` into `b`.
    fn hoist_shared_exp(&mut self, b: Block, slow_cache: &mut EmitCache, plan: &[OrTerm]) -> R<()> {
        let shared = shared_exp_nodes(&self.or_env(&slow_cache.vals), plan);
        for sn in shared {
            self.emit_node(b, slow_cache, sn)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-953
    /// Reduces a non-empty slice of term values with `Opcode::Or` in block `b`.
    fn emit_or_reduce(&mut self, (b, ty): (Block, Type), vals: &[Value]) -> Value {
        let mut acc = vals[0];
        for &tv in &vals[1..] {
            acc = bpush((self.c, b), (Opcode::Or, ty), (Imm::None, vec![acc, tv]));
        }
        acc
    }

    // TRLC-LINKS: REQ-TC-953, REQ-TC-981
    /// Emits a heavy term inside `slow_blk` behind its own `CondBr(gate, t_body, t_join)`.
    /// When `span.slice` is true, allocates `t_join` before `t_body` so inactive terms fall
    /// through without a taken branch.
    fn emit_heavy_term(
        &mut self,
        span: OrSpan,
        slow_cache: &EmitCache,
        tg: TermGate<'_>,
    ) -> R<(Value, Block)> {
        let (t_body, t_join) = if span.slice {
            let j = self.c.add_block();
            let b = self.c.add_block();
            (b, j)
        } else {
            let b = self.c.add_block();
            let j = self.c.add_block();
            (b, j)
        };
        let tp = self.c.new_value(span.ty);
        self.c.block_mut(t_join).params.push(tp);
        let g_nz = tg
            .gi1
            .unwrap_or_else(|| to_nonzero((self.c, span.blk), (tg.bv.unwrap(), span.ty)));
        self.c.block_mut(span.blk).term = Term::CondBr(
            g_nz,
            Target {
                block: t_body,
                args: Vec::new(),
            },
            Target {
                block: t_join,
                args: vec![span.zero],
            },
        );
        let mut local = slow_cache.clone();
        let tv = self.apply_term_exp((t_body, span.ty, span.zero), &mut local, (tg.term, tg.bv))?;
        self.c.block_mut(t_body).term = Term::Br(Target {
            block: t_join,
            args: vec![tv],
        });
        Ok((tp, t_join))
    }

    // TRLC-LINKS: REQ-TC-953
    /// Emits one term inside the slow block (cheap-only, heavy branched, or light branch-free).
    fn emit_slow_term(
        &mut self,
        span: OrSpan,
        slow_cache: &mut EmitCache,
        tg: TermGate<'_>,
    ) -> R<(Value, Block)> {
        let has_exp = !tg.term.mul_exp.is_empty() || !tg.term.select_exp.is_empty();
        if !has_exp {
            let mut tv = tg.bv.unwrap();
            if let Some(g) = tg.gi1.filter(|_| !tg.term.select_cheap.is_empty()) {
                tv = bpush(
                    (self.c, span.blk),
                    (Opcode::Select, span.ty),
                    (Imm::None, vec![g, tv, span.zero]),
                );
            }
            return Ok((tv, span.blk));
        }
        if term_is_heavy(&self.or_env(&slow_cache.vals), tg.term, span.slice) {
            return self.emit_heavy_term(span, slow_cache, tg);
        }
        let mut tv =
            self.apply_term_exp((span.blk, span.ty, span.zero), slow_cache, (tg.term, tg.bv))?;
        if let Some(g) = tg.gi1.filter(|_| !tg.term.select_cheap.is_empty()) {
            tv = bpush(
                (self.c, span.blk),
                (Opcode::Select, span.ty),
                (Imm::None, vec![g, tv, span.zero]),
            );
        }
        Ok((tv, span.blk))
    }

    // TRLC-LINKS: REQ-TC-953
    /// Emits the slow block of an `Or`-short plan, returning `(done_args, end_block)`.
    fn emit_or_slow_body(
        &mut self,
        mut span: OrSpan,
        cache: &EmitCache,
        (plan, gates): (&[OrTerm], &GateValues),
    ) -> R<(Vec<Value>, Block)> {
        let mut slow_cache = cache.clone();
        self.hoist_shared_exp(span.blk, &mut slow_cache, plan)?;
        let mut slow_terms = Vec::with_capacity(plan.len());
        for (j, term) in plan.iter().enumerate() {
            let tg = TermGate {
                term,
                bv: gates.base_vals[j],
                gi1: gates.gate_i1s[j],
            };
            let (tv, nb) = self.emit_slow_term(span, &mut slow_cache, tg)?;
            span.blk = nb;
            slow_terms.push(tv);
        }
        let slow_res = self.emit_or_reduce((span.blk, span.ty), &slow_terms);
        let mut done_args = Vec::with_capacity(1 + slow_terms.len());
        done_args.push(slow_res);
        done_args.extend(slow_terms);
        Ok((done_args, span.blk))
    }

    // TRLC-LINKS: REQ-TC-953
    /// Emits outer gates for `plan` using fast integer-OR or general `i1` lowering.
    fn emit_or_gates(
        &mut self,
        (b, ty): (Block, Type),
        cache: &mut EmitCache,
        plan: &[OrTerm],
    ) -> R<GateValues> {
        let fast_int = ty != Type::I1
            && plan
                .iter()
                .all(|t| t.select_cheap.is_empty() && !t.mul_cheap.is_empty());
        if fast_int {
            self.emit_fast_int_gates((b, ty), cache, plan)
        } else {
            self.emit_general_gates((b, ty), cache, plan)
        }
    }

    // TRLC-LINKS: REQ-TC-953
    /// Allocates the `done` join block and its result plus `count` per-term parameters.
    fn alloc_or_join(&mut self, ty: Type, count: usize) -> (Block, Value, Vec<Value>) {
        let done_blk = self.c.add_block();
        let res_param = self.c.new_value(ty);
        self.c.block_mut(done_blk).params.push(res_param);
        let term_params: Vec<Value> = (0..count)
            .map(|_| {
                let p = self.c.new_value(ty);
                self.c.block_mut(done_blk).params.push(p);
                p
            })
            .collect();
        (done_blk, res_param, term_params)
    }

    // TRLC-LINKS: REQ-TC-981
    /// Records an emitted `Or` chain's join parameters and outer mode-gate hints for reuse.
    fn build_recorded_or(
        &self,
        (n, res_param): (Id, Value),
        (plan, gates, rec_terms): (&[OrTerm], &GateValues, Vec<(Id, Value)>),
    ) -> RecordedOr {
        let mode_keys = self.gate_mode_keys(plan);
        let any_gate_nz = mode_keys.clone().map(|ks| (ks, gates.any_nz));
        let any_gate_raw = mode_keys.zip(gates.any_raw).map(|(ks, (v, t))| (ks, v, t));
        RecordedOr {
            root_id: n,
            res_val: res_param,
            terms: rec_terms,
            any_gate_nz,
            any_gate_raw,
        }
    }

    // TRLC-LINKS: REQ-TC-953, REQ-TC-981
    /// Emits a planned short-circuited `Or` chain `plan` for node `n` starting in block `b`.
    fn emit_or_plan(
        &mut self,
        b: Block,
        st: &mut OrEmitState<'_>,
        (n, plan, slice): (Id, &[OrTerm], bool),
    ) -> R<(Value, Block)> {
        let ty = self.dag.ty(n);
        let zero = bpush((self.c, b), (Opcode::Const, ty), (Imm::Int(0), vec![]));
        let gates = self.emit_or_gates((b, ty), st.cache, plan)?;
        let slow_blk = self.c.add_block();
        let (done_blk, res_param, term_params) = self.alloc_or_join(ty, plan.len());
        self.c.block_mut(b).term = Term::CondBr(
            gates.any_nz,
            Target {
                block: slow_blk,
                args: Vec::new(),
            },
            Target {
                block: done_blk,
                args: vec![zero; 1 + plan.len()],
            },
        );
        let span = OrSpan {
            blk: slow_blk,
            ty,
            zero,
            slice,
        };
        let (done_args, end_blk) = self.emit_or_slow_body(span, st.cache, (plan, &gates))?;
        self.c.block_mut(end_blk).term = Term::Br(Target {
            block: done_blk,
            args: done_args,
        });
        st.cache.vals.insert(n, res_param);
        let mut rec_terms = Vec::with_capacity(plan.len());
        for (term, tp) in plan.iter().zip(term_params) {
            st.cache.vals.insert(term.id, tp);
            rec_terms.push((term.id, tp));
        }
        if slice {
            *st.recorded = Some(self.build_recorded_or((n, res_param), (plan, &gates, rec_terms)));
        }
        Ok((res_param, done_blk))
    }

    // TRLC-LINKS: REQ-TC-980
    /// When every term of `plan` is gated by a single positive integer instance word (either
    /// `Node::Prev(k)` or a `stored_word` key), returns the set of home keys tested by
    /// `gates.any_nz`.
    fn gate_mode_keys(&self, plan: &[OrTerm]) -> Option<BTreeSet<Key>> {
        let mut keys = BTreeSet::new();
        for t in plan {
            if !t.select_cheap.is_empty() || t.mul_cheap.len() != 1 {
                return None;
            }
            let f = t.mul_cheap[0];
            let k = match self.dag.node(f) {
                Node::Prev(k)
                    if !self.saved_prev.contains_key(k) && !self.lazy_counters.contains(k) =>
                {
                    k
                }
                Node::Prev(_) => return None,
                _ => self.stored_word.get(&f)?,
            };
            let home = self.shadow_map.get(k).unwrap_or(k);
            keys.insert(home.clone());
        }
        (!keys.is_empty()).then_some(keys)
    }

    // TRLC-LINKS: REQ-TC-953, REQ-TC-981
    /// Inner driver for [`Self::emit_node_or_short`] and [`Self::emit_node_or_short_sliced`].
    fn emit_node_or_short_inner(
        &mut self,
        b: Block,
        st: &mut OrEmitState<'_>,
        (n, slice): (Id, bool),
    ) -> R<(Value, Block)> {
        if let Some(&v) = st.cache.vals.get(&n) {
            return Ok((v, b));
        }
        if let Some(wrapped) = self.try_emit_wrapped_or(b, st, (n, slice))? {
            return Ok(wrapped);
        }
        let Some(plan) = plan_or_short(&self.or_env(&st.cache.vals), n) else {
            return Ok((self.emit_node(b, st.cache, n)?, b));
        };
        self.emit_or_plan(b, st, (n, &plan, slice))
    }

    // TRLC-LINKS: REQ-TC-953
    /// Emits node `n`, descending through outer `Conv`/`Cmp(_, 0)`/`Not` wrappers and
    /// short-circuiting an `Or` tree of mode-gated products or zero-gated selects when every
    /// term has a cheap gate and at least two terms carry non-trivial work. Emits per-term
    /// branches inside the slow block only for heavy terms, keeping light terms branch-free.
    pub(super) fn emit_node_or_short(
        &mut self,
        b: Block,
        cache: &mut EmitCache,
        n: Id,
    ) -> R<(Value, Block)> {
        let mut ignored = None;
        let mut st = OrEmitState {
            cache,
            recorded: &mut ignored,
        };
        self.emit_node_or_short_inner(b, &mut st, (n, false))
    }

    // TRLC-LINKS: REQ-TC-981
    /// Sliced variant of [`Self::emit_node_or_short`]: uses per-lane branching inside the
    /// slow block and records emitted `Or` chain `done_blk` parameters for cross-stage reuse.
    pub(super) fn emit_node_or_short_sliced(
        &mut self,
        b: Block,
        cache: &mut EmitCache,
        n: Id,
    ) -> R<(Value, Block, Option<RecordedOr>)> {
        let mut recorded = None;
        let mut st = OrEmitState {
            cache,
            recorded: &mut recorded,
        };
        let (v, nb) = self.emit_node_or_short_inner(b, &mut st, (n, true))?;
        Ok((v, nb, recorded))
    }

    // TRLC-LINKS: REQ-TC-981
    /// Emits the `(event_mask & diff_mask) != 0` branch and allocates `chg_blk`, `eval_blk`,
    /// and `join_blk(tp)` for a reused `Or` term.
    fn emit_reuse_diff_branch(
        &mut self,
        (cur, ty): (Block, Type),
        spec: ReuseTermSpec,
    ) -> ReuseBlocks {
        let mc = bpush(
            (self.c, cur),
            (Opcode::Const, Type::I32),
            (Imm::Int(i64::from(spec.diff_mask)), vec![]),
        );
        let masked = bpush(
            (self.c, cur),
            (Opcode::And, Type::I32),
            (Imm::None, vec![spec.event_mask, mc]),
        );
        let z32 = bpush(
            (self.c, cur),
            (Opcode::Const, Type::I32),
            (Imm::Int(0), vec![]),
        );
        let changed = bpush(
            (self.c, cur),
            (Opcode::Cmp, Type::I1),
            (Imm::Cond(Cond::Ne), vec![masked, z32]),
        );
        let chg_blk = self.c.add_block();
        let eval_blk = self.c.add_block();
        let join_blk = self.c.add_block();
        let tp = self.c.new_value(ty);
        self.c.block_mut(join_blk).params.push(tp);
        self.c.block_mut(cur).term = Term::CondBr(
            changed,
            Target {
                block: chg_blk,
                args: Vec::new(),
            },
            Target {
                block: join_blk,
                args: vec![spec.reused_val],
            },
        );
        ReuseBlocks {
            chg_blk,
            eval_blk,
            join_blk,
            tp,
        }
    }

    // TRLC-LINKS: REQ-TC-981
    /// Finishes a diff-guarded reused `Or` term by branching on gate `g_nz` in `rb.chg_blk`
    /// and evaluating the term in `rb.eval_blk`.
    fn finish_reused_or_term(
        &mut self,
        (rb, ty, zero): (ReuseBlocks, Type, Value),
        local: &mut EmitCache,
        (term, bv, g_nz): (&OrTerm, Option<Value>, Value),
    ) -> R<(Value, Block)> {
        self.c.block_mut(rb.chg_blk).term = Term::CondBr(
            g_nz,
            Target {
                block: rb.eval_blk,
                args: Vec::new(),
            },
            Target {
                block: rb.join_blk,
                args: vec![zero],
            },
        );
        let has_exp = !term.mul_exp.is_empty() || !term.select_exp.is_empty();
        let tv = if has_exp {
            self.apply_term_exp((rb.eval_blk, ty, zero), local, (term, bv))?
        } else {
            bv.unwrap()
        };
        self.c.block_mut(rb.eval_blk).term = Term::Br(Target {
            block: rb.join_blk,
            args: vec![tv],
        });
        Ok((rb.tp, rb.join_blk))
    }

    // TRLC-LINKS: REQ-TC-981
    /// Emits one term of a refill `Or` chain using its cross-stage [`OrReusePlan`] entry:
    /// reuses `spec.reused_val` whenever `(event_mask & diff_mask) == 0`, otherwise evaluates
    /// the term behind its cheap gate.
    fn emit_reused_or_term(
        &mut self,
        (cur, ty, zero): (Block, Type, Value),
        (cache, tg): (&EmitCache, TermGate<'_>),
        spec: ReuseTermSpec,
    ) -> R<(Value, Block)> {
        if spec.diff_mask == 0 {
            return Ok((spec.reused_val, cur));
        }
        let rb = self.emit_reuse_diff_branch((cur, ty), spec);
        let g_nz = tg
            .gi1
            .unwrap_or_else(|| to_nonzero((self.c, rb.chg_blk), (tg.bv.unwrap(), ty)));
        let mut local = cache.clone();
        self.finish_reused_or_term((rb, ty, zero), &mut local, (tg.term, tg.bv, g_nz))
    }

    // TRLC-LINKS: REQ-TC-981
    /// Lazily emits one term's cheap gate inside `chg_blk` when `emit_node_or_reused` skips
    /// upfront `emit_or_gates`, returning `(base_val, gate_i1)` in `chg_blk`.
    fn emit_lazy_reused_gate(
        &mut self,
        (chg_blk, ty): (Block, Type),
        local: &mut EmitCache,
        term: &OrTerm,
    ) -> R<(Option<Value>, Value)> {
        if ty != Type::I1 && term.select_cheap.is_empty() && !term.mul_cheap.is_empty() {
            let (bv, _) = self.emit_cheap_muls((chg_blk, ty), local, term)?;
            let gv = bv.unwrap();
            let g_nz = to_nonzero((self.c, chg_blk), (gv, ty));
            return Ok((Some(gv), g_nz));
        }
        self.emit_one_general_gate((chg_blk, ty), local, term)
    }

    // TRLC-LINKS: REQ-TC-981
    /// Emits one reused `Or` term with lazy cheap-gate evaluation inside `chg_blk` so
    /// unchanged lanes pay zero mode-word loads.
    fn emit_reused_or_term_lazy(
        &mut self,
        (cur, ty, zero): (Block, Type, Value),
        (cache, term): (&EmitCache, &OrTerm),
        spec: ReuseTermSpec,
    ) -> R<(Value, Block)> {
        if spec.diff_mask == 0 {
            return Ok((spec.reused_val, cur));
        }
        let rb = self.emit_reuse_diff_branch((cur, ty), spec);
        let mut local = cache.clone();
        let (bv, g_nz) = self.emit_lazy_reused_gate((rb.chg_blk, ty), &mut local, term)?;
        self.finish_reused_or_term((rb, ty, zero), &mut local, (term, bv, g_nz))
    }

    // TRLC-LINKS: REQ-TC-981
    /// Descends through outer wrapper `wrap` on `n`, emits its reused inner `Or` chain, and
    /// reapplies `wrap` in the resulting block.
    fn emit_wrapped_or_reused(
        &mut self,
        b: Block,
        cache: &mut EmitCache,
        (n, wrap, reuse, event_mask): (Id, OrWrap, &OrReusePlan, Value),
    ) -> R<(Value, Block)> {
        let inner = match &wrap {
            OrWrap::Unary(_, i) | OrWrap::CmpZero { inner: i, .. } => *i,
        };
        let (iv, nb) = self.emit_node_or_reused(b, cache, (inner, reuse, event_mask))?;
        let (inst_cl, args) = self.wrap_or_inst(nb, wrap, iv);
        let r = self.c.new_value(self.dag.ty(n));
        self.c.block_mut(nb).insts.push(Inst {
            result: Some(r),
            args,
            ..inst_cl
        });
        cache.vals.insert(n, r);
        Ok((r, nb))
    }

    // TRLC-LINKS: REQ-TC-981
    /// Emits a fully matched reused `Or` chain without upfront gate reloads, evaluating each
    /// changed lane's cheap gate lazily inside its `chg_blk`.
    fn emit_or_reused_all_matched(
        &mut self,
        (b, n, ty, zero): (Block, Id, Type, Value),
        cache: &mut EmitCache,
        (plan, reuse, event_mask): (&[OrTerm], &OrReusePlan, Value),
    ) -> R<(Value, Block)> {
        let mut slow_cache = cache.clone();
        self.hoist_shared_exp(b, &mut slow_cache, plan)?;
        let mut cur = b;
        let mut term_vals = Vec::with_capacity(plan.len());
        for term in plan {
            let r = reuse
                .terms
                .iter()
                .find(|r| r.plan_term_id == term.id)
                .unwrap();
            let spec = ReuseTermSpec {
                event_mask,
                reused_val: r.reused_val,
                diff_mask: r.diff_mask,
            };
            let (tv, nb) =
                self.emit_reused_or_term_lazy((cur, ty, zero), (&slow_cache, term), spec)?;
            cur = nb;
            term_vals.push(tv);
        }
        let res = self.emit_or_reduce((cur, ty), &term_vals);
        cache.vals.insert(n, res);
        for (term, tv) in plan.iter().zip(term_vals) {
            cache.vals.insert(term.id, tv);
        }
        Ok((res, cur))
    }

    // TRLC-LINKS: REQ-TC-981
    /// Emits the slow body of a partially matched reused `Or` chain, returning
    /// `(done_args, end_blk)`.
    fn emit_or_reused_partial_body(
        &mut self,
        (slow_blk, ty, zero): (Block, Type, Value),
        (cache, gates): (&EmitCache, &GateValues),
        (plan, reuse, event_mask): (&[OrTerm], &OrReusePlan, Value),
    ) -> R<(Vec<Value>, Block)> {
        let mut slow_cache = cache.clone();
        self.hoist_shared_exp(slow_blk, &mut slow_cache, plan)?;
        let mut cur = slow_blk;
        let mut term_vals = Vec::with_capacity(plan.len());
        for (j, term) in plan.iter().enumerate() {
            let tg = TermGate {
                term,
                bv: gates.base_vals[j],
                gi1: gates.gate_i1s[j],
            };
            let (tv, nb) = match reuse.terms.iter().find(|r| r.plan_term_id == term.id) {
                Some(r) => {
                    let spec = ReuseTermSpec {
                        event_mask,
                        reused_val: r.reused_val,
                        diff_mask: r.diff_mask,
                    };
                    self.emit_reused_or_term((cur, ty, zero), (&slow_cache, tg), spec)?
                }
                None => self.emit_slow_term(
                    OrSpan {
                        blk: cur,
                        ty,
                        zero,
                        slice: true,
                    },
                    &mut slow_cache,
                    tg,
                )?,
            };
            cur = nb;
            term_vals.push(tv);
        }
        let slow_res = self.emit_or_reduce((cur, ty), &term_vals);
        let mut done_args = Vec::with_capacity(1 + term_vals.len());
        done_args.push(slow_res);
        done_args.extend(term_vals);
        Ok((done_args, cur))
    }

    // TRLC-LINKS: REQ-TC-981
    /// Emits a partially matched reused `Or` chain behind an upfront outer gate branch.
    fn emit_or_reused_partial(
        &mut self,
        (b, n, ty, zero): (Block, Id, Type, Value),
        cache: &mut EmitCache,
        (plan, reuse, event_mask): (&[OrTerm], &OrReusePlan, Value),
    ) -> R<(Value, Block)> {
        let gates = self.emit_or_gates((b, ty), cache, plan)?;
        let slow_blk = self.c.add_block();
        let (done_blk, res_param, term_params) = self.alloc_or_join(ty, plan.len());
        self.c.block_mut(b).term = Term::CondBr(
            gates.any_nz,
            Target {
                block: slow_blk,
                args: Vec::new(),
            },
            Target {
                block: done_blk,
                args: vec![zero; 1 + plan.len()],
            },
        );
        let (done_args, end_blk) = self.emit_or_reused_partial_body(
            (slow_blk, ty, zero),
            (cache, &gates),
            (plan, reuse, event_mask),
        )?;
        self.c.block_mut(end_blk).term = Term::Br(Target {
            block: done_blk,
            args: done_args,
        });
        cache.vals.insert(n, res_param);
        for (term, tp) in plan.iter().zip(term_params) {
            cache.vals.insert(term.id, tp);
        }
        Ok((res_param, done_blk))
    }

    // TRLC-LINKS: REQ-TC-981
    /// Emits a refill `Or`-chain node `n` (descending through `Conv`/`Cmp`/`Not` wrappers)
    /// using cross-stage [`OrReusePlan`]: skips the entire chain when `all_diff_mask` is
    /// clear; when every term is matched, omits upfront gate reloads and evaluates each
    /// changed lane's cheap gate lazily inside `chg_blk`.
    pub(super) fn emit_node_or_reused(
        &mut self,
        b: Block,
        cache: &mut EmitCache,
        (n, reuse, event_mask): (Id, &OrReusePlan, Value),
    ) -> R<(Value, Block)> {
        if let Some(wrap) = match_or_wrapper(self.dag, n) {
            return self.emit_wrapped_or_reused(b, cache, (n, wrap, reuse, event_mask));
        }
        if reuse.all_diff_mask == 0 {
            cache.vals.insert(n, reuse.root_val);
            for rt in &reuse.terms {
                cache.vals.insert(rt.plan_term_id, rt.reused_val);
            }
            return Ok((reuse.root_val, b));
        }
        let Some(plan) = plan_or_short(&self.or_env(&cache.vals), n) else {
            return self.emit_node_or_short(b, cache, n);
        };
        let ty = self.dag.ty(n);
        let zero = bpush((self.c, b), (Opcode::Const, ty), (Imm::Int(0), vec![]));
        let all_matched = plan
            .iter()
            .all(|term| reuse.terms.iter().any(|r| r.plan_term_id == term.id));
        if all_matched {
            return self.emit_or_reused_all_matched(
                (b, n, ty, zero),
                cache,
                (&plan, reuse, event_mask),
            );
        }
        self.emit_or_reused_partial((b, n, ty, zero), cache, (&plan, reuse, event_mask))
    }
}
