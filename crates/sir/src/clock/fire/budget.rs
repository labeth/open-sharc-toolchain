// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Incremental per-horizon segment budget using a wrapping per-instance epoch
//! (`SIR_CLOCK_SLICE=1`, REQ-TC-959).
//!
//! Instead of recomputing every counter horizon `J_i` and their minimum `D = min_i J_i` on
//! every fire, the kernel instance carries `1 + m` extra DM words right after its own words
//! (and after `dirty` when resident, so `.ksd` and the hot loop layout stay untouched):
//!
//! - `k[hb]`: monotonic wrapping `i32` epoch `E` (initialized to `0`),
//! - `k[hb + 1 + i]`: deadline `T_i` (`i = 0..m`), maintaining the invariant
//!   `0 <= D <= (T_i - E) <= 2^24` with `h_i = T_i - E` a proved quiet horizon for counter `i`.
//!
//! Soundness across 32-bit epoch wrap, call exits (`E += elapsed`, `D -= elapsed`), fire
//! fast-path skips (`D - step > 0`), and per-horizon decrements (`T_i - (E + step) > 0`) is
//! discharged through the proof ledger (`budget_min`, `budget_sub`, `epoch_sub`, and
//! `horizon_step` in [`super::super::lazy`]).

use super::super::bind::{Cx, Form, Kernel, TableWord, R};
use super::super::deadline::BIG;
use super::super::emit::Builder;
use super::super::expr::{Dag, Id, Key, Node};
use super::super::lazy::horizon_proved;
use super::super::table::{self, Sink};
use super::super::Ref;
use super::fill::{always_src, FillEmit, FillState};
use super::slice::SlicePlan;
use super::whole::has_int_div_or_rem_cx;
use super::{baddr, bpart_word, bpush, bstore, shadow_map_of};
use crate::ir::*;
use std::collections::BTreeMap;

/// Maximum number of per-counter horizons tracked incrementally in one kernel instance.
const MAX_HORIZONS: usize = 64;

/// `-2^24` as IEEE-754 binary32 bits (matches `deadline::NEG_BIG_F32`).
const NEG_BIG_F32: i64 = 0xCB80_0000;

/// Parsed structure of one `deadline::steps` horizon leaf `J_i` in `cx.plan.dag`.
pub(super) struct HorizonNode {
    pub(super) leaf: Id,
    pub(super) on_id: Id,
    pub(super) body_id: Id,
    pub(super) counter_key: Key,
    pub(super) p_edge: Id,
}

/// One horizon entry in [`BudgetSlicePlan`] with its statically proved change-guard mask.
pub(super) struct HorizonItem {
    pub(super) on_id: Id,
    pub(super) body_id: Id,
    /// Minimal `event_mask` bitmask whose falsity proves counter `c` advances by `+1` and
    /// `on_id`/`p_edge` stay equal to their `S_0` values; `None` forces recompute every fire.
    pub(super) change_mask: Option<u32>,
}

/// Incremental segment-budget plan for [`super::fill::fill_sliced`].
pub(super) struct BudgetSlicePlan {
    pub(super) budget_ix: u32,
    pub(super) budget_slots: Vec<(u32, bool)>,
    pub(super) horizon_base: u32,
    pub(super) horizons: Vec<HorizonItem>,
    /// Union of all `change_mask`s when every horizon is guarded (enables the `D - step > 0`
    /// fast path); `None` when any horizon must recompute unconditionally.
    pub(super) all_mask: Option<u32>,
}

// TRLC-LINKS: REQ-TC-959
/// Flattens a left/right `Opcode::Min` tree in `dag` rooted at `n` into leaf horizon ids.
fn flatten_min(dag: &Dag, n: Id, out: &mut Vec<Id>) {
    if let Some([a, b]) = dag.args_of(n, Opcode::Min) {
        flatten_min(dag, *a, out);
        flatten_min(dag, *b, out);
    } else {
        out.push(n);
    }
}

// TRLC-LINKS: REQ-TC-959
/// Matches `Cmp(cond, lhs, Const(rhs))` in `dag` and returns `lhs`.
fn cmp_const_rhs(dag: &Dag, id: Id, (cond, rhs): (Cond, i64)) -> Option<Id> {
    let (i, args) = dag.as_op(id)?;
    if i.op != Opcode::Cmp || args.len() != 2 {
        return None;
    }
    (i.imm == Imm::Cond(cond) && dag.const_of(args[1]) == Some(rhs)).then_some(args[0])
}

// TRLC-LINKS: REQ-TC-959
/// Matches `Select(cond, t, Const(else_c))` in `dag` and returns `(cond, t)`.
fn select_with_const(dag: &Dag, id: Id, else_c: i64) -> Option<(Id, Id)> {
    let [c, t, e] = dag.args_of(id, Opcode::Select)? else {
        return None;
    };
    (dag.const_of(*e) == Some(else_c)).then_some((*c, *t))
}

// TRLC-LINKS: REQ-TC-959
/// Checks that `c_ok` matches `And(Cmp(Ge, c_prev, -BIG), Cmp(Le, c_prev, BIG))` and
/// returns `(c_prev, counter_key)`.
fn match_c_ok(dag: &Dag, c_ok: Id) -> Option<(Id, Key)> {
    let [c_lo, c_hi] = dag.args_of(c_ok, Opcode::And)? else {
        return None;
    };
    let c_prev = cmp_const_rhs(dag, *c_lo, (Cond::Ge, -BIG))?;
    let hi_lhs = cmp_const_rhs(dag, *c_hi, (Cond::Le, BIG))?;
    if hi_lhs != c_prev || dag.ty(c_prev) != Type::I32 {
        return None;
    }
    let Node::Prev(key) = dag.node(c_prev) else {
        return None;
    };
    Some((c_prev, key.clone()))
}

// TRLC-LINKS: REQ-TC-959
/// Whether DAG nodes `a` and `b` are equal or refer to `Prev` words sharing one home word
/// under `shadow_map` (`freeze::back` can pick a shadow counter while `deadline` uses the home).
fn same_word((dag, shadow_map): (&Dag, &BTreeMap<Key, Key>), (a, b): (Id, Id)) -> bool {
    if a == b {
        return true;
    }
    let (Node::Prev(ka), Node::Prev(kb)) = (dag.node(a), dag.node(b)) else {
        return false;
    };
    shadow_map.get(ka).unwrap_or(ka) == shadow_map.get(kb).unwrap_or(kb)
}

// TRLC-LINKS: REQ-TC-959
/// Verifies that `guess` is `Cmp(cond, Conv(F32, c_prev), p_edge)` (or swapped, allowing
/// shadow-equivalent `Prev` keys) matching `rises`, guaranteeing `g_next == g_0` whenever
/// `1 <= step <= J_i` and `on` holds.
fn match_guess(
    (dag, shadow_map): (&Dag, &BTreeMap<Key, Key>),
    (guess, rises): (Id, bool),
    (c_prev, p_edge): (Id, Id),
) -> bool {
    let Some((i, args)) = dag
        .as_op(guess)
        .filter(|(i, a)| i.op == Opcode::Cmp && a.len() == 2)
    else {
        return false;
    };
    let Imm::Cond(cond) = i.imm else {
        return false;
    };
    if !matches!(cond, Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge) {
        return false;
    }
    let is_fconv = |id: Id| {
        dag.ty(id) == Type::F32
            && dag
                .args_of(id, Opcode::Conv)
                .is_some_and(|a| a.len() == 1 && same_word((dag, shadow_map), (a[0], c_prev)))
    };
    if is_fconv(args[0]) && same_word((dag, shadow_map), (args[1], p_edge)) {
        rises == matches!(cond, Cond::Gt | Cond::Ge)
    } else if is_fconv(args[1]) && same_word((dag, shadow_map), (args[0], p_edge)) {
        rises == matches!(cond, Cond::Lt | Cond::Le)
    } else {
        false
    }
}

// TRLC-LINKS: REQ-TC-959
/// Whether `key` (after shadow remapping) is a stepping `i32` counter of `cx.plan` (lazy
/// or hot-stored `Prev(k) + 1`).
fn is_stepping_counter(cx: &Cx, shadow_map: &BTreeMap<Key, Key>, key: &Key) -> bool {
    let home = shadow_map.get(key).unwrap_or(key);
    if cx.plan.lazy_counters.contains(home) {
        return true;
    }
    let Some(&hot) = cx.plan.stores.get(home) else {
        return false;
    };
    let dag = &cx.plan.dag;
    let Some([a, b]) = dag.args_of(hot, Opcode::Add) else {
        return false;
    };
    let is_inc = |p: Id, c: Id| {
        let is_prev =
            matches!(dag.node(p), Node::Prev(k) if shadow_map.get(k).unwrap_or(k) == home);
        is_prev && dag.const_of(c) == Some(1)
    };
    is_inc(*a, *b) || is_inc(*b, *a)
}

// TRLC-LINKS: REQ-TC-959
/// Pattern-matches one `deadline::steps` horizon node `leaf` in `dag` (without checking
/// `is_stepping_counter`, for unit testing and reuse by [`parse_horizon_leaf`]).
pub(super) fn parse_horizon_leaf_dag(
    dag: &Dag,
    shadow_map: &BTreeMap<Key, Key>,
    leaf: Id,
) -> Option<HorizonNode> {
    let (on_id, body_id) = select_with_const(dag, leaf, BIG)?;
    let (c_ok, j_p_lo) = select_with_const(dag, body_id, 0)?;
    let (c_prev, counter_key) = match_c_ok(dag, c_ok)?;
    let [p_lo, j_under, _] = dag.args_of(j_p_lo, Opcode::Select)? else {
        return None;
    };
    let p_edge = cmp_const_rhs(dag, *p_lo, (Cond::Lt, NEG_BIG_F32))?;
    let (stays, _) = select_with_const(dag, *j_under, 0)?;
    let (guess, rises) = match dag.args_of(stays, Opcode::Not) {
        Some([g]) => (*g, false),
        _ => (stays, true),
    };
    if !match_guess((dag, shadow_map), (guess, rises), (c_prev, p_edge)) {
        return None;
    }
    Some(HorizonNode {
        leaf,
        on_id,
        body_id,
        counter_key,
        p_edge,
    })
}

// TRLC-LINKS: REQ-TC-959
/// Pattern-matches one `deadline::steps` horizon node `leaf` in `cx.plan.dag`.
fn parse_horizon_leaf(cx: &Cx, shadow_map: &BTreeMap<Key, Key>, leaf: Id) -> Option<HorizonNode> {
    let node = parse_horizon_leaf_dag(&cx.plan.dag, shadow_map, leaf)?;
    is_stepping_counter(cx, shadow_map, &node.counter_key).then_some(node)
}

// TRLC-LINKS: REQ-TC-959
/// Extracts `(budget_coef_ix, horizon_nodes)` from `cx.plan.budget` when every horizon
/// matches `deadline::steps` and the epoch/horizon proof obligations are discharged.
pub(super) fn extract_horizon_nodes(cx: &Cx) -> Option<(u32, Vec<HorizonNode>)> {
    let Node::Word(budget_ix) = *cx.plan.dag.node(cx.plan.budget?) else {
        return None;
    };
    if !horizon_proved() {
        return None;
    }
    let (coef, ty) = cx.plan.coefs().nth(budget_ix as usize)?;
    if ty != Type::I32 {
        return None;
    }
    let table::Src::Node(j_star) = always_src(coef)? else {
        return None;
    };
    let mut leaves = Vec::new();
    flatten_min(&cx.plan.dag, j_star, &mut leaves);
    if leaves.is_empty() || leaves.len() > MAX_HORIZONS {
        return None;
    }
    let shadow_map = shadow_map_of(cx.plan);
    let nodes: Option<Vec<HorizonNode>> = leaves
        .into_iter()
        .map(|leaf| parse_horizon_leaf(cx, &shadow_map, leaf))
        .collect();
    Some((budget_ix, nodes?))
}

// TRLC-LINKS: REQ-TC-959
/// Number of extra DM words (`1 + m`, or `0` when inactive) needed in the kernel instance
/// for the wrapping epoch and per-horizon deadlines of `(cx, form)`.
pub(crate) fn extra_words(cx: &Cx, form: Form) -> u32 {
    let eq = matches!(form, Form::Whole) || (cx.fire.rest_eq && matches!(form, Form::Rest(_)));
    if !cx.fire.slice || !eq || has_int_div_or_rem_cx(cx) {
        return 0;
    }
    extract_horizon_nodes(cx).map_or(0, |(_, nodes)| 1 + nodes.len() as u32)
}

// TRLC-LINKS: REQ-TC-959
/// Appends the address of DM word `w` of `k` to `b`.
fn dm_word(b: &mut Builder, k: Kernel, w: u32) -> Value {
    let off = b.push((Opcode::Const, Type::I32), Imm::Int(i64::from(w)), vec![]);
    b.push(
        (Opcode::PtrAdd, Type::Ptr(Space::Dm)),
        Imm::None,
        vec![k.0, off],
    )
}

// TRLC-LINKS: REQ-TC-959
/// Initializes `E = 0` at `k[hb]` and `T_i = J_i` at `k[hb + 1 + i]` (reusing values
/// already cached in `b` by the preceding `cx.fill`).
pub(crate) fn init_horizons(b: &mut Builder, cx: &Cx, (k, hb): (Kernel, u32)) {
    let Some((_, nodes)) = extract_horizon_nodes(cx) else {
        return;
    };
    let zero = b.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
    let ep_a = dm_word(b, k, hb);
    b.store(ep_a, zero);
    for (i, h) in nodes.iter().enumerate() {
        let j_val = Sink::node(b, h.leaf);
        let a = dm_word(b, k, hb + 1 + i as u32);
        b.store(a, j_val);
    }
}

// TRLC-LINKS: REQ-TC-959
/// Advances the per-instance epoch `k[hb] += elapsed` at `Site::commit` when the segment
/// budget is resident (sound by `epoch_sub_obligation`).
pub(crate) fn advance_epoch_on_commit(b: &mut Builder, (k, hb): (Kernel, u32), elapsed: Value) {
    let a = dm_word(b, k, hb);
    let cur = b.push((Opcode::Load, Type::I32), Imm::None, vec![a]);
    let next = b.push((Opcode::Add, Type::I32), Imm::None, vec![cur, elapsed]);
    b.store(a, next);
}

impl BudgetSlicePlan {
    // TRLC-LINKS: REQ-TC-959
    /// Builds the fire-time incremental budget plan when `cx.horizon_base` is allocated and
    /// `tables` holds at least one moving slot for `plan.budget`.
    pub(super) fn build(cx: &Cx, slice: &mut SlicePlan, tables: &[TableWord]) -> Option<Self> {
        let horizon_base = cx.horizon_base?;
        let (budget_ix, nodes) = extract_horizon_nodes(cx)?;
        let budget_slots: Vec<(u32, bool)> = tables
            .iter()
            .filter(|t| cx.moves(t) && t.value == Some(Ref::Coef(budget_ix)))
            .map(|t| (t.word, t.pm))
            .collect();
        if budget_slots.is_empty() {
            return None;
        }
        let mut horizons = Vec::with_capacity(nodes.len());
        let mut all_mask = Some(0u32);
        for h in nodes {
            let c_mask = slice.prove_counter_step_mask(&h.counter_key);
            let on_mask = slice.plan_node_rule1_mask(&cx.plan.dag, h.on_id);
            let p_mask = slice.plan_node_rule1_mask(&cx.plan.dag, h.p_edge);
            let change_mask = match (c_mask, on_mask, p_mask) {
                (Some(a), Some(b), Some(c)) => Some(a | b | c),
                _ => None,
            };
            all_mask = all_mask.zip(change_mask).map(|(a, m)| a | m);
            horizons.push(HorizonItem {
                on_id: h.on_id,
                body_id: h.body_id,
                change_mask,
            });
        }
        Some(Self {
            budget_ix,
            budget_slots,
            horizon_base,
            horizons,
            all_mask,
        })
    }
}

// TRLC-LINKS: REQ-TC-959
/// Emits `(event_mask & mask) != 0` in `b` (or constant `false` when `mask == 0`).
fn mask_dirty((c, b): (&mut Function, Block), event_mask: Value, mask: u32) -> Value {
    if mask == 0 {
        return bpush((c, b), (Opcode::Const, Type::I1), (Imm::Int(0), vec![]));
    }
    let mc = bpush(
        (c, b),
        (Opcode::Const, Type::I32),
        (Imm::Int(i64::from(mask)), vec![]),
    );
    let masked = bpush(
        (c, b),
        (Opcode::And, Type::I32),
        (Imm::None, vec![event_mask, mc]),
    );
    let zero = bpush((c, b), (Opcode::Const, Type::I32), (Imm::Int(0), vec![]));
    bpush(
        (c, b),
        (Opcode::Cmp, Type::I1),
        (Imm::Cond(Cond::Ne), vec![masked, zero]),
    )
}

/// Shared read-only context for emitting incremental horizon updates.
pub(super) struct BudgetEmitCtx<'a> {
    pub(super) state: &'a FillState,
    pub(super) plan: &'a BudgetSlicePlan,
    pub(super) event_mask: Value,
    pub(super) step: &'a BudgetStep,
}

// TRLC-LINKS: REQ-TC-959
/// Recomputes horizon `idx` with a short-circuit branch on `h.on_id` (`!on => BIG`, falling
/// through to `on_join` when inactive), stores `ep_new + j_i` into `k[hb + 1 + idx]`, and
/// returns `(j_i, on_join)`.
fn emit_recompute_horizon<F: FnMut(&mut Function, Value) -> R<()>>(
    fe: &mut FillEmit<'_, F>,
    start_blk: Block,
    (ctx, idx): (&BudgetEmitCtx<'_>, usize),
) -> R<(Value, Block)> {
    let h = &ctx.plan.horizons[idx];
    let hb = ctx.plan.horizon_base;
    let ep_new = ctx.step.ep_new;
    let mut local = ctx.state.cache.clone();
    let on_v = fe.em.emit_node(start_blk, &mut local, h.on_id)?;
    let big = bpush(
        (fe.em.c, start_blk),
        (Opcode::Const, Type::I32),
        (Imm::Int(BIG), vec![]),
    );
    let on_join = fe.em.c.add_block();
    let body_blk = fe.em.c.add_block();
    let j_param = fe.em.c.new_value(Type::I32);
    fe.em.c.block_mut(on_join).params.push(j_param);
    fe.em.c.block_mut(start_blk).term = Term::CondBr(
        on_v,
        Target {
            block: body_blk,
            args: Vec::new(),
        },
        Target {
            block: on_join,
            args: vec![big],
        },
    );
    let mut body_cache = local;
    let body_v = fe.em.emit_node(body_blk, &mut body_cache, h.body_id)?;
    fe.em.c.block_mut(body_blk).term = Term::Br(Target {
        block: on_join,
        args: vec![body_v],
    });
    let t_new = bpush(
        (fe.em.c, on_join),
        (Opcode::Add, Type::I32),
        (Imm::None, vec![ep_new, j_param]),
    );
    let ta = baddr((fe.em.c, on_join), (fe.k.0, i64::from(hb + 1 + idx as u32)));
    bstore((fe.em.c, on_join), (ta, t_new));
    Ok((j_param, on_join))
}

// TRLC-LINKS: REQ-TC-959
/// Loads `T_idx` in `exp_blk`, computes `rem = T_idx - ep_new`, and branches to `recomp_blk`
/// if expired (`rem <= 0`) or falls through to `join_blk(rem)`.
fn emit_horizon_expiry<F: FnMut(&mut Function, Value) -> R<()>>(
    fe: &mut FillEmit<'_, F>,
    (exp_blk, recomp_blk, join_blk): (Block, Block, Block),
    (ctx, idx): (&BudgetEmitCtx<'_>, usize),
) {
    let slot = i64::from(ctx.plan.horizon_base + 1 + idx as u32);
    let ta = baddr((fe.em.c, exp_blk), (fe.k.0, slot));
    let ti = bpush(
        (fe.em.c, exp_blk),
        (Opcode::Load, Type::I32),
        (Imm::None, vec![ta]),
    );
    let rem = bpush(
        (fe.em.c, exp_blk),
        (Opcode::Sub, Type::I32),
        (Imm::None, vec![ti, ctx.step.ep_new]),
    );
    let zero = bpush(
        (fe.em.c, exp_blk),
        (Opcode::Const, Type::I32),
        (Imm::Int(0), vec![]),
    );
    let expired = bpush(
        (fe.em.c, exp_blk),
        (Opcode::Cmp, Type::I1),
        (Imm::Cond(Cond::Le), vec![rem, zero]),
    );
    fe.em.c.block_mut(exp_blk).term = Term::CondBr(
        expired,
        Target {
            block: recomp_blk,
            args: Vec::new(),
        },
        Target {
            block: join_blk,
            args: vec![rem],
        },
    );
}

// TRLC-LINKS: REQ-TC-959
/// Emits one horizon update inside the slow path using a two-step check without `i1`
/// materialization: tests `dirty` first (skipping `T_i` load when dirty), then loads
/// `rem = T_i - ep_new` and keeps `rem` when positive.
fn emit_one_horizon<F: FnMut(&mut Function, Value) -> R<()>>(
    fe: &mut FillEmit<'_, F>,
    cur_blk: Block,
    (ctx, idx): (&BudgetEmitCtx<'_>, usize),
) -> R<(Value, Block)> {
    let Some(mask_i) = ctx.plan.horizons[idx].change_mask else {
        return emit_recompute_horizon(fe, cur_blk, (ctx, idx));
    };
    let br = |block| Target {
        block,
        args: Vec::new(),
    };
    let join_blk = fe.em.c.add_block();
    let recomp_blk = fe.em.c.add_block();
    let h_param = fe.em.c.new_value(Type::I32);
    fe.em.c.block_mut(join_blk).params.push(h_param);
    let exp_blk = if mask_i == 0 {
        cur_blk
    } else {
        let dirty = mask_dirty((fe.em.c, cur_blk), ctx.event_mask, mask_i);
        let eb = fe.em.c.add_block();
        fe.em.c.block_mut(cur_blk).term = Term::CondBr(dirty, br(recomp_blk), br(eb));
        eb
    };
    emit_horizon_expiry(fe, (exp_blk, recomp_blk, join_blk), (ctx, idx));
    let (j_val, end_blk) = emit_recompute_horizon(fe, recomp_blk, (ctx, idx))?;
    fe.em.c.block_mut(end_blk).term = Term::Br(Target {
        block: join_blk,
        args: vec![j_val],
    });
    Ok((h_param, join_blk))
}

// TRLC-LINKS: REQ-TC-959
/// Emits the slow path updating every horizon `T_i` as needed and storing `D = min_i h_i`.
fn emit_slow_horizons<F: FnMut(&mut Function, Value) -> R<()>>(
    fe: &mut FillEmit<'_, F>,
    mut cur_blk: Block,
    ctx: &BudgetEmitCtx<'_>,
) -> R<Block> {
    let mut acc: Option<Value> = None;
    for idx in 0..ctx.plan.horizons.len() {
        let (hv, nb) = emit_one_horizon(fe, cur_blk, (ctx, idx))?;
        cur_blk = nb;
        acc = Some(match acc {
            None => hv,
            Some(a) => bpush(
                (fe.em.c, cur_blk),
                (Opcode::Min, Type::I32),
                (Imm::None, vec![a, hv]),
            ),
        });
    }
    fe.store_targets(cur_blk, acc.unwrap(), &ctx.plan.budget_slots)?;
    Ok(cur_blk)
}

/// Pre-computed epoch advance `ep_new = E + step` and candidate decremented budget
/// `d_new = D - step` shared between the quiet fast-exit check and [`emit_incremental_budget`].
pub(super) struct BudgetStep {
    pub(super) ep_new: Value,
    pub(super) d_new: Option<Value>,
}

// TRLC-LINKS: REQ-TC-959
/// Advances the per-instance epoch `k[hb] += step` and, when `plan.all_mask` is `Some(_)`,
/// computes `d_new = D - step` for the fast-path / quiet-exit test without materializing `i1`.
pub(super) fn emit_budget_step<F: FnMut(&mut Function, Value) -> R<()>>(
    fe: &mut FillEmit<'_, F>,
    (cur_blk, step): (Block, Value),
    plan: &BudgetSlicePlan,
) -> R<BudgetStep> {
    let ep_a = baddr((fe.em.c, cur_blk), (fe.k.0, i64::from(plan.horizon_base)));
    let ep = bpush(
        (fe.em.c, cur_blk),
        (Opcode::Load, Type::I32),
        (Imm::None, vec![ep_a]),
    );
    let ep_new = bpush(
        (fe.em.c, cur_blk),
        (Opcode::Add, Type::I32),
        (Imm::None, vec![ep, step]),
    );
    bstore((fe.em.c, cur_blk), (ep_a, ep_new));
    let d_new = if plan.all_mask.is_some() {
        let da = bpart_word((fe.em.c, cur_blk), fe.k, plan.budget_slots[0])?;
        let cur_d = bpush(
            (fe.em.c, cur_blk),
            (Opcode::Load, Type::I32),
            (Imm::None, vec![da]),
        );
        let dn = bpush(
            (fe.em.c, cur_blk),
            (Opcode::Sub, Type::I32),
            (Imm::None, vec![cur_d, step]),
        );
        Some(dn)
    } else {
        None
    };
    Ok(BudgetStep { ep_new, d_new })
}

// TRLC-LINKS: REQ-TC-959
/// Emits the incremental segment-budget update using pre-computed `ctx.step` into `cur_blk`
/// with two-step deferred compares (no `i1` materialization): falls through to the O(1)
/// `D = d_new` fast path whenever `all_mask` is clear and `d_new > 0`.
pub(super) fn emit_incremental_budget<F: FnMut(&mut Function, Value) -> R<()>>(
    fe: &mut FillEmit<'_, F>,
    cur_blk: Block,
    ctx: &BudgetEmitCtx<'_>,
) -> R<Block> {
    let (Some(all_mask), Some(d_new)) = (ctx.plan.all_mask, ctx.step.d_new) else {
        return emit_slow_horizons(fe, cur_blk, ctx);
    };
    let br = |block| Target {
        block,
        args: Vec::new(),
    };
    let fast_blk = fe.em.c.add_block();
    let done_blk = fe.em.c.add_block();
    let slow_blk = fe.em.c.add_block();
    let exp_blk = if all_mask == 0 {
        cur_blk
    } else {
        let dirty = mask_dirty((fe.em.c, cur_blk), ctx.event_mask, all_mask);
        let eb = fe.em.c.add_block();
        fe.em.c.block_mut(cur_blk).term = Term::CondBr(dirty, br(slow_blk), br(eb));
        eb
    };
    let zero = bpush(
        (fe.em.c, exp_blk),
        (Opcode::Const, Type::I32),
        (Imm::Int(0), vec![]),
    );
    let expired = bpush(
        (fe.em.c, exp_blk),
        (Opcode::Cmp, Type::I1),
        (Imm::Cond(Cond::Le), vec![d_new, zero]),
    );
    fe.em.c.block_mut(exp_blk).term = Term::CondBr(expired, br(slow_blk), br(fast_blk));
    fe.store_targets(fast_blk, d_new, &ctx.plan.budget_slots)?;
    fe.em.c.block_mut(fast_blk).term = Term::Br(br(done_blk));
    let slow_end = emit_slow_horizons(fe, slow_blk, ctx)?;
    fe.em.c.block_mut(slow_end).term = Term::Br(br(done_blk));
    Ok(done_blk)
}
