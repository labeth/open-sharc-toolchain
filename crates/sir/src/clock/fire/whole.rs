// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Equation-driven fast-fire exact iteration for [`Form::Whole`] (docs/design/clocking.md
//! section 4.21, REQ-TC-952..954).

use super::super::bind::{
    coef_slot, defs, exact_attrs, exact_params, inst, load_elapsed, touched, Cx, Kernel, Routine,
    Scope, TableWord, R,
};
use super::super::expr::{Dag, Id, Key, Node};
use super::emit::{DagEmitter, EmitCache, OutsideDefs};
use super::fill::{fill_fast, fill_sliced, SliceFillCtx};
use super::plan::{
    partition_groups, promote_guarded_selects, specialize_dag, GuardGroup, PromotedEmit,
    PromotedSelect, SpecMemo,
};
use super::sched::{
    order_group_items, order_stage_items, schedule_uncond_and_war, GroupIndex, StageItems,
    UncondPlan,
};
use super::short::{plan_or_short, unwrap_or_root, OrEnv};
use super::slice::{RecordedOr, SlicePlan};
use super::{
    baddr, bkernel, bpart_word, bpush, bstore, guard_to_i1, is_computed_op, shadow_map_of,
    to_nonzero, walk_until,
};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Planned DAG, staged groups, promoted selects, and WAR schedule for `exact_whole_fast`.
pub(super) struct WholePlan {
    pub(super) dag: Dag,
    pub(super) stages: Vec<Vec<GuardGroup>>,
    promoted: BTreeMap<Id, PromotedSelect>,
    pub(super) plan: UncondPlan,
    outs: Vec<(Inst, Id, Id)>,
    pub(super) next: BTreeMap<Key, Id>,
    group_word_stage: BTreeMap<Key, (usize, usize)>,
    stop_base: BTreeSet<Id>,
    promoted_by_group: Vec<Vec<Vec<Id>>>,
}

// TRLC-LINKS: REQ-TC-952, REQ-TC-959
/// Whether `cx`'s non-shadow next-state equations or stream outputs contain an integer
/// `Div` or `Rem` (which forces fallback from `exact_whole_fast` to `exact_rest_fast`).
pub(super) fn has_int_div_or_rem_cx(cx: &Cx) -> bool {
    let shadow_map = shadow_map_of(cx.plan);
    let raw_next: BTreeMap<Key, Id> = cx
        .lf
        .next
        .iter()
        .filter(|(k, _)| !shadow_map.contains_key(*k))
        .map(|(k, v)| (k.clone(), *v))
        .collect();
    has_int_div_or_rem(cx, &raw_next)
}

// TRLC-LINKS: REQ-TC-952
/// Whether any node reachable from `raw_next` or `cx.lf.outs` is an integer `Div` or `Rem`.
fn has_int_div_or_rem(cx: &Cx, raw_next: &BTreeMap<Key, Id>) -> bool {
    let lf = cx.lf;
    let mut all_roots: Vec<Id> = raw_next.values().copied().collect();
    all_roots.extend(lf.outs.iter().flat_map(|o| [o.addr, o.val]));
    lf.dag.cone(&all_roots).into_iter().any(|n| {
        let int = lf.dag.ty(n) != Type::F32;
        lf.dag
            .as_op(n)
            .is_some_and(|(i, _)| int && matches!(i.op, Opcode::Div | Opcode::Rem))
    })
}

/// Stage/group indices computed by [`index_stages_and_promoted`].
type StageIndex = (
    BTreeMap<Key, (usize, usize)>,
    BTreeSet<Id>,
    Vec<Vec<Vec<Id>>>,
);

// TRLC-LINKS: REQ-TC-952
/// Collects `group_word_stage`, `stop_base`, and `promoted_by_group` indices from `stages`
/// and `promoted`.
fn index_stages_and_promoted(
    stages: &[Vec<GuardGroup>],
    promoted: &BTreeMap<Id, PromotedSelect>,
) -> StageIndex {
    let mut group_word_stage = BTreeMap::new();
    let mut stop_base = BTreeSet::new();
    for (s, sg) in stages.iter().enumerate() {
        for (gi, g) in sg.iter().enumerate() {
            g.words.iter().for_each(|w| {
                stop_base.insert(w.orig);
                group_word_stage.insert(w.key.clone(), (s, gi));
            });
        }
    }
    let mut promoted_by_group: Vec<Vec<Vec<Id>>> =
        stages.iter().map(|sg| vec![Vec::new(); sg.len()]).collect();
    for p in promoted.values() {
        stop_base.insert(p.sel);
        promoted_by_group[p.stage][p.group].push(p.sel);
    }
    (group_word_stage, stop_base, promoted_by_group)
}

// TRLC-LINKS: REQ-TC-952, REQ-TC-1005
/// The loop's outputs, specialized in `dag`: for the rest of a call guard (`rest`) without
/// those the hot iteration stored.
fn spec_outs(cx: &Cx, (dag, memo): (&mut Dag, &mut SpecMemo), rest: bool) -> Vec<(Inst, Id, Id)> {
    let hot_outs: BTreeSet<(Id, Id)> = match rest {
        true => cx.plan.outs.iter().copied().collect(),
        false => BTreeSet::new(),
    };
    let outs = cx
        .lf
        .outs
        .iter()
        .filter(|o| !hot_outs.contains(&(o.addr, o.val)));
    outs.map(|o| {
        let addr = specialize_dag((&mut *dag, &mut *memo), o.addr, None);
        (
            o.store.clone(),
            addr,
            specialize_dag((&mut *dag, &mut *memo), o.val, None),
        )
    })
    .collect()
}

impl WholePlan {
    // TRLC-LINKS: REQ-TC-952
    /// Builds the equation plan for `cx`, returning `None` if an integer `Div`/`Rem` is
    /// present so the caller can fall back to the cloned-CFG form.
    fn build(cx: &Cx, rest: Option<&RestSeed>) -> Option<Self> {
        let lf = cx.lf;
        let shadow_map = shadow_map_of(cx.plan);
        let raw_next: BTreeMap<Key, Id> = lf
            .next
            .iter()
            .filter(|(k, _)| !shadow_map.contains_key(*k))
            .map(|(k, v)| (k.clone(), *v))
            .collect();
        if has_int_div_or_rem(cx, &raw_next) {
            return None;
        }
        let mut dag = lf.dag.clone();
        let mut spec_memo = BTreeMap::new();
        let next: BTreeMap<Key, Id> = raw_next
            .into_iter()
            .map(|(k, n)| (k, specialize_dag((&mut dag, &mut spec_memo), n, None)))
            .collect();
        let outs = spec_outs(cx, (&mut dag, &mut spec_memo), rest.is_some());
        let (stages, mut uncond) = partition_groups((&mut dag, &mut spec_memo), &next);
        // The rest of a call guard: a word the hot iteration stored with its exact value
        // is not stored again (its value is read from the word, [`RestSeed`]).
        if let Some(r) = rest {
            uncond.retain(|(k, _)| !r.same.contains(k));
        }
        let promoted =
            promote_guarded_selects((&mut dag, &mut spec_memo), &stages, (&uncond, &outs));
        let plan = schedule_uncond_and_war((&dag, &stages), &promoted, (&uncond, &outs));
        let (group_word_stage, stop_base, promoted_by_group) =
            index_stages_and_promoted(&stages, &promoted);
        Some(Self {
            dag,
            stages,
            promoted,
            plan,
            outs,
            next,
            group_word_stage,
            stop_base,
            promoted_by_group,
        })
    }

    // TRLC-LINKS: REQ-TC-952
    /// Shared group lookup view for WAR/RAW ordering helpers.
    fn group_index(&self) -> GroupIndex<'_> {
        GroupIndex {
            promoted: &self.promoted,
            group_word_stage: &self.group_word_stage,
        }
    }
}

/// Mutable IR function and outside-value definer separated from cache state for borrowing.
struct WholeIr<'a> {
    c: Function,
    outside: OutsideDefs<'a>,
    cx: &'a Cx<'a>,
    dag: &'a Dag,
}

/// Cross-stage state maps held during `exact_whole_fast` emission.
struct WholeState {
    saved_prev: BTreeMap<Key, Value>,
    stored_word: BTreeMap<Id, Key>,
    promoted_emit: BTreeMap<Id, PromotedEmit>,
    post_vals: BTreeMap<Key, Value>,
    prev_stage_guards: BTreeSet<Id>,
    empty_shadow: BTreeMap<Key, Key>,
    empty_post: BTreeMap<Key, Value>,
    promoted_slots: BTreeMap<Id, Value>,
    recorded_ors: Vec<RecordedOr>,
}

/// Where in `WholeBuilder`'s staged emission un-fused lazy words must be committed before
/// their first read or conditional store (REQ-TC-942).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CommitAt {
    /// Before stage `s`'s unconditional SCCs and stage guards.
    Uncond(usize),
    /// After stage `s`'s unconditional SCCs and guards, before its guarded groups.
    Groups(usize),
    /// After all stages, right before `fill_fast`.
    Fill,
}

/// Partition of lazy counters and latches for `exact_whole_fast` (REQ-TC-942): counters
/// stored unconditionally are fused into DAG emission (`Prev(k) -> load + elapsed`,
/// `Add(Prev(k), 1) -> load + (elapsed + 1)`); remaining words are committed via a cold
/// `elapsed > 0` branch right before their earliest touch point (or folded into the else-arm
/// of a single owning guarded group when every un-fused word is overwritten by that group
/// without reading its prior value).
struct LazyPlan {
    fused_counters: BTreeSet<Key>,
    unfused_counters: Vec<Key>,
    unfused_latches: Vec<(Key, Id)>,
    commit_at: Option<CommitAt>,
    /// Stage `s` whose single guarded group overwrites every un-fused word without reading
    /// any of them, allowing the `elapsed > 0` commit to live on that group's else-edge.
    fold_else_stage: Option<usize>,
}

impl LazyPlan {
    // TRLC-LINKS: REQ-TC-942
    /// An empty lazy plan for loops without lazy counters or latches.
    fn empty() -> Self {
        Self {
            fused_counters: BTreeSet::new(),
            unfused_counters: Vec::new(),
            unfused_latches: Vec::new(),
            commit_at: None,
            fold_else_stage: None,
        }
    }

    // TRLC-LINKS: REQ-TC-942
    /// Splits `cx.plan.lazy_counters` into unconditionally-stored (fused) and remaining
    /// (unfused) counters.
    fn partition_counters(cx: &Cx, uncond_keys: &BTreeSet<Key>) -> (BTreeSet<Key>, Vec<Key>) {
        let mut fused = BTreeSet::new();
        let mut unfused = Vec::new();
        for k in &cx.plan.lazy_counters {
            if uncond_keys.contains(k) {
                fused.insert(k.clone());
            } else {
                unfused.push(k.clone());
            }
        }
        (fused, unfused)
    }

    // TRLC-LINKS: REQ-TC-942
    /// Partitions `cx.plan`'s lazy words against `wp` and finds the earliest stage point
    /// where any un-fused lazy word is read or conditionally stored.
    fn build(cx: &Cx, wp: &WholePlan) -> Self {
        if !cx.plan.has_lazy() {
            return Self::empty();
        }
        let uncond_keys: BTreeSet<Key> = wp
            .plan
            .by_stage
            .iter()
            .flat_map(|stage| stage.iter().map(|(k, _)| k.clone()))
            .collect();
        let (fused_counters, unfused_counters) = Self::partition_counters(cx, &uncond_keys);
        let all_prev = Self::all_prev_reads(wp);
        let unfused_latches: Vec<(Key, Id)> = cx
            .plan
            .lazy_latches
            .iter()
            .filter(|(k, _)| !uncond_keys.contains(k) || all_prev.contains(k))
            .cloned()
            .collect();
        let unfused_keys: BTreeSet<Key> = unfused_counters
            .iter()
            .cloned()
            .chain(unfused_latches.iter().map(|(k, _)| k.clone()))
            .collect();
        let commit_at = (!unfused_keys.is_empty()).then(|| Self::earliest_touch(wp, &unfused_keys));
        let fold_else_stage = match commit_at {
            Some(CommitAt::Groups(s)) if Self::can_fold_else(wp, s, &unfused_keys) => Some(s),
            _ => None,
        };
        Self {
            fused_counters,
            unfused_counters,
            unfused_latches,
            commit_at,
            fold_else_stage,
        }
    }

    // TRLC-LINKS: REQ-TC-942
    /// Whether stage `s` has a single guarded group that overwrites every key in `unfused`
    /// without reading any of them (and without `stage_pre_saved[s]` reading them), so the
    /// `elapsed > 0` commit is dead on the active arm and can sit on the group's else-edge.
    fn can_fold_else(wp: &WholePlan, s: usize, unfused: &BTreeSet<Key>) -> bool {
        if wp.stages[s].len() != 1 {
            return false;
        }
        if wp.plan.stage_pre_saved[s]
            .iter()
            .any(|k| unfused.contains(k))
        {
            return false;
        }
        let g = &wp.stages[s][0];
        let written: BTreeSet<&Key> = g.words.iter().map(|w| &w.key).collect();
        if !unfused.iter().all(|k| written.contains(k)) {
            return false;
        }
        let mut roots: Vec<Id> = g.words.iter().map(|w| w.val).collect();
        for sel in &wp.promoted_by_group[s][0] {
            let p = &wp.promoted[sel];
            roots.extend([p.active, p.inactive]);
        }
        !Self::cone_reads(&wp.dag, &roots, unfused)
    }

    // TRLC-LINKS: REQ-TC-942
    /// Collects every `Key` read via `Node::Prev(k)` anywhere in `wp`.
    fn all_prev_reads(wp: &WholePlan) -> BTreeSet<Key> {
        let mut roots: Vec<Id> = wp
            .plan
            .by_stage
            .iter()
            .flat_map(|st| st.iter().map(|(_, n)| *n))
            .collect();
        for sg in &wp.stages {
            for g in sg {
                roots.push(g.guard.node());
                roots.extend(g.words.iter().map(|w| w.val));
            }
        }
        for p in wp.promoted.values() {
            roots.extend([p.active, p.inactive]);
        }
        roots.extend(wp.outs.iter().flat_map(|(_, a, v)| [*a, *v]));
        wp.dag
            .cone(&roots)
            .into_iter()
            .filter_map(|id| match wp.dag.node(id) {
                Node::Prev(k) => Some(k.clone()),
                _ => None,
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-942
    /// Whether `wp.dag.cone(roots)` reads any key in `keys` via `Node::Prev`.
    fn cone_reads(dag: &Dag, roots: &[Id], keys: &BTreeSet<Key>) -> bool {
        if keys.is_empty() || roots.is_empty() {
            return false;
        }
        dag.cone(roots)
            .into_iter()
            .any(|id| matches!(dag.node(id), Node::Prev(k) if keys.contains(k)))
    }

    // TRLC-LINKS: REQ-TC-942
    /// DAG roots evaluated during stage `s`'s unconditional SCCs, stage guards, and stream
    /// outputs.
    fn stage_uncond_roots(wp: &WholePlan, s: usize) -> Vec<Id> {
        let mut roots: Vec<Id> = wp.plan.by_stage[s].iter().map(|(_, n)| *n).collect();
        if s < wp.stages.len() {
            roots.extend(wp.stages[s].iter().map(|g| g.guard.node()));
        } else {
            roots.extend(wp.outs.iter().flat_map(|(_, a, v)| [*a, *v]));
        }
        roots
    }

    // TRLC-LINKS: REQ-TC-942
    /// Whether any guarded group in stage `s` conditionally stores or reads a key in `unfused`.
    fn stage_groups_touch(wp: &WholePlan, s: usize, unfused: &BTreeSet<Key>) -> bool {
        let writes_key = wp.stages[s]
            .iter()
            .any(|g| g.words.iter().any(|w| unfused.contains(&w.key)));
        if writes_key {
            return true;
        }
        let mut roots: Vec<Id> = wp.stages[s]
            .iter()
            .flat_map(|g| g.words.iter().map(|w| w.val))
            .collect();
        for sel in wp.promoted_by_group[s].iter().flatten() {
            let p = &wp.promoted[sel];
            roots.extend([p.active, p.inactive]);
        }
        Self::cone_reads(&wp.dag, &roots, unfused)
    }

    // TRLC-LINKS: REQ-TC-942
    /// Finds the earliest emission point in `wp` that reads or conditionally stores any key
    /// in `unfused`.
    fn earliest_touch(wp: &WholePlan, unfused: &BTreeSet<Key>) -> CommitAt {
        let ns = wp.stages.len();
        for s in 0..=ns {
            let uroots = Self::stage_uncond_roots(wp, s);
            if Self::cone_reads(&wp.dag, &uroots, unfused) {
                return CommitAt::Uncond(s);
            }
            if s < ns && Self::stage_groups_touch(wp, s, unfused) {
                return CommitAt::Groups(s);
            }
        }
        CommitAt::Fill
    }
}

impl<'a> WholeIr<'a> {
    // TRLC-LINKS: REQ-TC-952, REQ-TC-942
    /// Creates a [`DagEmitter`] over `self`, read-only `state`, and fused lazy counter info.
    fn emitter<'b>(
        &'b mut self,
        state: &'b WholeState,
        lazy_counters: &'b BTreeSet<Key>,
        lazy_vals: Option<(Value, Value)>,
    ) -> DagEmitter<'b, impl FnMut(&mut Function, Value) -> R<()> + use<'a, 'b>> {
        let outside = &mut self.outside;
        DagEmitter {
            c: &mut self.c,
            cx: self.cx,
            dag: self.dag,
            shadow_map: &state.empty_shadow,
            saved_prev: &state.saved_prev,
            stored_word: &state.stored_word,
            post_vals: &state.empty_post,
            promoted_emit: &state.promoted_emit,
            lazy_counters,
            lazy_vals,
            define_outside: move |c: &mut Function, v: Value| outside.define(c, v),
        }
    }
}

/// Staged IR builder for [`exact_whole_fast`].
struct WholeBuilder<'a> {
    ir: WholeIr<'a>,
    state: WholeState,
    wp: &'a WholePlan,
    lazy: LazyPlan,
    env_ptr: Value,
    kernel: Value,
    body_start: Block,
    cur_blk: Block,
    base: EmitCache,
    elapsed_val: Option<Value>,
    step_val: Option<Value>,
    commit_pm: Option<Value>,
    slice_plan: Option<SlicePlan>,
    event_mask: Option<Value>,
    /// The rest of a call guard: the frame of the words kept as the iteration found them.
    frame: Option<RestFrame>,
}

/// Pending instance-word and promoted-slot stores accumulated for one guarded group SCC.
type GroupStores<'a> = (&'a mut Vec<(Key, Value)>, &'a mut Vec<(Value, Value)>);

/// The unconditional words, guarded groups, and stream outputs belonging to one stage.
type StageSlices<'a> = (&'a [(Key, Id)], &'a [GuardGroup], &'a [(Inst, Id, Id)]);

/// Pending stores accumulated while emitting one stage SCC.
#[derive(Default)]
struct StageCompOut {
    stores: Vec<(Key, Id, Value)>,
    outs: Vec<(Inst, Value, Value)>,
}

impl WholeState {
    // TRLC-LINKS: REQ-TC-952
    /// Initializes empty cross-stage state maps with preallocated `promoted_slots`.
    fn new(promoted_slots: BTreeMap<Id, Value>) -> Self {
        Self {
            saved_prev: BTreeMap::new(),
            stored_word: BTreeMap::new(),
            promoted_emit: BTreeMap::new(),
            post_vals: BTreeMap::new(),
            prev_stage_guards: BTreeSet::new(),
            empty_shadow: BTreeMap::new(),
            empty_post: BTreeMap::new(),
            promoted_slots,
            recorded_ors: Vec::new(),
        }
    }
}

// TRLC-LINKS: REQ-TC-952
/// Appends placed-kernel pointer offset calculation to `entry` when `cx.place` is set.
fn init_placed_kernel(
    c: &mut Function,
    entry: &mut Vec<Inst>,
    (inst_v, kernel, place): (Value, Value, Option<u32>),
) {
    let Some(base) = place else { return };
    let off = c.new_value(Type::I32);
    entry.push(inst(
        (off, Type::I32),
        Opcode::Const,
        (Imm::Int(i64::from(base)), vec![]),
    ));
    entry.push(inst(
        (kernel, Type::Ptr(Space::Dm)),
        Opcode::PtrAdd,
        (Imm::None, vec![inst_v, off]),
    ));
}

// TRLC-LINKS: REQ-TC-952
/// Creates the empty SIR function (with block 0) for [`WholeBuilder`].
fn init_whole_func(f: &Function, cx: &Cx, name: &str) -> Function {
    let mut c = Function {
        name: name.to_string(),
        sig: Sig {
            params: Vec::new(),
            ret: None,
            variadic: false,
        },
        attrs: exact_attrs(f, cx.inst),
        values: f.values.clone(),
        blocks: Vec::new(),
    };
    c.add_block();
    c
}

impl<'a> WholeBuilder<'a> {
    // TRLC-LINKS: REQ-TC-952, REQ-TC-942
    /// Initializes the SIR function, block 0 prologue values, and promoted select stack slots.
    fn new((f, cx): (&'a Function, &'a Cx<'a>), wp: &'a WholePlan, name: &str) -> Self {
        let mut c = init_whole_func(f, cx, name);
        let env_ptr = c.new_value(Type::Ptr(Space::Dm));
        let kernel = c.new_value(Type::Ptr(Space::Dm));
        let mut outside = OutsideDefs {
            cx,
            scope: Scope {
                f,
                body: &cx.lf.l.body,
                defs: defs(f),
            },
            env: env_ptr,
            kernel,
            handed: Vec::new(),
            done: BTreeSet::new(),
            entry: Vec::new(),
        };
        init_placed_kernel(&mut c, &mut outside.entry, (cx.inst, kernel, cx.place));
        let promoted_slots = Self::alloc_promoted_slots(&mut c, &mut outside.entry, &wp.promoted);
        let body_start = c.add_block();
        let lazy = LazyPlan::build(cx, wp);
        let slice_plan = cx.fire.slice.then(|| SlicePlan::build(cx, wp));
        Self {
            ir: WholeIr {
                c,
                outside,
                cx,
                dag: &wp.dag,
            },
            state: WholeState::new(promoted_slots),
            wp,
            lazy,
            env_ptr,
            kernel,
            body_start,
            cur_blk: body_start,
            base: EmitCache::default(),
            elapsed_val: None,
            step_val: None,
            commit_pm: None,
            slice_plan,
            event_mask: None,
            frame: None,
        }
    }

    // TRLC-LINKS: REQ-TC-942
    /// Loads `k[elapsed_word]` into `self.cur_blk` on first main-line need and caches it.
    fn ensure_main_el(&mut self) -> R<Value> {
        if let Some(el) = self.elapsed_val {
            return Ok(el);
        }
        let el_word = self
            .ir
            .cx
            .elapsed_word
            .ok_or("a tracked kernel without an elapsed word")?;
        let el = load_elapsed(
            (&mut self.ir.c, self.cur_blk.0 as usize),
            (self.kernel, el_word),
        );
        self.elapsed_val = Some(el);
        Ok(el)
    }

    // TRLC-LINKS: REQ-TC-942
    /// Ensures `(elapsed, elapsed + 1)` are available in `self.cur_blk` and cached.
    fn ensure_main_step(&mut self) -> R<(Value, Value)> {
        let el = self.ensure_main_el()?;
        if let Some(step) = self.step_val {
            return Ok((el, step));
        }
        let one = bpush(
            (&mut self.ir.c, self.cur_blk),
            (Opcode::Const, Type::I32),
            (Imm::Int(1), vec![]),
        );
        let step = bpush(
            (&mut self.ir.c, self.cur_blk),
            (Opcode::Add, Type::I32),
            (Imm::None, vec![el, one]),
        );
        self.step_val = Some(step);
        Ok((el, step))
    }

    // TRLC-LINKS: REQ-TC-942
    /// Emits `c += el` stores for every unfused lazy counter into `commit_blk`.
    fn emit_unfused_counters(&mut self, commit_blk: Block, el: Value) {
        let inst_v = self.ir.cx.inst;
        for k in &self.lazy.unfused_counters {
            let a = baddr((&mut self.ir.c, commit_blk), (inst_v, k.1));
            let cur = bpush(
                (&mut self.ir.c, commit_blk),
                (Opcode::Load, Type::I32),
                (Imm::None, vec![a]),
            );
            let next = bpush(
                (&mut self.ir.c, commit_blk),
                (Opcode::Add, Type::I32),
                (Imm::None, vec![cur, el]),
            );
            bstore((&mut self.ir.c, commit_blk), (a, next));
            self.base.words.remove(k);
        }
    }

    // TRLC-LINKS: REQ-TC-942
    /// Resolves the kernel handle for committing unfused latches in `commit_blk` (loading the
    /// PM part pointer only when at least one unfused latch lives in PM).
    fn unfused_latch_kernel(&mut self, commit_blk: Block, tables: &[TableWord]) -> Kernel {
        let cx = self.ir.cx;
        let need_pm = self.lazy.unfused_latches.iter().any(|&(_, word_id)| {
            matches!(cx.plan.dag.node(word_id), Node::Word(ix) if coef_slot(tables, *ix).is_ok_and(|(_, pm)| pm))
        });
        if !need_pm {
            return (self.kernel, None);
        }
        let kk = bkernel((&mut self.ir.c, commit_blk), (cx, self.kernel));
        self.commit_pm = kk.1.map(|p| p.0);
        kk
    }

    // TRLC-LINKS: REQ-TC-942
    /// Emits `w = k[coef]` stores for every unfused lazy latch into `commit_blk`.
    fn emit_unfused_latches(&mut self, commit_blk: Block, tables: &[TableWord]) -> R<()> {
        if self.lazy.unfused_latches.is_empty() {
            return Ok(());
        }
        let kk = self.unfused_latch_kernel(commit_blk, tables);
        let cx = self.ir.cx;
        for (k, word_id) in &self.lazy.unfused_latches {
            let Node::Word(ix) = *cx.plan.dag.node(*word_id) else {
                return Err("lazy latch is not a carried word".into());
            };
            let slot = coef_slot(tables, ix)?;
            let src = bpart_word((&mut self.ir.c, commit_blk), kk, slot)?;
            let ty = cx.lf.word_ty[k];
            let val = bpush(
                (&mut self.ir.c, commit_blk),
                (Opcode::Load, ty),
                (Imm::None, vec![src]),
            );
            let dst = baddr((&mut self.ir.c, commit_blk), (cx.inst, k.1));
            bstore((&mut self.ir.c, commit_blk), (dst, val));
            self.base.words.remove(k);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-942, REQ-TC-958
    /// Emits the body instructions of committing `unfused_counters` and `unfused_latches`
    /// into `commit_blk`, using `el`, and branches to `cont_blk` with `cont_args`.
    fn fill_unfused_commit_blk(
        &mut self,
        (commit_blk, cont_blk): (Block, Block),
        (el, cont_args): (Value, Vec<Value>),
        tables: &[TableWord],
    ) -> R<()> {
        self.emit_unfused_counters(commit_blk, el);
        self.emit_unfused_latches(commit_blk, tables)?;
        self.ir.c.block_mut(commit_blk).term = Term::Br(Target {
            block: cont_blk,
            args: cont_args,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-942
    /// Emits a cold (`prob = Some(1)`) `elapsed > 0` branch committing any un-fused lazy
    /// counters and lazy latches before their first read or conditional store.
    fn emit_unfused_commit(&mut self, tables: &[TableWord]) -> R<()> {
        if self.lazy.unfused_counters.is_empty() && self.lazy.unfused_latches.is_empty() {
            return Ok(());
        }
        let el = self.ensure_main_el()?;
        let zero = bpush(
            (&mut self.ir.c, self.cur_blk),
            (Opcode::Const, Type::I32),
            (Imm::Int(0), vec![]),
        );
        let gt = bpush(
            (&mut self.ir.c, self.cur_blk),
            (Opcode::Cmp, Type::I1),
            (Imm::Cond(Cond::Gt), vec![el, zero]),
        );
        self.ir.c.block_mut(self.cur_blk).prob = Some(1);
        let commit_blk = self.ir.c.add_block();
        let cont_blk = self.ir.c.add_block();
        let br = |block| Target {
            block,
            args: Vec::new(),
        };
        self.ir.c.block_mut(self.cur_blk).term = Term::CondBr(gt, br(commit_blk), br(cont_blk));
        self.fill_unfused_commit_blk((commit_blk, cont_blk), (el, Vec::new()), tables)?;
        self.cur_blk = cont_blk;
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-952
    /// Allocates one 1-word stack slot in block 0 for each promoted guarded select.
    fn alloc_promoted_slots(
        c: &mut Function,
        entry: &mut Vec<Inst>,
        promoted: &BTreeMap<Id, PromotedSelect>,
    ) -> BTreeMap<Id, Value> {
        let mut slots = BTreeMap::new();
        for &sel in promoted.keys() {
            let slot = c.new_value(Type::Ptr(Space::Dm));
            entry.push(inst(
                (slot, Type::Ptr(Space::Dm)),
                Opcode::Stack,
                (Imm::Int(1), vec![]),
            ));
            slots.insert(sel, slot);
        }
        slots
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942
    /// Saves the pre-iteration value of `k` into `saved_prev` if not already saved (adding
    /// `elapsed` for a fused lazy counter so downstream `Prev(k)` reads stay committed).
    fn save_key_prev(&mut self, k: &Key) -> R<()> {
        if self.state.saved_prev.contains_key(k) {
            return Ok(());
        }
        let sv = match self.base.words.get(k) {
            Some(&v) => v,
            None => {
                let ty = self.ir.cx.lf.word_ty[k];
                let a = baddr((&mut self.ir.c, self.cur_blk), (self.ir.cx.inst, k.1));
                bpush(
                    (&mut self.ir.c, self.cur_blk),
                    (Opcode::Load, ty),
                    (Imm::None, vec![a]),
                )
            }
        };
        let sv = if self.lazy.fused_counters.contains(k) {
            let el = self
                .elapsed_val
                .ok_or("fused lazy counter elapsed not loaded")?;
            bpush(
                (&mut self.ir.c, self.cur_blk),
                (Opcode::Add, Type::I32),
                (Imm::None, vec![sv, el]),
            )
        } else {
            sv
        };
        self.state.saved_prev.insert(k.clone(), sv);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942
    /// Emits a plain DAG node `n` in `self.cur_blk` without `Or` short-circuiting.
    fn emit_stage_plain(&mut self, n: Id) -> R<Value> {
        let lazy_vals = self.elapsed_val.zip(self.step_val);
        let mut em = self
            .ir
            .emitter(&self.state, &self.lazy.fused_counters, lazy_vals);
        em.emit_node(self.cur_blk, &mut self.base, n)
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942, REQ-TC-981
    /// Emits DAG node `n` with `Or`-chain short-circuiting (and sliced recording when
    /// enabled), advancing `self.cur_blk`.
    fn emit_stage_node(&mut self, n: Id) -> R<(Value, Option<RecordedOr>)> {
        let slice = self.ir.cx.fire.slice;
        let lazy_vals = self.elapsed_val.zip(self.step_val);
        let mut em = self
            .ir
            .emitter(&self.state, &self.lazy.fused_counters, lazy_vals);
        if slice {
            let (v, nb, r) = em.emit_node_or_short_sliced(self.cur_blk, &mut self.base, n)?;
            self.cur_blk = nb;
            return Ok((v, r));
        }
        let (v, nb) = em.emit_node_or_short(self.cur_blk, &mut self.base, n)?;
        self.cur_blk = nb;
        Ok((v, None))
    }

    // TRLC-LINKS: REQ-TC-958, REQ-TC-980, REQ-TC-981
    /// Prunes gate reuse hints whose keys may still be written from stage `s` onwards, and
    /// appends `r` to `self.state.recorded_ors`.
    fn record_stage_or(&mut self, s: usize, mut r: RecordedOr) {
        let written = self.written_from_stage(s);
        if r.any_gate_nz
            .as_ref()
            .is_some_and(|(ks, _)| ks.iter().any(|k| written.contains(k)))
        {
            r.any_gate_nz = None;
        }
        if r.any_gate_raw
            .as_ref()
            .is_some_and(|(ks, _, _)| ks.iter().any(|k| written.contains(k)))
        {
            r.any_gate_raw = None;
        }
        self.state.recorded_ors.push(r);
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942
    /// Emits one item `u` (word, stage guard, or stream output) of a stage SCC.
    fn emit_stage_item(
        &mut self,
        (s, u): (usize, usize),
        guard_vals: &mut [Option<Value>],
        out: &mut StageCompOut,
    ) -> R<()> {
        let (words, guards, outs) = self.stage_slices(s);
        let rec = if u < words.len() {
            let (k, n) = (words[u].0.clone(), words[u].1);
            let (v, r) = self.emit_stage_node(n)?;
            out.stores.push((k, n, v));
            r
        } else if u < words.len() + guards.len() {
            let gi = u - words.len();
            let gn = guards[gi].guard.node();
            let (gv, r) = self.emit_stage_node(gn)?;
            guard_vals[gi] = Some(gv);
            r
        } else {
            let (st, addr, val) = outs[u - words.len() - guards.len()].clone();
            let av = self.emit_stage_plain(addr)?;
            let (vv, r) = self.emit_stage_node(val)?;
            out.outs.push((st, av, vv));
            r
        };
        if let Some(r) = rec {
            self.record_stage_or(s, r);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942
    /// Emits and commits one WAR/RAW SCC `comp` of stage `s`.
    fn emit_stage_comp(
        &mut self,
        (s, keep_post): (usize, bool),
        comp: Vec<usize>,
        guard_vals: &mut [Option<Value>],
    ) -> R<()> {
        let mut out = StageCompOut::default();
        for u in comp {
            self.emit_stage_item((s, u), guard_vals, &mut out)?;
        }
        for (k, _, _) in &out.stores {
            if self.wp.plan.uncond_lazy_saved.contains(k) {
                self.save_key_prev(k)?;
            }
        }
        self.commit_stage_stores(out, keep_post);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-952
    /// Stores one computed word `(k, n, v)` into `cur_blk` and updates stage caches.
    fn commit_one_word(&mut self, (k, n, v): (Key, Id, Value), keep_post: bool) {
        let a = baddr((&mut self.ir.c, self.cur_blk), (self.ir.cx.inst, k.1));
        bstore((&mut self.ir.c, self.cur_blk), (a, v));
        if is_computed_op(&self.wp.dag, n) {
            self.state.stored_word.entry(n).or_insert_with(|| k.clone());
        }
        self.base.words.insert(k.clone(), v);
        if keep_post {
            self.state.post_vals.insert(k, v);
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// Stores the computed words and stream outputs of one stage SCC into `cur_blk`.
    fn commit_stage_stores(&mut self, out: StageCompOut, keep_post: bool) {
        for item in out.stores {
            self.commit_one_word(item, keep_post);
        }
        for (st, av, vv) in out.outs {
            self.ir.c.block_mut(self.cur_blk).insts.push(Inst {
                result: None,
                ty: None,
                args: vec![av, vv],
                ..st
            });
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// Stores zero into each promoted select stack slot owned by stage `s`.
    fn init_promoted_slots(&mut self, s: usize) {
        let mut zero_by_ty: Vec<(Type, Value)> = Vec::new();
        for &sel in self.wp.promoted_by_group[s].iter().flatten() {
            let ty = self.wp.promoted[&sel].ty;
            let z = match zero_by_ty.iter().find(|&&(t, _)| t == ty) {
                Some(&(_, v)) => v,
                None => {
                    let v = bpush(
                        (&mut self.ir.c, self.cur_blk),
                        (Opcode::Const, ty),
                        (Imm::Int(0), vec![]),
                    );
                    zero_by_ty.push((ty, v));
                    v
                }
            };
            bstore(
                (&mut self.ir.c, self.cur_blk),
                (self.state.promoted_slots[&sel], z),
            );
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// Inserts stage guard `g` (and any short-circuited OR-terms) into `stage_val`.
    fn insert_guard_stage_vals(
        &self,
        stage_val: &mut BTreeMap<Id, Value>,
        (g, gv): (&GuardGroup, Value),
    ) {
        let gn = g.guard.node();
        stage_val.insert(gn, gv);
        let root = unwrap_or_root(&self.wp.dag, gn);
        if let Some(&rv) = self.base.vals.get(&root) {
            stage_val.insert(root, rv);
        }
        let empty = BTreeMap::new();
        let env = OrEnv {
            dag: &self.wp.dag,
            vals: &empty,
            stored: &self.state.stored_word,
            promoted: &self.state.promoted_emit,
        };
        let Some(or_plan) = plan_or_short(&env, root) else {
            return;
        };
        for t in or_plan {
            if let Some(&tv) = self.base.vals.get(&t.id) {
                stage_val.insert(t.id, tv);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// Builds the `stage_val` cache and `stop_body` set carried into stage `s` group bodies.
    fn stage_body_env(
        &self,
        stage_guards: &[GuardGroup],
        guard_vals: &[Value],
    ) -> (BTreeMap<Id, Value>, BTreeSet<Id>) {
        let mut stage_val: BTreeMap<Id, Value> = self
            .base
            .vals
            .iter()
            .filter(|(id, _)| self.wp.plan.kept_guards.contains(id))
            .map(|(&id, &v)| (id, v))
            .collect();
        for (g, &gv) in stage_guards.iter().zip(guard_vals) {
            self.insert_guard_stage_vals(&mut stage_val, (g, gv));
        }
        let mut stop_body = self.wp.stop_base.clone();
        stop_body.extend(self.state.stored_word.keys().copied());
        stop_body.extend(self.state.prev_stage_guards.iter().copied());
        for g in stage_guards {
            if is_computed_op(&self.wp.dag, g.guard.node()) {
                stop_body.insert(g.guard.node());
            }
        }
        (stage_val, stop_body)
    }

    // TRLC-LINKS: REQ-TC-952
    /// Computes the `i1` disjunction across `stage_guards` (length >= 2) into `cur_blk`.
    fn emit_summary_any_i1(&mut self, stage_guards: &[GuardGroup], guard_vals: &[Value]) -> Value {
        let all_i32_nz = stage_guards.iter().all(|g| {
            matches!(
                g.guard,
                super::plan::GuardKey::Nz(id)
                    if matches!(self.wp.dag.ty(id), Type::I32 | Type::U32)
            )
        });
        if all_i32_nz {
            let ty = self.wp.dag.ty(stage_guards[0].guard.node());
            let mut acc = guard_vals[0];
            for &gv in &guard_vals[1..] {
                acc = bpush(
                    (&mut self.ir.c, self.cur_blk),
                    (Opcode::Or, ty),
                    (Imm::None, vec![acc, gv]),
                );
            }
            return to_nonzero((&mut self.ir.c, self.cur_blk), (acc, ty));
        }
        let ty0 = self.wp.dag.ty(stage_guards[0].guard.node());
        let mut acc = guard_to_i1(
            (&mut self.ir.c, self.cur_blk),
            (guard_vals[0], ty0),
            stage_guards[0].guard,
        );
        for (g, &gv) in stage_guards[1..].iter().zip(&guard_vals[1..]) {
            let ty = self.wp.dag.ty(g.guard.node());
            let ci = guard_to_i1((&mut self.ir.c, self.cur_blk), (gv, ty), g.guard);
            acc = bpush(
                (&mut self.ir.c, self.cur_blk),
                (Opcode::Or, Type::I1),
                (Imm::None, vec![acc, ci]),
            );
        }
        acc
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-958
    /// Wraps stage `s` guarded groups in a summary OR-guard bypassing to `stage_done`.
    fn emit_summary_guard(
        &mut self,
        stage_guards: &[GuardGroup],
        guard_vals: &[Value],
        stage_done: Block,
    ) {
        let any_i1 = self.emit_summary_any_i1(stage_guards, guard_vals);
        let check_0 = self.ir.c.add_block();
        let done_args: Vec<Value> = self.event_mask.into_iter().collect();
        self.ir.c.block_mut(self.cur_blk).term = Term::CondBr(
            any_i1,
            Target {
                block: check_0,
                args: Vec::new(),
            },
            Target {
                block: stage_done,
                args: done_args,
            },
        );
        self.cur_blk = check_0;
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942
    /// Emits one word or promoted select `u` of guarded group `(s, idx)` into `body_blk`.
    fn emit_group_item(
        &mut self,
        (body_blk, s, idx, u): (Block, usize, usize, usize),
        (body_cache, lazy_vals): (&mut EmitCache, Option<(Value, Value)>),
        (w_stores, p_stores): GroupStores<'_>,
    ) -> R<()> {
        let g = &self.wp.stages[s][idx];
        let mut em = self
            .ir
            .emitter(&self.state, &self.lazy.fused_counters, lazy_vals);
        if u < g.words.len() {
            let w = &g.words[u];
            let v = em.emit_node(body_blk, body_cache, w.val)?;
            w_stores.push((w.key.clone(), v));
        } else {
            let sel = self.wp.promoted_by_group[s][idx][u - g.words.len()];
            let p = &self.wp.promoted[&sel];
            let v = em.emit_node(body_blk, body_cache, p.active)?;
            p_stores.push((self.state.promoted_slots[&sel], v));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942
    /// Emits and stores one WAR SCC `gcomp` inside guarded group `(s, idx)`'s body block.
    fn emit_group_comp(
        &mut self,
        (body_blk, s, idx): (Block, usize, usize),
        (body_cache, lazy_vals): (&mut EmitCache, Option<(Value, Value)>),
        gcomp: Vec<usize>,
    ) -> R<()> {
        let mut w_stores = Vec::new();
        let mut p_stores = Vec::new();
        for u in gcomp {
            self.emit_group_item(
                (body_blk, s, idx, u),
                (body_cache, lazy_vals),
                (&mut w_stores, &mut p_stores),
            )?;
        }
        for (k, v) in w_stores {
            let a = baddr((&mut self.ir.c, body_blk), (self.ir.cx.inst, k.1));
            bstore((&mut self.ir.c, body_blk), (a, v));
            body_cache.words.remove(&k);
        }
        for (slot, v) in p_stores {
            bstore((&mut self.ir.c, body_blk), (slot, v));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-942
    /// Returns `(elapsed, elapsed + 1)` valid inside `body_blk` when guarded group `(s, idx)`
    /// reads any fused lazy counter, reusing main-line values if already loaded or loading
    /// locally in `body_blk` otherwise (keeping earlier unconditional blocks untouched).
    fn group_lazy_vals(
        &mut self,
        body_blk: Block,
        (s, idx): (usize, usize),
    ) -> R<Option<(Value, Value)>> {
        if self.lazy.fused_counters.is_empty() {
            return Ok(None);
        }
        let g = &self.wp.stages[s][idx];
        let mut roots: Vec<Id> = g.words.iter().map(|w| w.val).collect();
        for sel in &self.wp.promoted_by_group[s][idx] {
            let p = &self.wp.promoted[sel];
            roots.extend([p.active, p.inactive]);
        }
        if !LazyPlan::cone_reads(&self.wp.dag, &roots, &self.lazy.fused_counters) {
            return Ok(None);
        }
        if let Some(pair) = self.elapsed_val.zip(self.step_val) {
            return Ok(Some(pair));
        }
        let el_word = self
            .ir
            .cx
            .elapsed_word
            .ok_or("a tracked kernel without an elapsed word")?;
        let el = load_elapsed(
            (&mut self.ir.c, body_blk.0 as usize),
            (self.kernel, el_word),
        );
        let one = bpush(
            (&mut self.ir.c, body_blk),
            (Opcode::Const, Type::I32),
            (Imm::Int(1), vec![]),
        );
        let step = bpush(
            (&mut self.ir.c, body_blk),
            (Opcode::Add, Type::I32),
            (Imm::None, vec![el, one]),
        );
        Ok(Some((el, step)))
    }

    // TRLC-LINKS: REQ-TC-942, REQ-TC-958
    /// Emits the folded `elapsed > 0` else-arm commit block branching to `next_blk` with
    /// `next_args` and returns its entry block.
    fn emit_fold_else_blk(
        &mut self,
        (next_blk, next_args): (Block, Vec<Value>),
        tables: &[TableWord],
    ) -> R<Block> {
        let else_blk = self.ir.c.add_block();
        let commit_blk = self.ir.c.add_block();
        let el = match self.elapsed_val {
            Some(el) => el,
            None => {
                let el_word = self
                    .ir
                    .cx
                    .elapsed_word
                    .ok_or("a tracked kernel without an elapsed word")?;
                load_elapsed(
                    (&mut self.ir.c, else_blk.0 as usize),
                    (self.kernel, el_word),
                )
            }
        };
        let zero = bpush(
            (&mut self.ir.c, else_blk),
            (Opcode::Const, Type::I32),
            (Imm::Int(0), vec![]),
        );
        let gt = bpush(
            (&mut self.ir.c, else_blk),
            (Opcode::Cmp, Type::I1),
            (Imm::Cond(Cond::Gt), vec![el, zero]),
        );
        self.ir.c.block_mut(else_blk).prob = Some(1);
        self.ir.c.block_mut(else_blk).term = Term::CondBr(
            gt,
            Target {
                block: commit_blk,
                args: Vec::new(),
            },
            Target {
                block: next_blk,
                args: next_args.clone(),
            },
        );
        self.fill_unfused_commit_blk((commit_blk, next_blk), (el, next_args), tables)?;
        Ok(else_blk)
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-958
    /// Returns the continuation block and optional `event_mask` parameter after group `(s, idx)`.
    fn group_next_target(
        &mut self,
        (s, idx): (usize, usize),
        (stage_done, done_em): (Block, Option<Value>),
    ) -> (Block, Option<Value>) {
        if idx + 1 >= self.wp.stages[s].len() {
            return (stage_done, done_em);
        }
        let nb = self.ir.c.add_block();
        let nem = self.event_mask.map(|_| {
            let p = self.ir.c.new_value(Type::I32);
            self.ir.c.block_mut(nb).params.push(p);
            p
        });
        (nb, nem)
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942
    /// Emits all ordered WAR SCCs inside guarded group `(s, idx)`'s body block.
    fn emit_group_body(
        &mut self,
        (body_blk, s, idx): (Block, usize, usize),
        (stage_val, stop_body): (&BTreeMap<Id, Value>, &BTreeSet<Id>),
    ) -> R<()> {
        let g = &self.wp.stages[s][idx];
        let group_lazy = self.group_lazy_vals(body_blk, (s, idx))?;
        let mut body_cache = EmitCache {
            vals: stage_val.clone(),
            words: BTreeMap::new(),
        };
        let gi = self.wp.group_index();
        let gcomps = order_group_items(
            (&self.wp.dag, stop_body),
            &gi,
            (&g.words, &self.wp.promoted_by_group[s][idx]),
        );
        for gcomp in gcomps {
            self.emit_group_comp((body_blk, s, idx), (&mut body_cache, group_lazy), gcomp)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-958
    /// Builds the branch arguments leaving `body_blk`, setting group `(s, idx)`'s bit in
    /// `event_mask` when tracked.
    fn group_body_args(&mut self, body_blk: Block, (s, idx): (usize, usize)) -> Vec<Value> {
        let Some(em) = self.event_mask else {
            return Vec::new();
        };
        let bit = self.slice_plan.as_ref().and_then(|sp| sp.group_bit(s, idx));
        let em_out = match bit {
            Some(b) => {
                let bc = bpush(
                    (&mut self.ir.c, body_blk),
                    (Opcode::Const, Type::I32),
                    (Imm::Int(i64::from(b)), vec![]),
                );
                bpush(
                    (&mut self.ir.c, body_blk),
                    (Opcode::Or, Type::I32),
                    (Imm::None, vec![em, bc]),
                )
            }
            None => em,
        };
        vec![em_out]
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942, REQ-TC-958
    /// Emits the branch and guarded body block for stage `s` group `idx`, optionally folding
    /// the un-fused lazy commit into the group's else-arm (`fold_else`), and threads
    /// `event_mask` through block parameters when `SIR_CLOCK_SLICE=1`.
    fn emit_one_group(
        &mut self,
        (s, idx, stage_done, done_em): (usize, usize, Block, Option<Value>),
        (guard_val, fold_else): (Value, Option<&[TableWord]>),
        (stage_val, stop_body): (&BTreeMap<Id, Value>, &BTreeSet<Id>),
    ) -> R<()> {
        let g = &self.wp.stages[s][idx];
        let (next_blk, next_em) = self.group_next_target((s, idx), (stage_done, done_em));
        let body_blk = self.ir.c.add_block();
        let cond_i1 = guard_to_i1(
            (&mut self.ir.c, self.cur_blk),
            (guard_val, self.wp.dag.ty(g.guard.node())),
            g.guard,
        );
        let pass_args: Vec<Value> = self.event_mask.into_iter().collect();
        let false_target = match fold_else {
            Some(tables) => Target {
                block: self.emit_fold_else_blk((next_blk, pass_args), tables)?,
                args: Vec::new(),
            },
            None => Target {
                block: next_blk,
                args: pass_args,
            },
        };
        self.ir.c.block_mut(self.cur_blk).term = Term::CondBr(
            cond_i1,
            Target {
                block: body_blk,
                args: Vec::new(),
            },
            false_target,
        );
        self.emit_group_body((body_blk, s, idx), (stage_val, stop_body))?;
        let body_args = self.group_body_args(body_blk, (s, idx));
        self.ir.c.block_mut(body_blk).term = Term::Br(Target {
            block: next_blk,
            args: body_args,
        });
        self.cur_blk = next_blk;
        self.event_mask = next_em;
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-952
    /// Records one completed stage group into `stored_word`, `promoted_emit`, and `prev_stage_guards`.
    fn record_done_group(&mut self, (s, gi): (usize, usize), guard_val: Value) {
        let g = &self.wp.stages[s][gi];
        if is_computed_op(&self.wp.dag, g.guard.node()) {
            self.state.prev_stage_guards.insert(g.guard.node());
        }
        for w in &g.words {
            self.state
                .stored_word
                .entry(w.orig)
                .or_insert_with(|| w.key.clone());
            self.state.post_vals.remove(&w.key);
        }
        for &sel in &self.wp.promoted_by_group[s][gi] {
            let p = &self.wp.promoted[&sel];
            self.state.promoted_emit.insert(
                sel,
                PromotedEmit {
                    slot: self.state.promoted_slots[&sel],
                    guard_val,
                    guard_key: g.guard,
                    guard_ty: self.wp.dag.ty(g.guard.node()),
                    inactive: p.inactive,
                    ty: p.ty,
                },
            );
        }
    }

    // TRLC-LINKS: REQ-TC-958
    /// Keys that may still be modified by stage `s`'s unconditional words or groups, later
    /// stages, or lazy commits.
    fn written_from_stage(&self, s: usize) -> BTreeSet<Key> {
        let mut out = self.lazy.fused_counters.clone();
        out.extend(self.lazy.unfused_counters.iter().cloned());
        out.extend(self.lazy.unfused_latches.iter().map(|(k, _)| k.clone()));
        for sg in &self.wp.stages[s..] {
            for g in sg {
                out.extend(g.words.iter().map(|w| w.key.clone()));
            }
        }
        for words in &self.wp.plan.by_stage[s..] {
            out.extend(words.iter().map(|(k, _)| k.clone()));
        }
        out
    }

    // TRLC-LINKS: REQ-TC-952
    /// Updates cross-stage maps and prunes `base` caches at the end of stage `s`.
    fn finish_stage(&mut self, s: usize, guard_vals: &[Value]) {
        let stage_guards = &self.wp.stages[s];
        for (gi, &gv) in guard_vals.iter().enumerate() {
            self.record_done_group((s, gi), gv);
        }
        self.base.words.clear();
        self.base
            .vals
            .retain(|id, _| self.wp.plan.kept_guards.contains(id));
        for (g, &gv) in stage_guards.iter().zip(guard_vals) {
            if self.wp.plan.kept_guards.contains(&g.guard.node()) {
                self.base.vals.insert(g.guard.node(), gv);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-942
    /// Loads `(elapsed, elapsed + 1)` into `cur_blk` when stage `s`'s unconditional items
    /// first reference or overwrite a fused lazy counter.
    fn ensure_stage_fused_step(&mut self, s: usize) -> R<()> {
        if self.lazy.fused_counters.is_empty() || self.step_val.is_some() {
            return Ok(());
        }
        let stage_words = &self.wp.plan.by_stage[s];
        let saves_fused = stage_words
            .iter()
            .any(|(k, _)| self.lazy.fused_counters.contains(k));
        let roots = LazyPlan::stage_uncond_roots(self.wp, s);
        if saves_fused || LazyPlan::cone_reads(&self.wp.dag, &roots, &self.lazy.fused_counters) {
            self.ensure_main_step()?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-952
    /// The stop-set of already-emitted nodes carried into stage SCC ordering.
    fn stage_stop_before(&self) -> BTreeSet<Id> {
        let mut stop = self.wp.stop_base.clone();
        stop.extend(self.state.stored_word.keys().copied());
        stop.extend(self.state.prev_stage_guards.iter().copied());
        stop
    }

    // TRLC-LINKS: REQ-TC-952
    /// The unconditional words, guarded groups, and stream outputs belonging to stage `s`.
    fn stage_slices(&self, s: usize) -> StageSlices<'_> {
        let ns = self.wp.stages.len();
        let guards: &[GuardGroup] = if s < ns { &self.wp.stages[s] } else { &[] };
        let outs: &[(Inst, Id, Id)] = if s == ns { &self.wp.outs } else { &[] };
        (&self.wp.plan.by_stage[s], guards, outs)
    }

    // TRLC-LINKS: REQ-TC-942
    /// Emits a pre-groups unfused lazy commit at stage `s` when scheduled there and not
    /// folded into stage `s`'s else-arm.
    fn maybe_commit_groups(&mut self, s: usize, tables: &[TableWord]) -> R<()> {
        if self.lazy.commit_at == Some(CommitAt::Groups(s)) && self.lazy.fold_else_stage != Some(s)
        {
            self.emit_unfused_commit(tables)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942
    /// Emits release stage `s`: its unconditional SCCs, stage guards, and guarded groups,
    /// loading `elapsed` on first fused-counter need and committing un-fused lazy words right
    /// before their earliest touch point.
    fn emit_stage(&mut self, s: usize, tables: &[TableWord]) -> R<()> {
        if self.lazy.commit_at == Some(CommitAt::Uncond(s)) {
            self.emit_unfused_commit(tables)?;
        }
        self.ensure_stage_fused_step(s)?;
        let (stage_words, stage_guards, stage_outs) = self.stage_slices(s);
        let stop_before = self.stage_stop_before();
        let gi = self.wp.group_index();
        let items = StageItems {
            words: stage_words,
            guards: stage_guards,
            outs: stage_outs,
            stop_before: &stop_before,
            uncond_lazy_saved: &self.wp.plan.uncond_lazy_saved,
        };
        let comps = order_stage_items(&self.wp.dag, &gi, &items);
        let mut guard_vals: Vec<Option<Value>> = vec![None; stage_guards.len()];
        let last = s == self.wp.stages.len();
        let keep_post = last && stage_words.len() <= 8;
        for comp in comps {
            self.emit_stage_comp((s, keep_post), comp, &mut guard_vals)?;
        }
        if last {
            return Ok(());
        }
        self.maybe_commit_groups(s, tables)?;
        let guard_vals: Vec<Value> = guard_vals.into_iter().map(Option::unwrap).collect();
        self.emit_stage_groups(s, &guard_vals, tables)
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-942, REQ-TC-958
    /// Emits pre-saves, promoted-slot zeros, summary guard, and all guarded groups of stage `s`.
    /// Materializes `event_mask = 0` only at the end of stage 0 (and fresh inside `check_0`),
    /// so zero event-mask live range crosses the hot block `B0`.
    fn emit_stage_groups(&mut self, s: usize, guard_vals: &[Value], tables: &[TableWord]) -> R<()> {
        let stage_guards = &self.wp.stages[s];
        for k in &self.wp.plan.stage_pre_saved[s] {
            self.save_key_prev(k)?;
        }
        self.init_promoted_slots(s);
        let mut fresh_em_in_check = false;
        if self.slice_plan.is_some() && self.event_mask.is_none() {
            let em0 = bpush(
                (&mut self.ir.c, self.cur_blk),
                (Opcode::Const, Type::I32),
                (Imm::Int(0), vec![]),
            );
            self.event_mask = Some(em0);
            fresh_em_in_check = stage_guards.len() >= 2;
        }
        let (stage_val, stop_body) = self.stage_body_env(stage_guards, guard_vals);
        let stage_done = self.ir.c.add_block();
        let done_em = self.event_mask.map(|_| {
            let p = self.ir.c.new_value(Type::I32);
            self.ir.c.block_mut(stage_done).params.push(p);
            p
        });
        if stage_guards.len() >= 2 {
            self.emit_summary_guard(stage_guards, guard_vals, stage_done);
            if fresh_em_in_check {
                let em_chk = bpush(
                    (&mut self.ir.c, self.cur_blk),
                    (Opcode::Const, Type::I32),
                    (Imm::Int(0), vec![]),
                );
                self.event_mask = Some(em_chk);
            }
        }
        let fold = (self.lazy.fold_else_stage == Some(s)).then_some(tables);
        for (idx, &gv) in guard_vals.iter().enumerate() {
            self.emit_one_group(
                (s, idx, stage_done, done_em),
                (gv, fold.filter(|_| idx == 0)),
                (&stage_val, &stop_body),
            )?;
        }
        self.cur_blk = stage_done;
        self.event_mask = done_em;
        self.finish_stage(s, guard_vals);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-958, REQ-TC-981
    /// Collects `self.base.vals` augmented with recorded `Or` roots and term values for
    /// cross-stage reuse in [`fill_sliced`].
    fn stage_end_vals(&self) -> BTreeMap<Id, Value> {
        let mut vals = self.base.vals.clone();
        for rec in &self.state.recorded_ors {
            vals.entry(rec.root_id).or_insert(rec.res_val);
            for &(tid, tval) in &rec.terms {
                vals.entry(tid).or_insert(tval);
            }
        }
        vals
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-954, REQ-TC-958
    /// Emits either sliced (`fill_sliced`) or plain (`fill_fast`) demand-driven table refill.
    fn emit_fill(&mut self, kk: Kernel, tables: &[TableWord]) -> R<()> {
        let cx = self.ir.cx;
        if let Some(mut slice_plan) = self.slice_plan.take() {
            // REQ-TC-984: the event-free path falls through; event work is laid out of line.
            self.ir.c.attrs.cold_out_of_line = true;
            let event_mask = self.event_mask.unwrap_or_else(|| {
                bpush(
                    (&mut self.ir.c, self.cur_blk),
                    (Opcode::Const, Type::I32),
                    (Imm::Int(0), vec![]),
                )
            });
            let stage_end_vals = self.stage_end_vals();
            let outside = &mut self.ir.outside;
            let mut sctx = SliceFillCtx {
                post_vals: &self.state.post_vals,
                stage_end_vals: &stage_end_vals,
                stored_word: &self.state.stored_word,
                recorded_ors: &self.state.recorded_ors,
                slice_plan: &mut slice_plan,
                event_mask,
                step_val: self.step_val,
            };
            return fill_sliced(
                (&mut self.ir.c, self.cur_blk),
                (cx, kk, tables),
                (&mut sctx, |c: &mut Function, v: Value| outside.define(c, v)),
            );
        }
        let outside = &mut self.ir.outside;
        fill_fast(
            (&mut self.ir.c, self.cur_blk),
            (cx, kk, tables),
            (&self.state.post_vals, |c: &mut Function, v: Value| {
                outside.define(c, v)
            }),
        )
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-954, REQ-TC-942, REQ-TC-958
    /// Appends any deferred lazy commit and the demand-driven (or sliced) table refill,
    /// finalizes block 0 and signature, and returns the completed [`Routine`].
    fn finish(mut self, env: bool, tables: &[TableWord]) -> R<Routine> {
        if self.lazy.commit_at == Some(CommitAt::Fill) {
            self.emit_unfused_commit(tables)?;
        }
        let cx = self.ir.cx;
        let kk = bkernel((&mut self.ir.c, self.cur_blk), (cx, self.kernel));
        let kernel_pm = kk.1.map(|p| p.0);
        self.emit_fill(kk, tables)?;
        if !env && !self.ir.outside.handed.is_empty() {
            return Err("an outside value the table words bring in".into());
        }
        let framed = self
            .frame
            .as_ref()
            .filter(|fr| !fr.at.is_empty())
            .map(|fr| fr.ptr);
        let params = exact_params(cx, (self.kernel, env.then_some(self.env_ptr), framed));
        self.ir.c.sig = Sig {
            params: params.iter().map(|p| self.ir.c.ty(*p)).collect(),
            ret: None,
            variadic: false,
        };
        self.ir.c.blocks[0].params = params;
        self.ir.c.blocks[0].insts = self.ir.outside.entry;
        self.ir.c.blocks[0].term = Term::Br(Target {
            block: self.body_start,
            args: Vec::new(),
        });
        crate::opt::remove_unreachable(&mut self.ir.c);
        let mut own: Vec<Value> = [self.env_ptr, self.kernel]
            .into_iter()
            .chain(kernel_pm)
            .chain(self.commit_pm)
            .collect();
        own.extend(self.state.promoted_slots.values().copied());
        own.extend(self.frame.as_ref().map(|fr| fr.ptr));
        let touched = touched(&self.ir.c, cx, &own);
        Ok(Routine {
            func: self.ir.c,
            handed: self.ir.outside.handed,
            old: self.frame.map(|fr| fr.at).unwrap_or_default(),
            touched,
        })
    }
}

/// What the hot iteration of a call guard left in the instance (clocking.md 4.28,
/// REQ-TC-1005): the words it stored with their exact next value, and the words it
/// overwrote (stored with any value but the one the iteration found).
pub(super) struct RestSeed {
    same: BTreeSet<Key>,
    over: BTreeSet<Key>,
}

impl RestSeed {
    // TRLC-LINKS: REQ-TC-1005
    /// The seed of `cx`'s plan: its hot stores against the exact equations.
    pub(super) fn of(cx: &Cx) -> Self {
        let (lf, plan) = (cx.lf, cx.plan);
        let same = plan
            .stores
            .iter()
            .filter(|(k, v)| lf.next.get(*k) == Some(*v))
            .map(|(k, _)| k.clone())
            .collect();
        let kept = |k: &Key, v: Id| matches!(plan.dag.node(v), Node::Prev(j) if j == k);
        let over = plan
            .stores
            .iter()
            .filter(|(k, v)| !kept(k, **v))
            .map(|(k, _)| k.clone())
            .collect();
        RestSeed { same, over }
    }
}

/// The frame of a call guard's rest: its pointer (a parameter), the frame word of each
/// instance word kept as the iteration found it, and whether new words get the next one.
struct RestFrame {
    ptr: Value,
    at: BTreeMap<i64, u32>,
    open: bool,
}

impl RestFrame {
    // TRLC-LINKS: REQ-TC-1005
    /// The frame word of instance word `w`; `None` when a closed frame does not keep it.
    fn word(&mut self, w: i64) -> Option<u32> {
        let next = self.at.len() as u32;
        match self.at.get(&w) {
            Some(at) => Some(*at),
            None if self.open => Some(*self.at.entry(w).or_insert(next)),
            None => None,
        }
    }
}

impl WholeBuilder<'_> {
    // TRLC-LINKS: REQ-TC-1005
    /// The nodes the hot iteration left in a word it stored with the exact value: such a
    /// word is not stored again, so the node (or, for a shift, the old value of another
    /// word) is read from it at any point of the rest.
    fn seed_same(&mut self, seed: &RestSeed) -> BTreeSet<Id> {
        let (lf, dag) = (self.ir.cx.lf, &self.wp.dag);
        let worth = |n: &Id| is_computed_op(dag, *n) || matches!(dag.node(*n), Node::Prev(_));
        let nodes = seed.same.iter().flat_map(|k| {
            let both = [lf.next.get(k).copied(), self.wp.next.get(k).copied()];
            both.into_iter()
                .flatten()
                .filter(worth)
                .map(move |n| (n, k))
        });
        let mut seeded = BTreeSet::new();
        for (n, k) in nodes.collect::<Vec<_>>() {
            if let std::collections::btree_map::Entry::Vacant(e) = self.state.stored_word.entry(n) {
                e.insert(k.clone());
                seeded.insert(n);
            }
        }
        seeded
    }

    // TRLC-LINKS: REQ-TC-1005
    /// The words of `seed.over` whose value as the iteration found it the rest may read:
    /// every `Prev` its roots reach without passing a node read from a word.
    fn over_read(&self, seed: &RestSeed, seeded: &BTreeSet<Id>) -> BTreeSet<Key> {
        let wp = self.wp;
        let mut roots: Vec<Id> = wp.plan.by_stage.iter().flatten().map(|(_, n)| *n).collect();
        for g in wp.stages.iter().flatten() {
            roots.push(g.guard.node());
            roots.extend(g.words.iter().map(|w| w.val));
        }
        for p in wp.promoted.values() {
            roots.extend([p.active, p.inactive]);
        }
        roots.extend(wp.outs.iter().flat_map(|(_, a, v)| [*a, *v]));
        let mut read = BTreeSet::new();
        walk_until((&wp.dag, seeded), &roots, |id| {
            if seeded.contains(&id) {
                return;
            }
            if let Node::Prev(k) = wp.dag.node(id) {
                if seed.over.contains(k) {
                    read.insert(k.clone());
                }
            }
        });
        read
    }

    // TRLC-LINKS: REQ-TC-1005
    /// The words of `seed.over` the rest puts back as the iteration found them: those not
    /// stored with the exact value and not stored again on every path.
    fn put_back(&self, seed: &RestSeed) -> Vec<Key> {
        let by_stage = self.wp.plan.by_stage.iter().flatten();
        let stored: BTreeSet<&Key> = by_stage.map(|(k, _)| k).collect();
        let back = seed.over.iter().filter(|k| !seed.same.contains(*k));
        back.filter(|k| !stored.contains(k)).cloned().collect()
    }

    // TRLC-LINKS: REQ-TC-1005
    /// A load of word `at` of `base` of type `ty` in the routine's entry.
    fn load_at_entry(&mut self, (base, at): (Value, i64), ty: Type) -> Value {
        let c = &mut self.ir.c;
        let (off, a, v) = (
            c.new_value(Type::I32),
            c.new_value(Type::Ptr(Space::Dm)),
            c.new_value(ty),
        );
        let entry = &mut self.ir.outside.entry;
        entry.push(inst(
            (off, Type::I32),
            Opcode::Const,
            (Imm::Int(at), vec![]),
        ));
        let ptr = (a, Type::Ptr(Space::Dm));
        entry.push(inst(ptr, Opcode::PtrAdd, (Imm::None, vec![base, off])));
        entry.push(inst((v, ty), Opcode::Load, (Imm::None, vec![a])));
        v
    }

    // TRLC-LINKS: REQ-TC-1005
    /// Makes the builder the rest of a call guard's exact iteration after the hot one
    /// (clocking.md 4.28): values the hot iteration left in words it stored with the exact
    /// value are read from them, a word it overwrote is read as the iteration found it from
    /// another word holding that value or else from the frame (`old`: the frame's words,
    /// `None` to number them as they come), and an overwritten word the rest may not store
    /// again is first put back. `Ok(false)` when a closed frame lacks a word.
    fn seed_rest(&mut self, seed: &RestSeed, old: Option<&BTreeMap<i64, u32>>) -> R<bool> {
        let cx = self.ir.cx;
        let ptr = self.ir.c.new_value(Type::Ptr(Space::Dm));
        let mut frame = RestFrame {
            ptr,
            at: old.cloned().unwrap_or_default(),
            open: old.is_none(),
        };
        let seeded = self.seed_same(seed);
        let mut need = self.over_read(seed, &seeded);
        let back = self.put_back(seed);
        need.extend(back.iter().cloned());
        for k in &need {
            let prev = self.wp.dag.find_prev(k);
            let held = prev.and_then(|p| self.state.stored_word.get(&p).cloned());
            let from = match held {
                Some(j) => Some((cx.inst, j.1)),
                None => frame.word(k.1).map(|w| (frame.ptr, i64::from(w))),
            };
            let Some((base, at)) = from else {
                return Ok(false);
            };
            let v = self.load_at_entry((base, at), cx.lf.word_ty[k]);
            self.state.saved_prev.insert(k.clone(), v);
        }
        for k in &back {
            let v = self.state.saved_prev[k];
            let a = baddr((&mut self.ir.c, self.body_start), (cx.inst, k.1));
            bstore((&mut self.ir.c, self.body_start), (a, v));
        }
        self.frame = Some(frame);
        Ok(true)
    }
}

// TRLC-LINKS: REQ-TC-1005, REQ-TC-1006
/// Builds the rest of a call guard's exact iteration (its routine after the hot iteration
/// and its stores) from the equations, as [`exact_whole_fast`] builds the whole one, with
/// its groups, lazy commits and sliced refill (clocking.md 4.28): the hot iteration's
/// values are read where it stored them. `old`: the frame's words ([`Form::Rest`]).
/// `Ok(None)` (the caller takes the copy of the blocks) for an integer division or
/// remainder, or a word the frame does not keep.
pub(super) fn exact_rest_eq(
    (f, cx): (&Function, &Cx),
    (name, env, old): (&str, bool, Option<&BTreeMap<i64, u32>>),
    tables: &[TableWord],
) -> R<Option<Routine>> {
    let seed = RestSeed::of(cx);
    let Some(wp) = WholePlan::build(cx, Some(&seed)) else {
        return Ok(None);
    };
    let mut b = WholeBuilder::new((f, cx), &wp, name);
    if !b.seed_rest(&seed, old)? {
        return Ok(None);
    }
    for s in 0..=wp.stages.len() {
        b.emit_stage(s, tables)?;
    }
    Ok(Some(b.finish(env, tables)?))
}

// TRLC-LINKS: REQ-TC-952, REQ-TC-953, REQ-TC-954, REQ-TC-942
/// Builds the fast-fire exact iteration for [`Form::Whole`] directly from `cx.lf`'s
/// equations: skips shadow stores, consolidates held words into staged per-component
/// guarded groups with a summary OR-guard, promotes downstream guarded selects into their
/// owning group bodies, schedules unconditional stores in WAR/RAW SCC store-as-you-go
/// order with lazy `Prev` saves, short-circuits mode-gated OR-product/select guards, and
/// finishes with [`fill_fast`]. Returns `Ok(None)` if an integer division or remainder is
/// present so the caller falls back to the cloned-CFG form.
pub(super) fn exact_whole_fast(
    (f, cx): (&Function, &Cx),
    (name, env): (&str, bool),
    tables: &[TableWord],
) -> R<Option<Routine>> {
    let Some(wp) = WholePlan::build(cx, None) else {
        return Ok(None);
    };
    let mut b = WholeBuilder::new((f, cx), &wp, name);
    for s in 0..=wp.stages.len() {
        b.emit_stage(s, tables)?;
    }
    Ok(Some(b.finish(env, tables)?))
}
