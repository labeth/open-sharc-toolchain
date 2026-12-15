// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Equation-driven fast-fire exact iteration for [`Form::Whole`] (docs/design/clocking.md
//! section 4.21, REQ-TC-952..954).

use super::super::bind::{defs, exact_attrs, inst, touched, Cx, Routine, Scope, TableWord, R};
use super::super::expr::{Dag, Id, Key};
use super::emit::{DagEmitter, EmitCache, OutsideDefs};
use super::fill::fill_fast;
use super::plan::{
    partition_groups, promote_guarded_selects, specialize_dag, GuardGroup, PromotedEmit,
    PromotedSelect,
};
use super::sched::{
    order_group_items, order_stage_items, schedule_uncond_and_war, GroupIndex, StageItems,
    UncondPlan,
};
use super::short::{plan_or_short, unwrap_or_root, OrEnv};
use super::{
    baddr, bkernel, bpush, bstore, guard_to_i1, is_computed_op, shadow_map_of, to_nonzero,
};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Planned DAG, staged groups, promoted selects, and WAR schedule for `exact_whole_fast`.
struct WholePlan {
    dag: Dag,
    stages: Vec<Vec<GuardGroup>>,
    promoted: BTreeMap<Id, PromotedSelect>,
    plan: UncondPlan,
    outs: Vec<(Inst, Id, Id)>,
    group_word_stage: BTreeMap<Key, (usize, usize)>,
    stop_base: BTreeSet<Id>,
    promoted_by_group: Vec<Vec<Vec<Id>>>,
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

impl WholePlan {
    // TRLC-LINKS: REQ-TC-952
    /// Builds the equation plan for `cx`, returning `None` if an integer `Div`/`Rem` is
    /// present so the caller can fall back to the cloned-CFG form.
    fn build(cx: &Cx) -> Option<Self> {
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
        let outs: Vec<(Inst, Id, Id)> = lf
            .outs
            .iter()
            .map(|o| {
                (
                    o.store.clone(),
                    specialize_dag((&mut dag, &mut spec_memo), o.addr, None),
                    specialize_dag((&mut dag, &mut spec_memo), o.val, None),
                )
            })
            .collect();
        let (stages, uncond) = partition_groups((&mut dag, &mut spec_memo), &next);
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
}

impl<'a> WholeIr<'a> {
    // TRLC-LINKS: REQ-TC-952
    /// Creates a [`DagEmitter`] over `self` and read-only `state`.
    fn emitter<'b>(
        &'b mut self,
        state: &'b WholeState,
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
            define_outside: move |c: &mut Function, v: Value| outside.define(c, v),
        }
    }
}

/// Staged IR builder for [`exact_whole_fast`].
struct WholeBuilder<'a> {
    ir: WholeIr<'a>,
    state: WholeState,
    wp: &'a WholePlan,
    env_ptr: Value,
    kernel: Value,
    body_start: Block,
    cur_blk: Block,
    base: EmitCache,
}

/// Pending instance-word and promoted-slot stores accumulated for one guarded group SCC.
type GroupStores<'a> = (&'a mut Vec<(Key, Value)>, &'a mut Vec<(Value, Value)>);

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

impl<'a> WholeBuilder<'a> {
    // TRLC-LINKS: REQ-TC-952
    /// Initializes the SIR function, block 0 prologue values, and promoted select stack slots.
    fn new((f, cx): (&'a Function, &'a Cx<'a>), wp: &'a WholePlan, name: &str) -> Self {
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
        Self {
            ir: WholeIr {
                c,
                outside,
                cx,
                dag: &wp.dag,
            },
            state: WholeState::new(promoted_slots),
            wp,
            env_ptr,
            kernel,
            body_start,
            cur_blk: body_start,
            base: EmitCache::default(),
        }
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

    // TRLC-LINKS: REQ-TC-952
    /// Saves the pre-iteration value of `k` into `saved_prev` if not already saved.
    fn save_key_prev(&mut self, k: &Key) {
        if self.state.saved_prev.contains_key(k) {
            return;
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
        self.state.saved_prev.insert(k.clone(), sv);
    }

    // TRLC-LINKS: REQ-TC-952
    /// Emits one item `u` (word, stage guard, or stream output) of a stage SCC.
    fn emit_stage_item(
        &mut self,
        (s, u): (usize, usize),
        guard_vals: &mut [Option<Value>],
        out: &mut StageCompOut,
    ) -> R<()> {
        let words = &self.wp.plan.by_stage[s];
        let guards: &[GuardGroup] = if s < self.wp.stages.len() {
            &self.wp.stages[s]
        } else {
            &[]
        };
        let outs: &[(Inst, Id, Id)] = if s == self.wp.stages.len() {
            &self.wp.outs
        } else {
            &[]
        };
        let mut em = self.ir.emitter(&self.state);
        if u < words.len() {
            let (ref k, n) = words[u];
            let (v, nb) = em.emit_node_or_short(self.cur_blk, &mut self.base, n)?;
            self.cur_blk = nb;
            out.stores.push((k.clone(), n, v));
        } else if u < words.len() + guards.len() {
            let gi = u - words.len();
            let gn = guards[gi].guard.node();
            let (gv, nb) = em.emit_node_or_short(self.cur_blk, &mut self.base, gn)?;
            self.cur_blk = nb;
            guard_vals[gi] = Some(gv);
        } else {
            let (ref st, addr, val) = outs[u - words.len() - guards.len()];
            let av = em.emit_node(self.cur_blk, &mut self.base, addr)?;
            let (vv, nb) = em.emit_node_or_short(self.cur_blk, &mut self.base, val)?;
            self.cur_blk = nb;
            out.outs.push((st.clone(), av, vv));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-952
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
                self.save_key_prev(k);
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

    // TRLC-LINKS: REQ-TC-952
    /// Wraps stage `s` guarded groups in a summary OR-guard bypassing to `stage_done`.
    fn emit_summary_guard(
        &mut self,
        stage_guards: &[GuardGroup],
        guard_vals: &[Value],
        stage_done: Block,
    ) {
        let any_i1 = self.emit_summary_any_i1(stage_guards, guard_vals);
        let check_0 = self.ir.c.add_block();
        self.ir.c.block_mut(self.cur_blk).term = Term::CondBr(
            any_i1,
            Target {
                block: check_0,
                args: Vec::new(),
            },
            Target {
                block: stage_done,
                args: Vec::new(),
            },
        );
        self.cur_blk = check_0;
    }

    // TRLC-LINKS: REQ-TC-952
    /// Emits one word or promoted select `u` of guarded group `(s, idx)` into `body_blk`.
    fn emit_group_item(
        &mut self,
        (body_blk, s, idx, u): (Block, usize, usize, usize),
        body_cache: &mut EmitCache,
        (w_stores, p_stores): GroupStores<'_>,
    ) -> R<()> {
        let g = &self.wp.stages[s][idx];
        let mut em = self.ir.emitter(&self.state);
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

    // TRLC-LINKS: REQ-TC-952
    /// Emits and stores one WAR SCC `gcomp` inside guarded group `(s, idx)`'s body block.
    fn emit_group_comp(
        &mut self,
        (body_blk, s, idx): (Block, usize, usize),
        body_cache: &mut EmitCache,
        gcomp: Vec<usize>,
    ) -> R<()> {
        let mut w_stores = Vec::new();
        let mut p_stores = Vec::new();
        for u in gcomp {
            self.emit_group_item(
                (body_blk, s, idx, u),
                body_cache,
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

    // TRLC-LINKS: REQ-TC-952
    /// Emits the branch and guarded body block for stage `s` group `idx`.
    fn emit_one_group(
        &mut self,
        (s, idx, stage_done): (usize, usize, Block),
        guard_val: Value,
        (stage_val, stop_body): (&BTreeMap<Id, Value>, &BTreeSet<Id>),
    ) -> R<()> {
        let stage_guards = &self.wp.stages[s];
        let g = &stage_guards[idx];
        let next_blk = if idx + 1 < stage_guards.len() {
            self.ir.c.add_block()
        } else {
            stage_done
        };
        let body_blk = self.ir.c.add_block();
        let cond_i1 = guard_to_i1(
            (&mut self.ir.c, self.cur_blk),
            (guard_val, self.wp.dag.ty(g.guard.node())),
            g.guard,
        );
        let br = |block| Target {
            block,
            args: Vec::new(),
        };
        self.ir.c.block_mut(self.cur_blk).term = Term::CondBr(cond_i1, br(body_blk), br(next_blk));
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
            self.emit_group_comp((body_blk, s, idx), &mut body_cache, gcomp)?;
        }
        self.ir.c.block_mut(body_blk).term = Term::Br(br(next_blk));
        self.cur_blk = next_blk;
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

    // TRLC-LINKS: REQ-TC-952
    /// Emits release stage `s`: its unconditional SCCs, stage guards, and guarded groups.
    fn emit_stage(&mut self, s: usize) -> R<()> {
        let ns = self.wp.stages.len();
        let stage_words = &self.wp.plan.by_stage[s];
        let stage_guards: &[GuardGroup] = if s < ns { &self.wp.stages[s] } else { &[] };
        let stage_outs: &[(Inst, Id, Id)] = if s == ns { &self.wp.outs } else { &[] };
        let mut stop_before = self.wp.stop_base.clone();
        stop_before.extend(self.state.stored_word.keys().copied());
        stop_before.extend(self.state.prev_stage_guards.iter().copied());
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
        let keep_post = s == ns && stage_words.len() <= 8;
        for comp in comps {
            self.emit_stage_comp((s, keep_post), comp, &mut guard_vals)?;
        }
        if s == ns {
            return Ok(());
        }
        let guard_vals: Vec<Value> = guard_vals.into_iter().map(Option::unwrap).collect();
        self.emit_stage_groups(s, &guard_vals)
    }

    // TRLC-LINKS: REQ-TC-952
    /// Emits pre-saves, promoted-slot zeros, summary guard, and all guarded groups of stage `s`.
    fn emit_stage_groups(&mut self, s: usize, guard_vals: &[Value]) -> R<()> {
        let stage_guards = &self.wp.stages[s];
        for k in &self.wp.plan.stage_pre_saved[s] {
            self.save_key_prev(k);
        }
        self.init_promoted_slots(s);
        let (stage_val, stop_body) = self.stage_body_env(stage_guards, guard_vals);
        let stage_done = self.ir.c.add_block();
        if stage_guards.len() >= 2 {
            self.emit_summary_guard(stage_guards, guard_vals, stage_done);
        }
        for (idx, &gv) in guard_vals.iter().enumerate() {
            self.emit_one_group((s, idx, stage_done), gv, (&stage_val, &stop_body))?;
        }
        self.cur_blk = stage_done;
        self.finish_stage(s, guard_vals);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-952, REQ-TC-954
    /// Appends the demand-driven table refill, finalizes block 0 and signature, and returns
    /// the completed [`Routine`].
    fn finish(mut self, env: bool, tables: &[TableWord]) -> R<Routine> {
        let cx = self.ir.cx;
        let kk = bkernel((&mut self.ir.c, self.cur_blk), (cx, self.kernel));
        let kernel_pm = kk.1.map(|p| p.0);
        let outside = &mut self.ir.outside;
        fill_fast(
            (&mut self.ir.c, self.cur_blk),
            (cx, kk, tables),
            (&self.state.post_vals, |c: &mut Function, v: Value| {
                outside.define(c, v)
            }),
        )?;
        if !env && !self.ir.outside.handed.is_empty() {
            return Err("an outside value the table words bring in".into());
        }
        let streams = cx.streams.iter().map(|s| s.0);
        let own_k = cx.place.is_none().then_some(self.kernel);
        let params: Vec<Value> = std::iter::once(cx.inst)
            .chain(streams)
            .chain(own_k)
            .chain(env.then_some(self.env_ptr))
            .collect();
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
            .collect();
        own.extend(self.state.promoted_slots.values().copied());
        let touched = touched(&self.ir.c, cx, &own);
        Ok(Routine {
            func: self.ir.c,
            handed: self.ir.outside.handed,
            old: BTreeMap::new(),
            touched,
        })
    }
}

// TRLC-LINKS: REQ-TC-952, REQ-TC-953, REQ-TC-954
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
    let Some(wp) = WholePlan::build(cx) else {
        return Ok(None);
    };
    let mut b = WholeBuilder::new((f, cx), &wp, name);
    for s in 0..=wp.stages.len() {
        b.emit_stage(s)?;
    }
    Ok(Some(b.finish(env, tables)?))
}
