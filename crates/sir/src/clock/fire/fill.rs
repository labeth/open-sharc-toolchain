// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Demand-driven, store-as-you-go table refill with sentinel-guarded flip-test bypass
//! (docs/design/clocking.md section 4.21, REQ-TC-954).

use super::super::bind::{load_elapsed, Cx, Kernel, TableWord, R};
use super::super::expr::{Dag, Id, Key, Node};
use super::super::table;
use super::super::Ref;
use super::budget::{emit_budget_step, emit_incremental_budget, BudgetSlicePlan, BudgetStep};
use super::emit::{DagEmitter, EmitCache};
use super::short::unwrap_or_root;
use super::slice::{NodeReuse, OrReusePlan, RecordedOr, SlicePlan};
use super::{bpart_word, bpush, bstore, shadow_map_of, to_nonzero};
use crate::ir::*;
use crate::opt::Root;
use std::collections::{BTreeMap, BTreeSet};

/// One single-case guarded coefficient word and all table slots it fills.
struct GuardedCoef {
    src: table::Src,
    off: u32,
    ty: Type,
    targets: Vec<(u32, bool)>,
}

/// A set of single-case guarded coefficient words sharing a mode condition and a sentinel
/// word whose on-value is syntactically disjoint from its off-value.
struct SentinelGroup {
    on: table::ModeDnf,
    sentinel_idx: usize,
    items: Vec<GuardedCoef>,
}

/// Grouped moving table targets for [`fill_fast`].
struct FillPlan {
    word_targets: BTreeMap<i64, Vec<(u32, bool)>>,
    plain_coefs: Vec<(u32, Vec<(u32, bool)>)>,
    sentinel_groups: Vec<SentinelGroup>,
}

/// Per-block emission caches shared across [`FillEmit`] methods.
#[derive(Clone, Default)]
pub(super) struct FillState {
    pub(super) cache: EmitCache,
    cond_cache: BTreeMap<table::ModeDnf, Value>,
}

// TRLC-LINKS: REQ-TC-954
/// Whether `src` is syntactically guaranteed never to equal bit pattern `off`.
fn disjoint_from(dag: &Dag, src: table::Src, off: u32) -> bool {
    match src {
        table::Src::Bits(b) => b != off,
        table::Src::Node(n) => node_disjoint(dag, (n, off), 4),
    }
}

// TRLC-LINKS: REQ-TC-954
/// Bounded check that DAG node `n` can only evaluate to constants whose bit patterns
/// differ from `off`.
fn node_disjoint(dag: &Dag, (n, off): (Id, u32), depth: u8) -> bool {
    if let Some(c) = dag.const_of(n) {
        return (c as u32) != off;
    }
    if depth == 0 {
        return false;
    }
    match dag.args_of(n, Opcode::Select) {
        Some([_, t, e]) => {
            node_disjoint(dag, (*t, off), depth - 1) && node_disjoint(dag, (*e, off), depth - 1)
        }
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-954
/// Whether `src` is a non-trivial DAG node with children.
fn src_has_work(dag: &Dag, src: table::Src) -> bool {
    matches!(src, table::Src::Node(n) if !dag.kids(n).is_empty())
}

// TRLC-LINKS: REQ-TC-954
/// Whether a sentinel group's active path has enough work (many items, a `Div`/`Rem`/`Call`,
/// or at least 8 non-constant ops) to justify a per-group branch inside `active_blk` rather
/// than branch-free selects.
fn group_has_heavy_work(dag: &Dag, items: &[GuardedCoef]) -> bool {
    if items.len() > 8 {
        return true;
    }
    let roots: Vec<Id> = items
        .iter()
        .filter_map(|it| match it.src {
            table::Src::Node(n) => Some(n),
            table::Src::Bits(_) => None,
        })
        .collect();
    if roots.is_empty() {
        return false;
    }
    let cone = dag.cone(&roots);
    let has_trap_or_call = cone.iter().any(|&n| {
        dag.as_op(n)
            .is_some_and(|(i, _)| matches!(i.op, Opcode::Div | Opcode::Rem | Opcode::Call))
    });
    if has_trap_or_call {
        return true;
    }
    let ops = cone
        .iter()
        .filter(|&&n| dag.as_op(n).is_some_and(|(i, _)| i.op != Opcode::Const))
        .count();
    ops >= 8
}

// TRLC-LINKS: REQ-TC-954
/// Disjunction of all mode conditions across `groups`, dropping any conjunction subsumed by
/// a strictly smaller conjunction so redundant tests collapse into a minimal `ModeDnf`.
fn union_mode_dnf(groups: &[SentinelGroup]) -> table::ModeDnf {
    let mut all: table::ModeDnf = BTreeSet::new();
    for g in groups {
        all.extend(g.on.iter().cloned());
    }
    let conjs: Vec<_> = all.iter().cloned().collect();
    all.retain(|c| !conjs.iter().any(|o| o.len() < c.len() && o.is_subset(c)));
    all
}

// TRLC-LINKS: REQ-TC-954
/// Whether `d1` and `d2` are single-literal complementary mode conditions (`m != 0` vs
/// `m == 0`).
fn is_complement_dnf(d1: &table::ModeDnf, d2: &table::ModeDnf) -> bool {
    if d1.len() != 1 || d2.len() != 1 {
        return false;
    }
    let c1 = d1.iter().next().unwrap();
    let c2 = d2.iter().next().unwrap();
    if c1.len() != 1 || c2.len() != 1 {
        return false;
    }
    let &(n1, p1) = c1.iter().next().unwrap();
    let &(n2, p2) = c2.iter().next().unwrap();
    n1 == n2 && p1 != p2
}

// TRLC-LINKS: REQ-TC-954
/// The unconditional source of `coef` if its first case has an empty conjunction (always
/// true), else `None`.
pub(super) fn always_src(coef: &table::Coef) -> Option<table::Src> {
    match coef.cases.first() {
        Some((cond, src)) if cond.iter().any(|c| c.is_empty()) => Some(*src),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-954
/// Whether `coef` is an unconditional `Or`-rooted DAG expression (for sorting first so
/// downstream selects reuse short-circuited terms).
fn is_always_or_coef(dag: &Dag, coef: &table::Coef) -> bool {
    always_src(coef).is_some_and(|src| match src {
        table::Src::Node(n) => dag.args_of(unwrap_or_root(dag, n), Opcode::Or).is_some(),
        table::Src::Bits(_) => false,
    })
}

/// Kernel table slots `(word, pm)` updated by one moving source.
type SlotList = Vec<(u32, bool)>;

/// One coefficient definition and its SIR word type.
type CoefEntry<'a> = (&'a table::Coef, Type);

/// One coefficient index and the table slots it updates.
type CoefItem = (u32, SlotList);

/// One deferred sentinel off-transition check `(group_idx, change_mask)`.
type OffCheck = (usize, u32);

/// One 2-state constant-switched table item (`w != 0 ? on : off`).
struct SwitchItem {
    on: u32,
    off: u32,
    ty: Type,
    targets: SlotList,
}

/// All 2-state constant-switched table items driven by one single integer instance word
/// `key`, verified against one disjoint sentinel slot (`on != off`).
struct SwitchGroup {
    key: Key,
    key_ty: Type,
    sentinel_idx: usize,
    items: Vec<SwitchItem>,
}

/// Moving table targets grouped by `Ref::Word` and `Ref::Coef`.
type MovingTargets = (BTreeMap<i64, SlotList>, BTreeMap<u32, SlotList>);

// TRLC-LINKS: REQ-TC-954
/// Deduplicates moving table words by `(word, pm)` (keeping last) and groups targets by
/// `Ref::Word` and `Ref::Coef`.
fn collect_moving_targets(cx: &Cx, tables: &[TableWord]) -> MovingTargets {
    let mut by_slot: BTreeMap<(u32, bool), &TableWord> = BTreeMap::new();
    for t in tables.iter().filter(|t| cx.moves(t)) {
        by_slot.insert((t.word, t.pm), t);
    }
    let mut word_targets: BTreeMap<i64, Vec<(u32, bool)>> = BTreeMap::new();
    let mut coef_targets: BTreeMap<u32, Vec<(u32, bool)>> = BTreeMap::new();
    for (&slot, t) in &by_slot {
        match t.value {
            Some(Ref::Word(w)) => word_targets.entry(w).or_default().push(slot),
            Some(Ref::Coef(ix)) => coef_targets.entry(ix).or_default().push(slot),
            _ => {}
        }
    }
    (word_targets, coef_targets)
}

// TRLC-LINKS: REQ-TC-954
/// Recognizes a non-trivial single-case guarded coefficient suitable for sentinel grouping.
fn as_single_guarded(
    (coef, ty): (&table::Coef, Type),
    targets: Vec<(u32, bool)>,
) -> Result<(table::ModeDnf, GuardedCoef), Vec<(u32, bool)>> {
    if coef.cases.len() != 1 {
        return Err(targets);
    }
    let (on, src) = &coef.cases[0];
    let nontrivial_on = !on.is_empty() && !on.iter().any(|c| c.is_empty());
    let noop = matches!(src, table::Src::Bits(b) if *b == coef.off);
    if !nontrivial_on || noop {
        return Err(targets);
    }
    Ok((
        on.clone(),
        GuardedCoef {
            src: *src,
            off: coef.off,
            ty,
            targets,
        },
    ))
}

// TRLC-LINKS: REQ-TC-954
/// Partitions coefficient targets into plain coefficients and sentinel-guarded mode groups.
fn build_fill_plan(
    cx: &Cx,
    tables: &[TableWord],
    all_coefs: &[(&table::Coef, Type)],
) -> R<FillPlan> {
    let (word_targets, coef_targets) = collect_moving_targets(cx, tables);
    let mut plain_coefs: Vec<(u32, Vec<(u32, bool)>)> = Vec::new();
    let mut guarded_map: BTreeMap<table::ModeDnf, Vec<(u32, GuardedCoef)>> = BTreeMap::new();
    for (ix, targets) in coef_targets {
        let &(coef, ty) = all_coefs
            .get(ix as usize)
            .ok_or("an unknown coefficient word")?;
        match as_single_guarded((coef, ty), targets) {
            Ok((on, gc)) => guarded_map.entry(on).or_default().push((ix, gc)),
            Err(targets) => plain_coefs.push((ix, targets)),
        }
    }
    let sentinel_groups = split_sentinel_groups(&cx.plan.dag, guarded_map, &mut plain_coefs);
    plain_coefs.sort_by_key(|(ix, _)| {
        (
            !is_always_or_coef(&cx.plan.dag, all_coefs[*ix as usize].0),
            *ix,
        )
    });
    Ok(FillPlan {
        word_targets,
        plain_coefs,
        sentinel_groups,
    })
}

// TRLC-LINKS: REQ-TC-954
/// Promotes candidate mode groups that have a disjoint sentinel and sufficient work into
/// [`SentinelGroup`]s, returning rejected entries to `plain_coefs`.
fn split_sentinel_groups(
    dag: &Dag,
    guarded_map: BTreeMap<table::ModeDnf, Vec<(u32, GuardedCoef)>>,
    plain_coefs: &mut Vec<(u32, Vec<(u32, bool)>)>,
) -> Vec<SentinelGroup> {
    let mut sentinel_groups = Vec::new();
    for (on, entries) in guarded_map {
        let sentinel = entries
            .iter()
            .position(|(_, g)| disjoint_from(dag, g.src, g.off));
        let keep = entries.len() >= 2 || entries.iter().any(|(_, g)| src_has_work(dag, g.src));
        match sentinel.filter(|_| keep) {
            Some(sentinel_idx) => sentinel_groups.push(SentinelGroup {
                on,
                sentinel_idx,
                items: entries.into_iter().map(|(_, g)| g).collect(),
            }),
            None => plain_coefs.extend(entries.into_iter().map(|(ix, g)| (ix, g.targets))),
        }
    }
    sentinel_groups
}

/// Emitter for demand-driven table refill (`fill_fast`).
pub(super) struct FillEmit<'a, F> {
    pub(super) em: DagEmitter<'a, F>,
    pub(super) k: Kernel,
}

impl<F: FnMut(&mut Function, Value) -> R<()>> FillEmit<'_, F> {
    // TRLC-LINKS: REQ-TC-954
    /// Stores `v` into every kernel table slot in `targets` inside block `b`.
    pub(super) fn store_targets(&mut self, b: Block, v: Value, targets: &[(u32, bool)]) -> R<()> {
        for &slot in targets {
            let a = bpart_word((self.em.c, b), self.k, slot)?;
            bstore((self.em.c, b), (a, v));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits `v != 0` (when `pos`) or `v == 0` for one mode literal `(n, pos)`.
    fn emit_mode_lit(&mut self, b: Block, state: &mut FillState, (n, pos): (Id, bool)) -> R<Value> {
        let ty = self.em.dag.ty(n);
        let w = self.em.emit_node(b, &mut state.cache, n)?;
        let z = bpush((self.em.c, b), (Opcode::Const, ty), (Imm::Int(0), vec![]));
        let cmp = if pos { Cond::Ne } else { Cond::Eq };
        Ok(bpush(
            (self.em.c, b),
            (Opcode::Cmp, Type::I1),
            (Imm::Cond(cmp), vec![w, z]),
        ))
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits the `i1` conjunction of mode literals `conj`.
    fn emit_mode_conj(
        &mut self,
        b: Block,
        state: &mut FillState,
        conj: &BTreeSet<(Id, bool)>,
    ) -> R<Value> {
        let mut all: Option<Value> = None;
        for &lit_key in conj {
            let lit = self.emit_mode_lit(b, state, lit_key)?;
            all = Some(match all {
                None => lit,
                Some(a) => bpush(
                    (self.em.c, b),
                    (Opcode::And, Type::I1),
                    (Imm::None, vec![a, lit]),
                ),
            });
        }
        Ok(all.unwrap_or_else(|| {
            bpush(
                (self.em.c, b),
                (Opcode::Const, Type::I1),
                (Imm::Int(1), vec![]),
            )
        }))
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits `(m_1 | ... | m_k) != 0` for a disjunction of single positive integer literals.
    fn emit_mode_all_pos_int(
        &mut self,
        b: Block,
        state: &mut FillState,
        d: &table::ModeDnf,
    ) -> R<Value> {
        let mut nodes = d.iter().map(|c| c.iter().next().unwrap().0);
        let first = nodes.next().unwrap();
        let ty = self.em.dag.ty(first);
        let mut acc = self.em.emit_node(b, &mut state.cache, first)?;
        for n in nodes {
            let v = self.em.emit_node(b, &mut state.cache, n)?;
            acc = bpush((self.em.c, b), (Opcode::Or, ty), (Imm::None, vec![acc, v]));
        }
        Ok(to_nonzero((self.em.c, b), (acc, ty)))
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits `mode_cond(d)` into block `b`, caching results in `state.cond_cache` and
    /// collapsing disjunctions of single positive integer literals into an integer `Or`
    /// followed by one compare against zero.
    fn emit_mode_cond(&mut self, b: Block, state: &mut FillState, d: &table::ModeDnf) -> R<Value> {
        if let Some(&v) = state.cond_cache.get(d) {
            return Ok(v);
        }
        if d.is_empty() || d.iter().any(|c| c.is_empty()) {
            let bit = i64::from(!d.is_empty());
            let v = bpush(
                (self.em.c, b),
                (Opcode::Const, Type::I1),
                (Imm::Int(bit), vec![]),
            );
            state.cond_cache.insert(d.clone(), v);
            return Ok(v);
        }
        let all_pos_int = d.len() >= 2 && d.iter().all(|c| self.is_pos_int_unit(c));
        let res = if all_pos_int {
            self.emit_mode_all_pos_int(b, state, d)?
        } else {
            self.emit_mode_dnf_general(b, state, d)?
        };
        state.cond_cache.insert(d.clone(), res);
        Ok(res)
    }

    // TRLC-LINKS: REQ-TC-954
    /// Whether conjunction `c` is a single positive `I32`/`U32` mode literal.
    fn is_pos_int_unit(&self, c: &BTreeSet<(Id, bool)>) -> bool {
        if c.len() != 1 {
            return false;
        }
        let &(n, pos) = c.iter().next().unwrap();
        pos && matches!(self.em.dag.ty(n), Type::I32 | Type::U32)
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits a general `ModeDnf` disjunction as `Or` over its emitted conjunctions.
    fn emit_mode_dnf_general(
        &mut self,
        b: Block,
        state: &mut FillState,
        d: &table::ModeDnf,
    ) -> R<Value> {
        let mut any: Option<Value> = None;
        for conj in d {
            let cval = self.emit_mode_conj(b, state, conj)?;
            any = Some(match any {
                None => cval,
                Some(a) => bpush(
                    (self.em.c, b),
                    (Opcode::Or, Type::I1),
                    (Imm::None, vec![a, cval]),
                ),
            });
        }
        Ok(any.unwrap())
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits a coefficient [`table::Src`] of type `ty` into block `b`.
    fn emit_src(
        &mut self,
        b: Block,
        cache: &mut EmitCache,
        (src, ty): (table::Src, Type),
    ) -> R<Value> {
        match src {
            table::Src::Bits(bits) => Ok(bpush(
                (self.em.c, b),
                (Opcode::Const, ty),
                (Imm::Int(i64::from(bits)), vec![]),
            )),
            table::Src::Node(n) => self.em.emit_node(b, cache, n),
        }
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits a select chain over non-empty guarded `cases` with default bits `off`.
    fn emit_coef_selects(
        &mut self,
        b: Block,
        state: &mut FillState,
        (cases, off, ty): (&[&(table::ModeDnf, table::Src)], u32, Type),
    ) -> R<Value> {
        if cases.len() == 2 && is_complement_dnf(&cases[0].0, &cases[1].0) {
            let on = self.emit_mode_cond(b, state, &cases[0].0)?;
            let v1 = self.emit_src(b, &mut state.cache, (cases[0].1, ty))?;
            let v2 = self.emit_src(b, &mut state.cache, (cases[1].1, ty))?;
            return Ok(bpush(
                (self.em.c, b),
                (Opcode::Select, ty),
                (Imm::None, vec![on, v1, v2]),
            ));
        }
        let mut cur_const: Option<u32> = Some(off);
        let mut v = bpush(
            (self.em.c, b),
            (Opcode::Const, ty),
            (Imm::Int(i64::from(off)), vec![]),
        );
        for (cond, src) in cases.iter().rev() {
            if matches!(src, table::Src::Bits(bits) if cur_const == Some(*bits)) {
                continue;
            }
            cur_const = None;
            let on = self.emit_mode_cond(b, state, cond)?;
            let x = self.emit_src(b, &mut state.cache, (*src, ty))?;
            v = bpush(
                (self.em.c, b),
                (Opcode::Select, ty),
                (Imm::None, vec![on, x, v]),
            );
        }
        Ok(v)
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits one coefficient word `coef` (of type `ty`), skipping no-op cases, collapsing
    /// complementary two-case conditions, memoizing mode conditions, and short-circuiting
    /// always-on OR-product expressions. Returns `(value, active_block)`.
    fn emit_coef(
        &mut self,
        b: Block,
        state: &mut FillState,
        (coef, ty): (&table::Coef, Type),
    ) -> R<(Value, Block)> {
        if let Some(src) = always_src(coef) {
            return match src {
                table::Src::Bits(bits) => Ok((
                    bpush(
                        (self.em.c, b),
                        (Opcode::Const, ty),
                        (Imm::Int(i64::from(bits)), vec![]),
                    ),
                    b,
                )),
                table::Src::Node(n) => self.em.emit_node_or_short(b, &mut state.cache, n),
            };
        }
        let mut cases: Vec<&(table::ModeDnf, table::Src)> = coef.cases.iter().collect();
        while cases
            .last()
            .is_some_and(|(_, src)| matches!(src, table::Src::Bits(bits) if *bits == coef.off))
        {
            cases.pop();
        }
        if cases.is_empty() {
            let v = bpush(
                (self.em.c, b),
                (Opcode::Const, ty),
                (Imm::Int(i64::from(coef.off)), vec![]),
            );
            return Ok((v, b));
        }
        let v = self.emit_coef_selects(b, state, (&cases, coef.off, ty))?;
        Ok((v, b))
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits all moving `Ref::Word` and plain coefficient refills store-as-you-go.
    fn emit_words_and_plain(
        &mut self,
        mut cur_blk: Block,
        state: &mut FillState,
        (plan, all_coefs): (&FillPlan, &[(&table::Coef, Type)]),
    ) -> R<Block> {
        for (&w, targets) in &plan.word_targets {
            let key: Key = (Root::Val(self.em.cx.inst), w);
            let ty = *self
                .em
                .cx
                .lf
                .word_ty
                .get(&key)
                .ok_or("an unknown instance word")?;
            let v = self
                .em
                .load_word(cur_blk, &mut state.cache.words, (&key, ty));
            self.store_targets(cur_blk, v, targets)?;
        }
        for (ix, targets) in &plan.plain_coefs {
            let (coef, ty) = all_coefs[*ix as usize];
            let (v, nb) = self.emit_coef(cur_blk, state, (coef, ty))?;
            cur_blk = nb;
            self.store_targets(cur_blk, v, targets)?;
        }
        Ok(cur_blk)
    }

    // TRLC-LINKS: REQ-TC-954
    /// Loads the sentinel word of `g` in `b` and XORs it with its off-value when non-zero.
    fn emit_sentinel_diff(&mut self, b: Block, g: &SentinelGroup) -> R<Value> {
        let s = &g.items[g.sentinel_idx];
        let sa = bpart_word((self.em.c, b), self.k, s.targets[0])?;
        let bits = bpush(
            (self.em.c, b),
            (Opcode::Load, Type::I32),
            (Imm::None, vec![sa]),
        );
        if s.off == 0 {
            return Ok(bits);
        }
        let off_c = bpush(
            (self.em.c, b),
            (Opcode::Const, Type::I32),
            (Imm::Int(i64::from(s.off)), vec![]),
        );
        Ok(bpush(
            (self.em.c, b),
            (Opcode::Xor, Type::I32),
            (Imm::None, vec![bits, off_c]),
        ))
    }

    // TRLC-LINKS: REQ-TC-954
    /// Stores the constant off-values for every item in `items` inside block `b`.
    fn store_group_off(&mut self, b: Block, items: &[GuardedCoef]) -> R<()> {
        for item in items {
            let v = bpush(
                (self.em.c, b),
                (Opcode::Const, item.ty),
                (Imm::Int(i64::from(item.off)), vec![]),
            );
            self.store_targets(b, v, &item.targets)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits the quiet path (`!any_on`): checks all group sentinels once and skips off-stores
    /// when every sentinel already holds its off-value.
    fn emit_quiet_path(
        &mut self,
        (quiet_chk_blk, quiet_store_blk, all_done): (Block, Block, Block),
        groups: &[SentinelGroup],
    ) -> R<()> {
        let mut any_diff: Option<Value> = None;
        for g in groups {
            let diff = self.emit_sentinel_diff(quiet_chk_blk, g)?;
            any_diff = Some(match any_diff {
                None => diff,
                Some(acc) => bpush(
                    (self.em.c, quiet_chk_blk),
                    (Opcode::Or, Type::I32),
                    (Imm::None, vec![acc, diff]),
                ),
            });
        }
        let diff_nz = to_nonzero((self.em.c, quiet_chk_blk), (any_diff.unwrap(), Type::I32));
        self.em.c.block_mut(quiet_chk_blk).term = Term::CondBr(
            diff_nz,
            Target {
                block: quiet_store_blk,
                args: Vec::new(),
            },
            Target {
                block: all_done,
                args: Vec::new(),
            },
        );
        for g in groups {
            self.store_group_off(quiet_store_blk, &g.items)?;
        }
        self.em.c.block_mut(quiet_store_blk).term = Term::Br(Target {
            block: all_done,
            args: Vec::new(),
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits a light sentinel group branch-free inside `act_blk` (skipping the condition test
    /// when `g.on == union_on`).
    fn emit_light_group(
        &mut self,
        act_blk: Block,
        state: &mut FillState,
        (g, union_on): (&SentinelGroup, &table::ModeDnf),
    ) -> R<()> {
        if g.on == *union_on {
            for item in &g.items {
                let v = self.emit_src(act_blk, &mut state.cache, (item.src, item.ty))?;
                self.store_targets(act_blk, v, &item.targets)?;
            }
            return Ok(());
        }
        let ov = self.emit_mode_cond(act_blk, state, &g.on)?;
        for item in &g.items {
            let on_v = self.emit_src(act_blk, &mut state.cache, (item.src, item.ty))?;
            let off_v = bpush(
                (self.em.c, act_blk),
                (Opcode::Const, item.ty),
                (Imm::Int(i64::from(item.off)), vec![]),
            );
            let v = bpush(
                (self.em.c, act_blk),
                (Opcode::Select, item.ty),
                (Imm::None, vec![ov, on_v, off_v]),
            );
            self.store_targets(act_blk, v, &item.targets)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits the inactive sentinel check and off-store blocks for one heavy sentinel group.
    fn emit_heavy_group_off(
        &mut self,
        (off_chk, off_store, next_blk): (Block, Block, Block),
        g: &SentinelGroup,
    ) -> R<()> {
        let s = &g.items[g.sentinel_idx];
        let sa = bpart_word((self.em.c, off_chk), self.k, s.targets[0])?;
        let cur_bits = bpush(
            (self.em.c, off_chk),
            (Opcode::Load, Type::I32),
            (Imm::None, vec![sa]),
        );
        let off_c = bpush(
            (self.em.c, off_chk),
            (Opcode::Const, Type::I32),
            (Imm::Int(i64::from(s.off)), vec![]),
        );
        let already_off = bpush(
            (self.em.c, off_chk),
            (Opcode::Cmp, Type::I1),
            (Imm::Cond(Cond::Eq), vec![cur_bits, off_c]),
        );
        self.em.c.block_mut(off_chk).term = Term::CondBr(
            already_off,
            Target {
                block: next_blk,
                args: Vec::new(),
            },
            Target {
                block: off_store,
                args: Vec::new(),
            },
        );
        self.store_group_off(off_store, &g.items)?;
        self.em.c.block_mut(off_store).term = Term::Br(Target {
            block: next_blk,
            args: Vec::new(),
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits one heavy sentinel group with a per-group branch on `g.on` and sentinel bypass
    /// on the inactive side, returning the continuation block `next_blk`.
    fn emit_heavy_group(
        &mut self,
        act_blk: Block,
        state: &mut FillState,
        g: &SentinelGroup,
    ) -> R<Block> {
        let ov = self.emit_mode_cond(act_blk, state, &g.on)?;
        let next_blk = self.em.c.add_block();
        let on_blk = self.em.c.add_block();
        let off_chk = self.em.c.add_block();
        let off_store = self.em.c.add_block();
        self.em.c.block_mut(act_blk).term = Term::CondBr(
            ov,
            Target {
                block: on_blk,
                args: Vec::new(),
            },
            Target {
                block: off_chk,
                args: Vec::new(),
            },
        );
        let mut local_cache = state.cache.clone();
        for item in &g.items {
            let v = self.emit_src(on_blk, &mut local_cache, (item.src, item.ty))?;
            self.store_targets(on_blk, v, &item.targets)?;
        }
        self.em.c.block_mut(on_blk).term = Term::Br(Target {
            block: next_blk,
            args: Vec::new(),
        });
        self.emit_heavy_group_off((off_chk, off_store, next_blk), g)?;
        Ok(next_blk)
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits one sentinel group on the active path (branch-free if light, branched if heavy),
    /// returning the continuation block.
    fn emit_active_group(
        &mut self,
        act_blk: Block,
        state: &mut FillState,
        (g, union_on): (&SentinelGroup, &table::ModeDnf),
    ) -> R<Block> {
        if !group_has_heavy_work(&self.em.cx.plan.dag, &g.items) {
            self.emit_light_group(act_blk, state, (g, union_on))?;
            return Ok(act_blk);
        }
        self.emit_heavy_group(act_blk, state, g)
    }

    // TRLC-LINKS: REQ-TC-954
    /// Emits the two-path active/quiet dispatch for `groups` and terminates in `Ret(None)`.
    fn emit_sentinel_groups(
        &mut self,
        cur_blk: Block,
        state: &mut FillState,
        groups: &[SentinelGroup],
    ) -> R<()> {
        let union_on = union_mode_dnf(groups);
        let any_on = self.emit_mode_cond(cur_blk, state, &union_on)?;
        let active_blk = self.em.c.add_block();
        let quiet_chk_blk = self.em.c.add_block();
        let quiet_store_blk = self.em.c.add_block();
        let all_done = self.em.c.add_block();
        self.em.c.block_mut(cur_blk).term = Term::CondBr(
            any_on,
            Target {
                block: active_blk,
                args: Vec::new(),
            },
            Target {
                block: quiet_chk_blk,
                args: Vec::new(),
            },
        );
        self.emit_quiet_path((quiet_chk_blk, quiet_store_blk, all_done), groups)?;
        let mut act_blk = active_blk;
        let mut act_state = state.clone();
        for g in groups {
            act_blk = self.emit_active_group(act_blk, &mut act_state, (g, &union_on))?;
        }
        self.em.c.block_mut(act_blk).term = Term::Br(Target {
            block: all_done,
            args: Vec::new(),
        });
        self.em.c.block_mut(all_done).term = Term::Ret(None);
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-954, REQ-TC-942
/// Demand-driven, store-as-you-go table refill: remaps shadow reads to home words, reuses
/// `post_vals`, groups duplicate table references, simplifies coefficient selects, and
/// skips inactive mode-gated flip-test groups via a bit-exact sentinel check (plus an
/// outer all-quiet bypass across multiple groups). Ends its final block in `Term::Ret(None)`.
pub(super) fn fill_fast<F: FnMut(&mut Function, Value) -> R<()>>(
    (c, start_blk): (&mut Function, Block),
    (cx, k, tables): (&Cx, Kernel, &[TableWord]),
    (post_vals, define_outside): (&BTreeMap<Key, Value>, F),
) -> R<()> {
    let shadow_map = shadow_map_of(cx.plan);
    let all_coefs: Vec<(&table::Coef, Type)> = cx.plan.coefs().collect();
    let plan = build_fill_plan(cx, tables, &all_coefs)?;
    let empty_prev = BTreeMap::new();
    let empty_stored = BTreeMap::new();
    let empty_promoted = BTreeMap::new();
    let empty_lazy = BTreeSet::new();
    let mut state = FillState::default();
    let mut fe = FillEmit {
        em: DagEmitter {
            c,
            cx,
            dag: &cx.plan.dag,
            shadow_map: &shadow_map,
            saved_prev: &empty_prev,
            stored_word: &empty_stored,
            post_vals,
            promoted_emit: &empty_promoted,
            lazy_counters: &empty_lazy,
            lazy_vals: None,
            define_outside,
        },
        k,
    };
    let cur_blk = fe.emit_words_and_plain(start_blk, &mut state, (&plan, &all_coefs))?;
    if plan.sentinel_groups.is_empty() {
        fe.em.c.block_mut(cur_blk).term = Term::Ret(None);
        return Ok(());
    }
    fe.emit_sentinel_groups(cur_blk, &mut state, &plan.sentinel_groups)
}

/// Inputs passed from `exact_whole_fast` into [`fill_sliced`] when `SIR_CLOCK_SLICE=1`.
pub(super) struct SliceFillCtx<'a> {
    pub(super) post_vals: &'a BTreeMap<Key, Value>,
    pub(super) stage_end_vals: &'a BTreeMap<Id, Value>,
    pub(super) stored_word: &'a BTreeMap<Id, Key>,
    pub(super) recorded_ors: &'a [RecordedOr],
    pub(super) slice_plan: &'a mut SlicePlan,
    pub(super) event_mask: Value,
    pub(super) step_val: Option<Value>,
}

/// Moving words, plain coefficients, and sentinel groups guarded by one non-zero Rule-1 bitmask.
#[derive(Default)]
struct Rule1Group {
    words: Vec<(i64, SlotList)>,
    coefs: Vec<(u32, SlotList)>,
    sentinels: Vec<SentinelGroup>,
}

/// Partition of `FillPlan` items by Rule-1 static guard masks.
struct Rule1Split {
    guarded: BTreeMap<u32, Rule1Group>,
    rem_words: Vec<(i64, SlotList)>,
    rem_coefs: Vec<(u32, SlotList)>,
    rem_sentinels: Vec<SentinelGroup>,
}

// TRLC-LINKS: REQ-TC-958
/// Static Rule-1 guard mask for an entire [`SentinelGroup`]: `Some(m)` when both `g.on` and
/// every non-constant `item.src` depend only on guarded words (so the whole group is
/// bit-identical whenever `(event_mask & m) == 0`, even while `g.on` is active).
fn sentinel_rule1_mask(slice: &SlicePlan, dag: &Dag, g: &SentinelGroup) -> Option<u32> {
    let mut mask = slice.dnf_rule1_mask(dag, &g.on)?;
    for item in &g.items {
        if let table::Src::Node(n) = item.src {
            mask |= slice.plan_node_rule1_mask(dag, n)?;
        }
    }
    Some(mask)
}

// TRLC-LINKS: REQ-TC-958
/// Partitions moving words, plain coefficients, and sentinel groups into Rule-1 guarded
/// groups (skipping mask-0 invariants) and remaining items.
fn split_rule1(
    cx: &Cx,
    slice: &SlicePlan,
    (plan, all_coefs): (FillPlan, &[(&table::Coef, Type)]),
    skip_coef: Option<u32>,
) -> Rule1Split {
    let mut guarded: BTreeMap<u32, Rule1Group> = BTreeMap::new();
    let mut rem_words = Vec::new();
    for (w, targets) in plan.word_targets {
        let key: Key = (Root::Val(cx.inst), w);
        match slice.word_guard_mask(&key) {
            Some(0) => {}
            Some(m) => guarded.entry(m).or_default().words.push((w, targets)),
            None => rem_words.push((w, targets)),
        }
    }
    let mut rem_coefs = Vec::new();
    for (ix, targets) in plan.plain_coefs {
        if skip_coef == Some(ix) {
            continue;
        }
        let (coef, _) = all_coefs[ix as usize];
        match slice.coef_rule1_mask(&cx.plan.dag, coef) {
            Some(0) => {}
            Some(m) => guarded.entry(m).or_default().coefs.push((ix, targets)),
            None => rem_coefs.push((ix, targets)),
        }
    }
    let mut rem_sentinels = Vec::new();
    for g in plan.sentinel_groups {
        match sentinel_rule1_mask(slice, &cx.plan.dag, &g) {
            Some(0) => {}
            Some(m) => guarded.entry(m).or_default().sentinels.push(g),
            None => rem_sentinels.push(g),
        }
    }
    Rule1Split {
        guarded,
        rem_words,
        rem_coefs,
        rem_sentinels,
    }
}

// TRLC-LINKS: REQ-TC-958
/// Emits `(event_mask & mask) != 0` in `b`.
fn mask_nonzero((c, b): (&mut Function, Block), event_mask: Value, mask: u32) -> Value {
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
    to_nonzero((c, b), (masked, Type::I32))
}

// TRLC-LINKS: REQ-TC-982
/// Counts uncached ops and loads in `root`'s cone to decide if a `Select` arm justifies
/// branching inside `fill_sliced`.
fn arm_work(dag: &Dag, vals: &BTreeMap<Id, Value>, root: Id) -> usize {
    let mut count = 0usize;
    for id in dag.cone(&[root]) {
        if vals.contains_key(&id) {
            continue;
        }
        match dag.node(id) {
            Node::Prev(_) => count += 1,
            Node::Op(i, _) if i.op != Opcode::Const => count += 1,
            _ => {}
        }
    }
    count
}

// TRLC-LINKS: REQ-TC-982
/// Unemitted pure nodes shared by at least two sentinel groups in `groups`, in ascending
/// topological `Id` order, for hoisting to the top of `active_blk`.
fn shared_sentinel_nodes(
    dag: &Dag,
    vals: &BTreeMap<Id, Value>,
    groups: &[SentinelGroup],
) -> Vec<Id> {
    let mut counts: BTreeMap<Id, usize> = BTreeMap::new();
    for g in groups {
        let roots: Vec<Id> = g
            .items
            .iter()
            .filter_map(|it| match it.src {
                table::Src::Node(n) => Some(n),
                table::Src::Bits(_) => None,
            })
            .collect();
        let mut seen = BTreeSet::new();
        for id in dag.cone(&roots) {
            if !vals.contains_key(&id) && seen.insert(id) {
                *counts.entry(id).or_default() += 1;
            }
        }
    }
    counts
        .into_iter()
        .filter(|&(id, c)| {
            c >= 2
                && !matches!(dag.node(id), Node::Word(_))
                && !matches!(
                    dag.as_op(id).map(|(i, _)| i.op),
                    Some(Opcode::Const | Opcode::Call | Opcode::Div | Opcode::Rem)
                )
        })
        .map(|(id, _)| id)
        .collect()
}

impl<F: FnMut(&mut Function, Value) -> R<()>> FillEmit<'_, F> {
    // TRLC-LINKS: REQ-TC-958
    /// Emits and stores one moving word `(w, targets)` into `cur_blk`.
    fn emit_one_word(
        &mut self,
        cur_blk: Block,
        state: &mut FillState,
        (w, targets): (i64, &[(u32, bool)]),
    ) -> R<()> {
        let key: Key = (Root::Val(self.em.cx.inst), w);
        let ty = *self
            .em
            .cx
            .lf
            .word_ty
            .get(&key)
            .ok_or("an unknown instance word")?;
        let v = self
            .em
            .load_word(cur_blk, &mut state.cache.words, (&key, ty));
        self.store_targets(cur_blk, v, targets)
    }

    // TRLC-LINKS: REQ-TC-958
    /// Emits one Rule-1 guarded sentinel group inside a change-guarded body block (branch-free
    /// when light, branched `on`/`off` when heavy without needing a sentinel load).
    fn emit_rule1_sentinel(
        &mut self,
        cur_blk: Block,
        local: &mut FillState,
        sg: &SentinelGroup,
    ) -> R<Block> {
        let ov = self.emit_mode_cond(cur_blk, local, &sg.on)?;
        if !group_has_heavy_work(&self.em.cx.plan.dag, &sg.items) {
            for item in &sg.items {
                let on_v = self.emit_src(cur_blk, &mut local.cache, (item.src, item.ty))?;
                let off_v = bpush(
                    (self.em.c, cur_blk),
                    (Opcode::Const, item.ty),
                    (Imm::Int(i64::from(item.off)), vec![]),
                );
                let v = bpush(
                    (self.em.c, cur_blk),
                    (Opcode::Select, item.ty),
                    (Imm::None, vec![ov, on_v, off_v]),
                );
                self.store_targets(cur_blk, v, &item.targets)?;
            }
            return Ok(cur_blk);
        }
        let on_blk = self.em.c.add_block();
        let off_blk = self.em.c.add_block();
        let next_blk = self.em.c.add_block();
        let br = |block| Target {
            block,
            args: Vec::new(),
        };
        self.em.c.block_mut(cur_blk).term = Term::CondBr(ov, br(on_blk), br(off_blk));
        let mut on_cache = local.cache.clone();
        for item in &sg.items {
            let v = self.emit_src(on_blk, &mut on_cache, (item.src, item.ty))?;
            self.store_targets(on_blk, v, &item.targets)?;
        }
        self.em.c.block_mut(on_blk).term = Term::Br(br(next_blk));
        self.store_group_off(off_blk, &sg.items)?;
        self.em.c.block_mut(off_blk).term = Term::Br(br(next_blk));
        Ok(next_blk)
    }

    // TRLC-LINKS: REQ-TC-958
    /// Emits all words, plain coefficients, and sentinel groups belonging to one Rule-1 group `g`.
    fn emit_rule1_body(
        &mut self,
        mut cur_blk: Block,
        base_state: &FillState,
        (g, all_coefs): (&Rule1Group, &[(&table::Coef, Type)]),
    ) -> R<Block> {
        let mut local = base_state.clone();
        for (w, targets) in &g.words {
            self.emit_one_word(cur_blk, &mut local, (*w, targets))?;
        }
        for (ix, targets) in &g.coefs {
            let (coef, ty) = all_coefs[*ix as usize];
            let (v, nb) = self.emit_coef(cur_blk, &mut local, (coef, ty))?;
            cur_blk = nb;
            self.store_targets(cur_blk, v, targets)?;
        }
        for sg in &g.sentinels {
            cur_blk = self.emit_rule1_sentinel(cur_blk, &mut local, sg)?;
        }
        Ok(cur_blk)
    }

    // TRLC-LINKS: REQ-TC-958
    /// Emits Rule-1 guarded table word groups behind one outer mask check and per-mask
    /// inner checks, returning the continuation block.
    fn emit_rule1_groups(
        &mut self,
        cur_blk: Block,
        state: &FillState,
        (groups, all_coefs, event_mask): (
            &BTreeMap<u32, Rule1Group>,
            &[(&table::Coef, Type)],
            Value,
        ),
    ) -> R<Block> {
        if groups.is_empty() {
            return Ok(cur_blk);
        }
        let union_m = groups.keys().copied().fold(0u32, |a, b| a | b);
        let any_chg = mask_nonzero((self.em.c, cur_blk), event_mask, union_m);
        let body_blk = self.em.c.add_block();
        let done_blk = self.em.c.add_block();
        let br = |block| Target {
            block,
            args: Vec::new(),
        };
        self.em.c.block_mut(cur_blk).term = Term::CondBr(any_chg, br(body_blk), br(done_blk));
        let mut blk = body_blk;
        if groups.len() == 1 {
            let g = groups.values().next().unwrap();
            blk = self.emit_rule1_body(blk, state, (g, all_coefs))?;
            self.em.c.block_mut(blk).term = Term::Br(br(done_blk));
            return Ok(done_blk);
        }
        for (&m, g) in groups {
            let chg = mask_nonzero((self.em.c, blk), event_mask, m);
            let g_blk = self.em.c.add_block();
            let next_blk = self.em.c.add_block();
            self.em.c.block_mut(blk).term = Term::CondBr(chg, br(g_blk), br(next_blk));
            let end_g = self.emit_rule1_body(g_blk, state, (g, all_coefs))?;
            self.em.c.block_mut(end_g).term = Term::Br(br(next_blk));
            blk = next_blk;
        }
        self.em.c.block_mut(blk).term = Term::Br(br(done_blk));
        Ok(done_blk)
    }

    // TRLC-LINKS: REQ-TC-981
    /// Emits a heavy top-level `Select(c, t, e)` plain coefficient with a branch on `c`
    /// when one arm has substantial uncached work (`>= 6` ops/loads) and the other is cheap.
    fn try_emit_branched_select(
        &mut self,
        b: Block,
        state: &mut FillState,
        n: Id,
    ) -> R<Option<(Value, Block)>> {
        if state.cache.vals.contains_key(&n) {
            return Ok(None);
        }
        let Some([c, t, e]) = self.em.dag.args_of(n, Opcode::Select) else {
            return Ok(None);
        };
        let (c, t, e) = (*c, *t, *e);
        let tw = arm_work(self.em.dag, &state.cache.vals, t);
        let ew = arm_work(self.em.dag, &state.cache.vals, e);
        if tw.max(ew) < 6 || tw.min(ew) > 2 {
            return Ok(None);
        }
        let cv = self.em.emit_node(b, &mut state.cache, c)?;
        let t_blk = self.em.c.add_block();
        let e_blk = self.em.c.add_block();
        let join_blk = self.em.c.add_block();
        let ty = self.em.dag.ty(n);
        let param = self.em.c.new_value(ty);
        self.em.c.block_mut(join_blk).params.push(param);
        let br = |block| Target {
            block,
            args: Vec::new(),
        };
        self.em.c.block_mut(b).term = Term::CondBr(cv, br(t_blk), br(e_blk));
        let mut tc = state.cache.clone();
        let tv = self.em.emit_node(t_blk, &mut tc, t)?;
        self.em.c.block_mut(t_blk).term = Term::Br(Target {
            block: join_blk,
            args: vec![tv],
        });
        let mut ec = state.cache.clone();
        let ev = self.em.emit_node(e_blk, &mut ec, e)?;
        self.em.c.block_mut(e_blk).term = Term::Br(Target {
            block: join_blk,
            args: vec![ev],
        });
        state.cache.vals.insert(n, param);
        Ok(Some((param, join_blk)))
    }

    // TRLC-LINKS: REQ-TC-981
    /// Emits one plain coefficient inside the sliced recompute path, using cross-stage
    /// `OrReusePlan` when matched and branching on heavy top-level `Select`s.
    fn emit_sliced_coef(
        &mut self,
        b: Block,
        state: &mut FillState,
        (coef, ty): (&table::Coef, Type),
        (or_reuse, event_mask): (Option<&OrReusePlan>, Value),
    ) -> R<(Value, Block)> {
        if let Some(table::Src::Node(n)) = always_src(coef) {
            if let Some(reuse) = or_reuse {
                return self
                    .em
                    .emit_node_or_reused(b, &mut state.cache, (n, reuse, event_mask));
            }
            if let Some(res) = self.try_emit_branched_select(b, state, n)? {
                return Ok(res);
            }
            let (v, nb, _) = self.em.emit_node_or_short_sliced(b, &mut state.cache, n)?;
            return Ok((v, nb));
        }
        self.emit_coef(b, state, (coef, ty))
    }

    // TRLC-LINKS: REQ-TC-981
    /// Stores every reused plain coefficient directly from its proved [`NodeReuse`].
    fn emit_reused_coefs(
        &mut self,
        b: Block,
        base_state: &FillState,
        items: &[(u32, SlotList, NodeReuse)],
        all_coefs: &[CoefEntry<'_>],
    ) -> R<()> {
        let mut local = base_state.clone();
        for (ix, targets, reuse) in items {
            let v = match reuse {
                NodeReuse::Val(_, _, val) => *val,
                NodeReuse::StoredWord(_, _, key) => {
                    let ty = all_coefs[*ix as usize].1;
                    self.em.load_word(b, &mut local.cache.words, (key, ty))
                }
            };
            self.store_targets(b, v, targets)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-981
    /// Matches per-term `OrReusePlan` for each coefficient index in `ixs`.
    fn match_or_reuses(
        &self,
        ixs: impl Iterator<Item = u32>,
        all_coefs: &[CoefEntry<'_>],
        sctx: &mut SliceFillCtx<'_>,
    ) -> Vec<Option<OrReusePlan>> {
        ixs.map(|ix| {
            let (coef, _) = all_coefs[ix as usize];
            let table::Src::Node(n) = always_src(coef)? else {
                return None;
            };
            let root = unwrap_or_root(&self.em.cx.plan.dag, n);
            self.em.cx.plan.dag.args_of(root, Opcode::Or)?;
            sctx.slice_plan
                .match_or_reuse(self.em.cx, root, sctx.recorded_ors)
        })
        .collect()
    }

    // TRLC-LINKS: REQ-TC-981
    /// Emits a list of plain coefficients via `emit_sliced_coef` using `or_reuses`.
    fn emit_sliced_coef_list(
        &mut self,
        mut blk: Block,
        base_state: &FillState,
        items: &[CoefItem],
        (all_coefs, or_reuses, event_mask): (&[CoefEntry<'_>], &[Option<OrReusePlan>], Value),
    ) -> R<Block> {
        let mut local = base_state.clone();
        for ((ix, targets), or_r) in items.iter().zip(or_reuses) {
            let (coef, ty) = all_coefs[*ix as usize];
            let (v, nb) =
                self.emit_sliced_coef(blk, &mut local, (coef, ty), (or_r.as_ref(), event_mask))?;
            blk = nb;
            self.store_targets(blk, v, targets)?;
        }
        Ok(blk)
    }

    // TRLC-LINKS: REQ-TC-981
    /// Emits plain coefficients by partitioning into cross-stage `NodeReuse` matches (fast
    /// direct store when `(event_mask & reuse_union) == 0`, or unconditionally when
    /// `in_mode_off` and every match has `mode_off_ok`) and remaining unmatched coefficients.
    fn emit_reusable_coefs(
        &mut self,
        mut cur_blk: Block,
        state: &FillState,
        (items, all_coefs, in_mode_off): (&[CoefItem], &[CoefEntry<'_>], bool),
        sctx: &mut SliceFillCtx<'_>,
    ) -> R<Block> {
        if items.is_empty() {
            return Ok(cur_blk);
        }
        let mut reused = Vec::new();
        let mut plain = Vec::new();
        let mut reuse_union = 0u32;
        let mut all_mo_ok = true;
        for (ix, targets) in items {
            let (coef, _) = all_coefs[*ix as usize];
            let nr = match always_src(coef) {
                Some(table::Src::Node(n)) => sctx.slice_plan.match_node_reuse(
                    self.em.cx,
                    n,
                    (sctx.stage_end_vals, sctx.stored_word),
                ),
                _ => None,
            };
            match nr {
                Some(r) => {
                    let (m, mo_ok) = match r {
                        NodeReuse::Val(m, ok, _) | NodeReuse::StoredWord(m, ok, _) => (m, ok),
                    };
                    reuse_union |= m;
                    all_mo_ok &= mo_ok;
                    reused.push((*ix, targets.clone(), r));
                }
                None => plain.push((*ix, targets.clone())),
            }
        }
        if !reused.is_empty() {
            if reuse_union == 0 || (in_mode_off && all_mo_ok) {
                self.emit_reused_coefs(cur_blk, state, &reused, all_coefs)?;
            } else {
                let or_reuses =
                    self.match_or_reuses(reused.iter().map(|(ix, _, _)| *ix), all_coefs, sctx);
                let reused_items: Vec<CoefItem> =
                    reused.iter().map(|(ix, t, _)| (*ix, t.clone())).collect();
                let chg = mask_nonzero((self.em.c, cur_blk), sctx.event_mask, reuse_union);
                let recomp_blk = self.em.c.add_block();
                let reuse_blk = self.em.c.add_block();
                let done_blk = self.em.c.add_block();
                let br = |block| Target {
                    block,
                    args: Vec::new(),
                };
                self.em.c.block_mut(cur_blk).term =
                    Term::CondBr(chg, br(recomp_blk), br(reuse_blk));
                self.emit_reused_coefs(reuse_blk, state, &reused, all_coefs)?;
                self.em.c.block_mut(reuse_blk).term = Term::Br(br(done_blk));
                let recomp_end = self.emit_sliced_coef_list(
                    recomp_blk,
                    state,
                    &reused_items,
                    (all_coefs, &or_reuses, sctx.event_mask),
                )?;
                self.em.c.block_mut(recomp_end).term = Term::Br(br(done_blk));
                cur_blk = done_blk;
            }
        }
        if !plain.is_empty() {
            let or_reuses = self.match_or_reuses(plain.iter().map(|(ix, _)| *ix), all_coefs, sctx);
            cur_blk = self.emit_sliced_coef_list(
                cur_blk,
                state,
                &plain,
                (all_coefs, &or_reuses, sctx.event_mask),
            )?;
        }
        Ok(cur_blk)
    }

    // TRLC-LINKS: REQ-TC-958, REQ-TC-982
    /// Pass 2 of [`Self::emit_sliced_sentinels_active`]: guards all off-transition stores
    /// behind one `(event_mask & union_mask) != 0` check, and re-tests `g.on` only inside
    /// the rare block where `(event_mask & gm) != 0` so Pass 1 keeps zero materialized `i1`s.
    fn emit_sentinel_off_pass(
        &mut self,
        act_blk: Block,
        base_state: &FillState,
        (groups, off_checks, done_blk): (&[SentinelGroup], &[OffCheck], Block),
        event_mask: Value,
    ) -> R<()> {
        let br = |block| Target {
            block,
            args: Vec::new(),
        };
        let union_m = off_checks.iter().fold(0u32, |a, &(_, m)| a | m);
        if union_m == 0 {
            self.em.c.block_mut(act_blk).term = Term::Br(br(done_blk));
            return Ok(());
        }
        let need_off = mask_nonzero((self.em.c, act_blk), event_mask, union_m);
        let off_pass_blk = self.em.c.add_block();
        self.em.c.block_mut(act_blk).term = Term::CondBr(need_off, br(off_pass_blk), br(done_blk));
        let mut ob = off_pass_blk;
        for &(gi, gm) in off_checks {
            let chg = mask_nonzero((self.em.c, ob), event_mask, gm);
            let chk_blk = self.em.c.add_block();
            let off_store = self.em.c.add_block();
            let next_off = self.em.c.add_block();
            self.em.c.block_mut(ob).term = Term::CondBr(chg, br(chk_blk), br(next_off));
            let mut local = base_state.clone();
            let ov = self.emit_mode_cond(chk_blk, &mut local, &groups[gi].on)?;
            self.em.c.block_mut(chk_blk).term = Term::CondBr(ov, br(next_off), br(off_store));
            self.store_group_off(off_store, &groups[gi].items)?;
            self.em.c.block_mut(off_store).term = Term::Br(br(next_off));
            ob = next_off;
        }
        self.em.c.block_mut(ob).term = Term::Br(br(done_blk));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-980, REQ-TC-982
    /// Emits the active body of `mode_dep_sentinels` (already knowing `union_on` holds):
    /// hoists shared subexpressions, updates active groups in Pass 1 with deferred compares,
    /// and guards off-transitions behind one outer `event_mask` check in Pass 2.
    fn emit_sliced_sentinels_active(
        &mut self,
        mut act_blk: Block,
        base_state: &FillState,
        (groups, union_on, done_blk): (&[SentinelGroup], &table::ModeDnf, Block),
        (slice_plan, event_mask): (&SlicePlan, Value),
    ) -> R<()> {
        let br = |block| Target {
            block,
            args: Vec::new(),
        };
        let mut act_state = base_state.clone();
        let shared = shared_sentinel_nodes(&self.em.cx.plan.dag, &act_state.cache.vals, groups);
        for sn in shared {
            self.em.emit_node(act_blk, &mut act_state.cache, sn)?;
        }
        let mut off_checks: Vec<OffCheck> = Vec::new();
        for (gi, g) in groups.iter().enumerate() {
            if g.on == *union_on {
                for item in &g.items {
                    let v = self.emit_src(act_blk, &mut act_state.cache, (item.src, item.ty))?;
                    self.store_targets(act_blk, v, &item.targets)?;
                }
            } else if let Some(gm) = slice_plan.dnf_rule1_mask(&self.em.cx.plan.dag, &g.on) {
                let mut cond_state = FillState::default();
                let ov = self.emit_mode_cond(act_blk, &mut cond_state, &g.on)?;
                let on_blk = self.em.c.add_block();
                let next_blk = self.em.c.add_block();
                self.em.c.block_mut(act_blk).term = Term::CondBr(ov, br(on_blk), br(next_blk));
                let mut local = act_state.cache.clone();
                for item in &g.items {
                    let v = self.emit_src(on_blk, &mut local, (item.src, item.ty))?;
                    self.store_targets(on_blk, v, &item.targets)?;
                }
                self.em.c.block_mut(on_blk).term = Term::Br(br(next_blk));
                if gm != 0 {
                    off_checks.push((gi, gm));
                }
                act_blk = next_blk;
            } else {
                act_blk = self.emit_heavy_group(act_blk, &mut act_state, g)?;
            }
        }
        self.emit_sentinel_off_pass(
            act_blk,
            base_state,
            (groups, &off_checks, done_blk),
            event_mask,
        )
    }

    // TRLC-LINKS: REQ-TC-980, REQ-TC-982
    /// Emits mode-dependent sentinel groups with outer `union_on` dispatch and two-pass
    /// active/off handling.
    fn emit_sliced_sentinels(
        &mut self,
        cur_blk: Block,
        state: &FillState,
        (groups, done_blk): (&[SentinelGroup], Block),
        (slice_plan, event_mask): (&SlicePlan, Value),
    ) -> R<()> {
        let br = |block| Target {
            block,
            args: Vec::new(),
        };
        if groups.is_empty() {
            self.em.c.block_mut(cur_blk).term = Term::Br(br(done_blk));
            return Ok(());
        }
        let union_on = union_mode_dnf(groups);
        let mut sent_state = state.clone();
        let any_on = self.emit_mode_cond(cur_blk, &mut sent_state, &union_on)?;
        let not_any_on = bpush(
            (self.em.c, cur_blk),
            (Opcode::Not, Type::I1),
            (Imm::None, vec![any_on]),
        );
        let quiet_chk_blk = self.em.c.add_block();
        let quiet_store_blk = self.em.c.add_block();
        let active_blk = self.em.c.add_block();
        self.em.c.block_mut(cur_blk).term =
            Term::CondBr(not_any_on, br(quiet_chk_blk), br(active_blk));
        self.emit_quiet_path((quiet_chk_blk, quiet_store_blk, done_blk), groups)?;
        self.emit_sliced_sentinels_active(
            active_blk,
            &sent_state,
            (groups, &union_on, done_blk),
            (slice_plan, event_mask),
        )
    }

    // TRLC-LINKS: REQ-TC-958, REQ-TC-980
    /// Emits `expected ^ table[sentinel_slot]` for one [`SwitchGroup`], hoisting integer
    /// constants in `consts`, and returning `(loaded_w, diff_i32)`.
    fn emit_switch_diff(
        &mut self,
        b: Block,
        g: &SwitchGroup,
        consts: &mut BTreeMap<u32, Value>,
    ) -> R<(Value, Value)> {
        let mut local_words = BTreeMap::new();
        let w = self.em.load_word(b, &mut local_words, (&g.key, g.key_ty));
        let s = &g.items[g.sentinel_idx];
        let sa = bpart_word((self.em.c, b), self.k, s.targets[0])?;
        let cur = bpush(
            (self.em.c, b),
            (Opcode::Load, Type::I32),
            (Imm::None, vec![sa]),
        );
        let mut get_c = |c: &mut Function, bits: u32| -> Value {
            *consts.entry(bits).or_insert_with(|| {
                bpush(
                    (c, b),
                    (Opcode::Const, Type::I32),
                    (Imm::Int(i64::from(bits)), vec![]),
                )
            })
        };
        let on_c = get_c(self.em.c, s.on);
        let off_c = get_c(self.em.c, s.off);
        let w_nz = to_nonzero((self.em.c, b), (w, g.key_ty));
        let exp = bpush(
            (self.em.c, b),
            (Opcode::Select, Type::I32),
            (Imm::None, vec![w_nz, on_c, off_c]),
        );
        let diff = bpush(
            (self.em.c, b),
            (Opcode::Xor, Type::I32),
            (Imm::None, vec![exp, cur]),
        );
        Ok((w, diff))
    }

    // TRLC-LINKS: REQ-TC-958, REQ-TC-983
    /// Emits the per-group sentinel mismatch words `d_i` and their bitwise OR across all
    /// [`SwitchGroup`]s (`0` iff every switch group's table slots already match their
    /// post-iteration switch words).
    fn emit_switch_check(&mut self, b: Block, groups: &[SwitchGroup]) -> R<(Value, Vec<Value>)> {
        let mut consts = BTreeMap::new();
        let mut diffs = Vec::with_capacity(groups.len());
        let mut acc: Option<Value> = None;
        for g in groups {
            let (_, d) = self.emit_switch_diff(b, g, &mut consts)?;
            diffs.push(d);
            acc = Some(match acc {
                None => d,
                Some(a) => bpush(
                    (self.em.c, b),
                    (Opcode::Or, Type::I32),
                    (Imm::None, vec![a, d]),
                ),
            });
        }
        Ok((acc.unwrap(), diffs))
    }

    // TRLC-LINKS: REQ-TC-958, REQ-TC-980
    /// Stores every item of one [`SwitchGroup`] using already-loaded switch word `w`.
    fn emit_switch_group_stores(&mut self, b: Block, g: &SwitchGroup, w: Value) -> R<()> {
        let w_nz = to_nonzero((self.em.c, b), (w, g.key_ty));
        for item in &g.items {
            let on_v = bpush(
                (self.em.c, b),
                (Opcode::Const, item.ty),
                (Imm::Int(i64::from(item.on)), vec![]),
            );
            let off_v = bpush(
                (self.em.c, b),
                (Opcode::Const, item.ty),
                (Imm::Int(i64::from(item.off)), vec![]),
            );
            let v = bpush(
                (self.em.c, b),
                (Opcode::Select, item.ty),
                (Imm::None, vec![w_nz, on_v, off_v]),
            );
            self.store_targets(b, v, &item.targets)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-958, REQ-TC-983
    /// Updates only those [`SwitchGroup`]s whose pre-computed sentinel mismatch `diffs[i]` is
    /// non-zero, skipped in one test when `any_sw_diff == 0`. Reloads `g.key` only inside the
    /// changed band's store block.
    fn emit_switch_groups(
        &mut self,
        cur_blk: Block,
        groups: &[SwitchGroup],
        sw_check: Option<(Value, &[Value])>,
    ) -> R<Block> {
        let Some((sw_diff, diffs)) = sw_check else {
            return Ok(cur_blk);
        };
        let br = |block| Target {
            block,
            args: Vec::new(),
        };
        let has_sw = to_nonzero((self.em.c, cur_blk), (sw_diff, Type::I32));
        let body_blk = self.em.c.add_block();
        let done_blk = self.em.c.add_block();
        self.em.c.block_mut(cur_blk).term = Term::CondBr(has_sw, br(body_blk), br(done_blk));
        if groups.len() == 1 {
            let mut lw = BTreeMap::new();
            let g = &groups[0];
            let w = self.em.load_word(body_blk, &mut lw, (&g.key, g.key_ty));
            self.emit_switch_group_stores(body_blk, g, w)?;
            self.em.c.block_mut(body_blk).term = Term::Br(br(done_blk));
            return Ok(done_blk);
        }
        let mut blk = body_blk;
        for (g, &d) in groups.iter().zip(diffs) {
            let chg = to_nonzero((self.em.c, blk), (d, Type::I32));
            let g_blk = self.em.c.add_block();
            let next_blk = self.em.c.add_block();
            self.em.c.block_mut(blk).term = Term::CondBr(chg, br(g_blk), br(next_blk));
            let mut lw = BTreeMap::new();
            let w = self.em.load_word(g_blk, &mut lw, (&g.key, g.key_ty));
            self.emit_switch_group_stores(g_blk, g, w)?;
            self.em.c.block_mut(g_blk).term = Term::Br(br(next_blk));
            blk = next_blk;
        }
        self.em.c.block_mut(blk).term = Term::Br(br(done_blk));
        Ok(done_blk)
    }

    // TRLC-LINKS: REQ-TC-980
    /// Emits bitwise integer OR `m_0 | ... | m_{k-1}` (or `i1` OR if types differ) across
    /// `mode_words` into `cur_blk`.
    fn emit_any_mode_raw(
        &mut self,
        cur_blk: Block,
        state: &mut FillState,
        mode_words: &[Key],
    ) -> AnyModeInfo {
        let mut acc: Option<(Value, Type)> = None;
        for m in mode_words {
            let ty = self.em.cx.lf.word_ty[m];
            let v = self.em.load_word(cur_blk, &mut state.cache.words, (m, ty));
            acc = Some(match acc {
                None => (v, ty),
                Some((a, aty)) if aty == ty && matches!(ty, Type::I32 | Type::U32) => (
                    bpush(
                        (self.em.c, cur_blk),
                        (Opcode::Or, ty),
                        (Imm::None, vec![a, v]),
                    ),
                    ty,
                ),
                Some((a, aty)) => {
                    let ai = to_nonzero((self.em.c, cur_blk), (a, aty));
                    let vi = to_nonzero((self.em.c, cur_blk), (v, ty));
                    (
                        bpush(
                            (self.em.c, cur_blk),
                            (Opcode::Or, Type::I1),
                            (Imm::None, vec![ai, vi]),
                        ),
                        Type::I1,
                    )
                }
            });
        }
        let (v, ty) = acc.unwrap();
        if matches!(ty, Type::I32 | Type::U32) {
            AnyModeInfo {
                raw: Some((v, ty)),
                nz: None,
            }
        } else {
            AnyModeInfo {
                raw: None,
                nz: Some(to_nonzero((self.em.c, cur_blk), (v, ty))),
            }
        }
    }
}

/// Resolved `any_mode_nz` representation: prefers raw `i32`/`u32` bitwise OR (avoiding `i1`
/// materialization across blocks) with `i1` fallback.
struct AnyModeInfo {
    raw: Option<(Value, Type)>,
    nz: Option<Value>,
}

impl AnyModeInfo {
    // TRLC-LINKS: REQ-TC-980
    /// Emits a fresh local `i1` nonzero test in block `b` (or returns cached `nz`).
    fn as_i1(&self, c: &mut Function, b: Block) -> Value {
        if let Some((v, ty)) = self.raw {
            to_nonzero((c, b), (v, ty))
        } else {
            self.nz.unwrap()
        }
    }
}

// TRLC-LINKS: REQ-TC-958
/// Recognizes a single-literal `ModeDnf` testing integer word `Prev(k)` (`!= 0` or `== 0`),
/// returning `(home_key, key_ty, positive)`.
fn single_word_lit(
    dag: &Dag,
    shadow_map: &BTreeMap<Key, Key>,
    dnf: &table::ModeDnf,
) -> Option<(Key, Type, bool)> {
    if dnf.len() != 1 {
        return None;
    }
    let conj = dnf.iter().next().unwrap();
    if conj.len() != 1 {
        return None;
    }
    let &(n, pos) = conj.iter().next().unwrap();
    let Node::Prev(k) = dag.node(n) else {
        return None;
    };
    let ty = dag.ty(n);
    if !matches!(ty, Type::I32 | Type::U32) {
        return None;
    }
    Some((shadow_map.get(k).unwrap_or(k).clone(), ty, pos))
}

// TRLC-LINKS: REQ-TC-958
/// Constant 32-bit bit pattern of `src` when it is either `Src::Bits` or a constant DAG node.
fn src_const_bits(dag: &Dag, src: table::Src) -> Option<u32> {
    match src {
        table::Src::Bits(b) => Some(b),
        table::Src::Node(n) => dag.const_of(n).map(|c| c as u32),
    }
}

// TRLC-LINKS: REQ-TC-958
/// Recognizes a 2-state constant-switched plain coefficient driven by one integer word.
fn as_two_state_switch(
    dag: &Dag,
    shadow_map: &BTreeMap<Key, Key>,
    (coef, ty): CoefEntry<'_>,
    targets: SlotList,
) -> Result<(Key, Type, SwitchItem), SlotList> {
    let mut cases: Vec<&(table::ModeDnf, table::Src)> = coef.cases.iter().collect();
    while cases
        .last()
        .is_some_and(|(_, src)| src_const_bits(dag, *src) == Some(coef.off))
    {
        cases.pop();
    }
    match cases.as_slice() {
        [(dnf, src)] => {
            let (Some((k, kty, pos)), Some(bits)) = (
                single_word_lit(dag, shadow_map, dnf),
                src_const_bits(dag, *src),
            ) else {
                return Err(targets);
            };
            let (on, off) = if pos {
                (bits, coef.off)
            } else {
                (coef.off, bits)
            };
            if on == off {
                return Err(targets);
            }
            Ok((
                k,
                kty,
                SwitchItem {
                    on,
                    off,
                    ty,
                    targets,
                },
            ))
        }
        [(d0, s0), (d1, s1)] => {
            let (Some((k0, kty, p0)), Some((k1, _, p1)), Some(b0), Some(b1)) = (
                single_word_lit(dag, shadow_map, d0),
                single_word_lit(dag, shadow_map, d1),
                src_const_bits(dag, *s0),
                src_const_bits(dag, *s1),
            ) else {
                return Err(targets);
            };
            if k0 != k1 || p0 == p1 || b0 == b1 {
                return Err(targets);
            }
            let (on, off) = if p0 { (b0, b1) } else { (b1, b0) };
            Ok((
                k0,
                kty,
                SwitchItem {
                    on,
                    off,
                    ty,
                    targets,
                },
            ))
        }
        _ => Err(targets),
    }
}

// TRLC-LINKS: REQ-TC-958
/// Recognizes a [`SentinelGroup`] whose items are all 2-state constant values driven by one
/// integer word, allowing it to merge into a [`SwitchGroup`].
fn sentinel_as_switch(
    dag: &Dag,
    shadow_map: &BTreeMap<Key, Key>,
    g: &SentinelGroup,
) -> Option<(Key, Type, Vec<SwitchItem>)> {
    let (k, kty, pos) = single_word_lit(dag, shadow_map, &g.on)?;
    let mut items = Vec::with_capacity(g.items.len());
    for it in &g.items {
        let bits = src_const_bits(dag, it.src)?;
        let (on, off) = if pos { (bits, it.off) } else { (it.off, bits) };
        if on == off {
            return None;
        }
        items.push(SwitchItem {
            on,
            off,
            ty: it.ty,
            targets: it.targets.clone(),
        });
    }
    Some((k, kty, items))
}

// TRLC-LINKS: REQ-TC-980
/// Whether `dnf` is exactly the disjunction of positive literals `(Prev(m), true)` for `m`
/// in `mode_words` (after shadow remapping).
fn dnf_matches_mode_words(
    dag: &Dag,
    shadow_map: &BTreeMap<Key, Key>,
    dnf: &table::ModeDnf,
    mode_words: &[Key],
) -> bool {
    let mut keys = BTreeSet::new();
    for conj in dnf {
        if conj.len() != 1 {
            return false;
        }
        let &(n, pos) = conj.iter().next().unwrap();
        let Node::Prev(k) = dag.node(n) else {
            return false;
        };
        if !pos {
            return false;
        }
        keys.insert(shadow_map.get(k).unwrap_or(k).clone());
    }
    let want: BTreeSet<Key> = mode_words.iter().cloned().collect();
    keys == want
}

// TRLC-LINKS: REQ-TC-959
/// Resolves `elapsed + 1` in `cur_blk`, reusing `step_val` when already computed in `exact`.
fn resolve_step(
    (c, cur_blk): (&mut Function, Block),
    (cx, k): (&Cx, Kernel),
    step_val: Option<Value>,
) -> R<Value> {
    if let Some(s) = step_val {
        return Ok(s);
    }
    let el_word = cx
        .elapsed_word
        .ok_or("incremental budget without an elapsed word")?;
    let el = load_elapsed((c, cur_blk.0 as usize), (k.0, el_word));
    let one = bpush(
        (c, cur_blk),
        (Opcode::Const, Type::I32),
        (Imm::Int(1), vec![]),
    );
    Ok(bpush(
        (c, cur_blk),
        (Opcode::Add, Type::I32),
        (Imm::None, vec![el, one]),
    ))
}

// TRLC-LINKS: REQ-TC-980
/// Reuses an already-computed `any_gate_raw` (preferred, avoids `i1` materialization) or
/// `any_gate_nz` from `recorded_ors` when its tested home mode words match `mode_words`.
fn find_reused_any_mode(recorded_ors: &[RecordedOr], mode_words: &[Key]) -> Option<AnyModeInfo> {
    let want: BTreeSet<Key> = mode_words.iter().cloned().collect();
    if let Some((v, ty)) = recorded_ors.iter().find_map(|r| {
        let (keys, val, ty) = r.any_gate_raw.as_ref()?;
        (*keys == want && matches!(ty, Type::I32 | Type::U32)).then_some((*val, *ty))
    }) {
        return Some(AnyModeInfo {
            raw: Some((v, ty)),
            nz: None,
        });
    }
    recorded_ors.iter().find_map(|r| {
        let (keys, val) = r.any_gate_nz.as_ref()?;
        (*keys == want).then_some(AnyModeInfo {
            raw: None,
            nz: Some(*val),
        })
    })
}

/// Partitioned refill plan produced for [`fill_sliced`].
struct SlicedFillPlan {
    budget_plan: Option<BudgetSlicePlan>,
    r1: Rule1Split,
    switch_groups: Vec<SwitchGroup>,
    uncond_coefs: Vec<CoefItem>,
    mode_dep_coefs: Vec<CoefItem>,
    mode_dep_sentinels: Vec<SentinelGroup>,
    other_sentinels: Vec<SentinelGroup>,
    all_mo_mask: u32,
    /// When `Some(zm)`, all `mode_dep_coefs` stay unchanged whenever all mode words are 0
    /// both before and after the fire and `(event_mask & zm) == 0`.
    mode_zero_stay_mask: Option<u32>,
}

impl SlicedFillPlan {
    // TRLC-LINKS: REQ-TC-958, REQ-TC-959, REQ-TC-980
    /// Classifies moving table words, plain coefficients, sentinel groups, and the segment
    /// budget into incremental, Rule-1, 2-state switch, mode-dependent, and unconditional sets.
    fn build(
        cx: &Cx,
        tables: &[TableWord],
        all_coefs: &[CoefEntry<'_>],
        shadow_map: &BTreeMap<Key, Key>,
        slice_plan: &mut SlicePlan,
    ) -> R<Self> {
        let plan = build_fill_plan(cx, tables, all_coefs)?;
        let budget_plan = BudgetSlicePlan::build(cx, slice_plan, tables);
        let r1 = split_rule1(
            cx,
            slice_plan,
            (plan, all_coefs),
            budget_plan.as_ref().map(|b| b.budget_ix),
        );
        let mut switch_map: BTreeMap<Key, (Type, Vec<SwitchItem>)> = BTreeMap::new();
        let mut uncond_coefs = Vec::new();
        let mut mode_dep_coefs = Vec::new();
        let mut all_mo_mask = 0u32;
        let mut mode_zero_stay_mask: Option<u32> = Some(0);
        for (ix, targets) in r1.rem_coefs {
            let entry = all_coefs[ix as usize];
            let mo = match always_src(entry.0) {
                Some(table::Src::Node(n)) => slice_plan.plan_node_mode_off_mask(cx, n),
                _ => None,
            };
            match mo {
                Some((m, zm)) => {
                    all_mo_mask |= m;
                    mode_zero_stay_mask = mode_zero_stay_mask.and_then(|a| zm.map(|z| a | z));
                    mode_dep_coefs.push((ix, targets));
                }
                None => match as_two_state_switch(&cx.plan.dag, shadow_map, entry, targets) {
                    Ok((k, kty, item)) => switch_map
                        .entry(k)
                        .or_insert_with(|| (kty, Vec::new()))
                        .1
                        .push(item),
                    Err(targets) => uncond_coefs.push((ix, targets)),
                },
            }
        }
        let mut mode_dep_sentinels = Vec::new();
        let mut other_sentinels = Vec::new();
        for g in r1.rem_sentinels {
            let off_when_zero = slice_plan.dnf_is_false_when_modes_off(&cx.plan.dag, &g.on);
            let gm = slice_plan.dnf_rule1_mask(&cx.plan.dag, &g.on);
            match (off_when_zero, gm) {
                (true, Some(m)) => {
                    all_mo_mask |= m;
                    mode_dep_sentinels.push(g);
                }
                _ => match sentinel_as_switch(&cx.plan.dag, shadow_map, &g) {
                    Some((k, kty, items)) => switch_map
                        .entry(k)
                        .or_insert_with(|| (kty, Vec::new()))
                        .1
                        .extend(items),
                    None => other_sentinels.push(g),
                },
            }
        }
        let switch_groups: Vec<SwitchGroup> = switch_map
            .into_iter()
            .map(|(key, (key_ty, items))| {
                let sentinel_idx = items
                    .iter()
                    .position(|it| it.on == 0 || it.off == 0)
                    .unwrap_or(0);
                SwitchGroup {
                    key,
                    key_ty,
                    sentinel_idx,
                    items,
                }
            })
            .collect();
        Ok(Self {
            budget_plan,
            r1: Rule1Split {
                guarded: r1.guarded,
                rem_words: r1.rem_words,
                rem_coefs: Vec::new(),
                rem_sentinels: Vec::new(),
            },
            switch_groups,
            uncond_coefs,
            mode_dep_coefs,
            mode_dep_sentinels,
            other_sentinels,
            all_mo_mask,
            mode_zero_stay_mask,
        })
    }

    // TRLC-LINKS: REQ-TC-980
    /// Whether all refill work is skippable on a quiet no-event fire behind one top-level check.
    fn can_quiet_exit(&self) -> bool {
        let has_work = self.budget_plan.is_some()
            || !self.r1.guarded.is_empty()
            || !self.switch_groups.is_empty()
            || self.has_mode_work();
        has_work
            && self.r1.rem_words.is_empty()
            && self.uncond_coefs.is_empty()
            && self.other_sentinels.is_empty()
            && self
                .budget_plan
                .as_ref()
                .is_none_or(|bp| bp.all_mask.is_some())
    }

    // TRLC-LINKS: REQ-TC-980
    /// Whether any mode-dependent plain coefficients or sentinel groups exist.
    fn has_mode_work(&self) -> bool {
        !self.mode_dep_coefs.is_empty() || !self.mode_dep_sentinels.is_empty()
    }

    // TRLC-LINKS: REQ-TC-980
    /// Union of all `event_mask` bits that can trigger any refill work.
    fn all_used_mask(&self) -> u32 {
        let bm = self
            .budget_plan
            .as_ref()
            .and_then(|bp| bp.all_mask)
            .unwrap_or(0);
        let rm = self.r1.guarded.keys().copied().fold(0u32, |a, b| a | b);
        bm | rm | self.all_mo_mask
    }
}

// TRLC-LINKS: REQ-TC-980
/// Bitwise-ORs an optional `i32` trigger `term` onto `acc` in block `b`.
fn or_opt_i32((c, b): (&mut Function, Block), acc: Option<Value>, term: Value) -> Value {
    match acc {
        None => term,
        Some(a) => bpush((c, b), (Opcode::Or, Type::I32), (Imm::None, vec![a, term])),
    }
}

// TRLC-LINKS: REQ-TC-983
/// Emits the straight-line quiet no-event fast exit with zero `i1` materialization (after
/// any [`SwitchGroup`] updates): ORs `event_mask & all_m` and `any_mode_raw`, checks `!= 0`,
/// then checks `d_new <= 0`, falling straight through to store `d_new` and `Ret(None)`.
fn emit_quiet_fast_exit<F: FnMut(&mut Function, Value) -> R<()>>(
    fe: &mut FillEmit<'_, F>,
    mut cur_blk: Block,
    sp: &SlicedFillPlan,
    (budget_step, any_mode, event_mask): (Option<&BudgetStep>, Option<&AnyModeInfo>, Value),
) -> R<Option<Block>> {
    let mut comb: Option<Value> = None;
    let all_m = sp.all_used_mask();
    if all_m != 0 {
        let mc = bpush(
            (fe.em.c, cur_blk),
            (Opcode::Const, Type::I32),
            (Imm::Int(i64::from(all_m)), vec![]),
        );
        let masked = bpush(
            (fe.em.c, cur_blk),
            (Opcode::And, Type::I32),
            (Imm::None, vec![event_mask, mc]),
        );
        comb = Some(or_opt_i32((fe.em.c, cur_blk), comb, masked));
    }
    let mut extra_mode_i1: Option<Value> = None;
    if let Some(am) = any_mode {
        match am.raw {
            Some((v, Type::I32)) => comb = Some(or_opt_i32((fe.em.c, cur_blk), comb, v)),
            Some((v, Type::U32)) => {
                let vi = bpush(
                    (fe.em.c, cur_blk),
                    (Opcode::Bitcast, Type::I32),
                    (Imm::None, vec![v]),
                );
                comb = Some(or_opt_i32((fe.em.c, cur_blk), comb, vi));
            }
            _ => extra_mode_i1 = am.nz,
        }
    }
    let d_new = budget_step.and_then(|bs| bs.d_new);
    if comb.is_none() && extra_mode_i1.is_none() && d_new.is_none() {
        fe.em.c.block_mut(cur_blk).term = Term::Ret(None);
        return Ok(None);
    }
    let work_blk = fe.em.c.add_block();
    let br = |block| Target {
        block,
        args: Vec::new(),
    };
    if let Some(cv) = comb {
        let nz = to_nonzero((fe.em.c, cur_blk), (cv, Type::I32));
        let next_blk = fe.em.c.add_block();
        fe.em.c.block_mut(cur_blk).term = Term::CondBr(nz, br(work_blk), br(next_blk));
        cur_blk = next_blk;
    }
    if let Some(am_i1) = extra_mode_i1 {
        let next_blk = fe.em.c.add_block();
        fe.em.c.block_mut(cur_blk).term = Term::CondBr(am_i1, br(work_blk), br(next_blk));
        cur_blk = next_blk;
    }
    if let Some(dn) = d_new {
        let zero = bpush(
            (fe.em.c, cur_blk),
            (Opcode::Const, Type::I32),
            (Imm::Int(0), vec![]),
        );
        let expired = bpush(
            (fe.em.c, cur_blk),
            (Opcode::Cmp, Type::I1),
            (Imm::Cond(Cond::Le), vec![dn, zero]),
        );
        let quiet_ret_blk = fe.em.c.add_block();
        fe.em.c.block_mut(cur_blk).term = Term::CondBr(expired, br(work_blk), br(quiet_ret_blk));
        if let Some(bp) = &sp.budget_plan {
            fe.store_targets(quiet_ret_blk, dn, &bp.budget_slots)?;
        }
        fe.em.c.block_mut(quiet_ret_blk).term = Term::Ret(None);
    } else {
        fe.em.c.block_mut(cur_blk).term = Term::Ret(None);
    }
    Ok(Some(work_blk))
}

// TRLC-LINKS: REQ-TC-980, REQ-TC-981, REQ-TC-982
/// Emits mode-dependent coefficient and sentinel refills split into Path 1 (`any_mode != 0`,
/// active tone) and Path 2 (`any_mode == 0 && (event_mask & all_mo_mask) != 0`, skipping all
/// stores via disjoint off-sentinels when modes stayed 0 across the fire).
fn emit_mode_work<F: FnMut(&mut Function, Value) -> R<()>>(
    fe: &mut FillEmit<'_, F>,
    cur_blk: Block,
    state: &FillState,
    (sp, all_coefs, shadow_map, am): (
        &SlicedFillPlan,
        &[CoefEntry<'_>],
        &BTreeMap<Key, Key>,
        &AnyModeInfo,
    ),
    sctx: &mut SliceFillCtx<'_>,
) -> R<Block> {
    let br = |block| Target {
        block,
        args: Vec::new(),
    };
    let mode_words = &sctx.slice_plan.mode_off.as_ref().unwrap().mode_words;
    let union_on =
        (!sp.mode_dep_sentinels.is_empty()).then(|| union_mode_dnf(&sp.mode_dep_sentinels));
    let union_matches = union_on
        .as_ref()
        .is_some_and(|u| dnf_matches_mode_words(&fe.em.cx.plan.dag, shadow_map, u, mode_words));
    let active_mode_blk = fe.em.c.add_block();
    let maybe_off_blk = fe.em.c.add_block();
    let after_mode_blk = fe.em.c.add_block();
    let am_i1 = am.as_i1(fe.em.c, cur_blk);
    fe.em.c.block_mut(cur_blk).term = Term::CondBr(am_i1, br(active_mode_blk), br(maybe_off_blk));

    // Path 1: at least one mode word is non-zero.
    let sent_blk = fe.emit_reusable_coefs(
        active_mode_blk,
        state,
        (&sp.mode_dep_coefs, all_coefs, false),
        sctx,
    )?;
    if let Some(ref u) = union_on {
        if union_matches {
            fe.emit_sliced_sentinels_active(
                sent_blk,
                state,
                (&sp.mode_dep_sentinels, u, after_mode_blk),
                (sctx.slice_plan, sctx.event_mask),
            )?;
        } else {
            fe.emit_sliced_sentinels(
                sent_blk,
                state,
                (&sp.mode_dep_sentinels, after_mode_blk),
                (sctx.slice_plan, sctx.event_mask),
            )?;
        }
    } else {
        fe.em.c.block_mut(sent_blk).term = Term::Br(br(after_mode_blk));
    }

    // Path 2: all mode words are currently 0; skip unless a mode word could have transitioned
    // 1 -> 0, and even then skip both coefs and sentinels if all disjoint off-sentinels
    // already hold their off values. Inside `work_blk`, `!any_mode` is almost always reached
    // because `(event_mask & all_mo_mask) != 0`, so put `off_mode_blk` on the fall-through
    // false edge (`mo_zero` jumps out to `after_mode_blk`).
    if sp.all_mo_mask == 0 {
        fe.em.c.block_mut(maybe_off_blk).term = Term::Br(br(after_mode_blk));
        return Ok(after_mode_blk);
    }
    let mc = bpush(
        (fe.em.c, maybe_off_blk),
        (Opcode::Const, Type::I32),
        (Imm::Int(i64::from(sp.all_mo_mask)), vec![]),
    );
    let masked = bpush(
        (fe.em.c, maybe_off_blk),
        (Opcode::And, Type::I32),
        (Imm::None, vec![sctx.event_mask, mc]),
    );
    let z32 = bpush(
        (fe.em.c, maybe_off_blk),
        (Opcode::Const, Type::I32),
        (Imm::Int(0), vec![]),
    );
    let mo_zero = bpush(
        (fe.em.c, maybe_off_blk),
        (Opcode::Cmp, Type::I1),
        (Imm::Cond(Cond::Eq), vec![masked, z32]),
    );
    let off_mode_blk = fe.em.c.add_block();
    fe.em.c.block_mut(maybe_off_blk).term =
        Term::CondBr(mo_zero, br(after_mode_blk), br(off_mode_blk));
    if let Some(zm) = sp.mode_zero_stay_mask.filter(|_| union_matches) {
        let mut any_diff: Option<Value> = None;
        for g in &sp.mode_dep_sentinels {
            let diff = fe.emit_sentinel_diff(off_mode_blk, g)?;
            any_diff = Some(or_opt_i32((fe.em.c, off_mode_blk), any_diff, diff));
        }
        if zm != 0 {
            let mc = bpush(
                (fe.em.c, off_mode_blk),
                (Opcode::Const, Type::I32),
                (Imm::Int(i64::from(zm)), vec![]),
            );
            let zm_v = bpush(
                (fe.em.c, off_mode_blk),
                (Opcode::And, Type::I32),
                (Imm::None, vec![sctx.event_mask, mc]),
            );
            any_diff = Some(or_opt_i32((fe.em.c, off_mode_blk), any_diff, zm_v));
        }
        let diff_nz = to_nonzero((fe.em.c, off_mode_blk), (any_diff.unwrap(), Type::I32));
        let off_store_blk = fe.em.c.add_block();
        fe.em.c.block_mut(off_mode_blk).term =
            Term::CondBr(diff_nz, br(off_store_blk), br(after_mode_blk));
        let end_c = fe.emit_reusable_coefs(
            off_store_blk,
            state,
            (&sp.mode_dep_coefs, all_coefs, true),
            sctx,
        )?;
        for g in &sp.mode_dep_sentinels {
            fe.store_group_off(end_c, &g.items)?;
        }
        fe.em.c.block_mut(end_c).term = Term::Br(br(after_mode_blk));
    } else {
        let end_c = fe.emit_reusable_coefs(
            off_mode_blk,
            state,
            (&sp.mode_dep_coefs, all_coefs, true),
            sctx,
        )?;
        if sp.mode_dep_sentinels.is_empty() {
            fe.em.c.block_mut(end_c).term = Term::Br(br(after_mode_blk));
        } else {
            let quiet_store_blk = fe.em.c.add_block();
            fe.emit_quiet_path(
                (end_c, quiet_store_blk, after_mode_blk),
                &sp.mode_dep_sentinels,
            )?;
        }
    }
    Ok(after_mode_blk)
}

// TRLC-LINKS: REQ-TC-958, REQ-TC-959, REQ-TC-980, REQ-TC-981, REQ-TC-982
/// Sliced table refill (`SIR_CLOCK_SLICE=1`): exits on a straight-line check on quiet
/// no-event fires, updates 2-state switch groups via table sentinels (zero hot-block cost),
/// updates the segment budget incrementally via per-instance epoch and horizons, guards
/// Rule-1 words and sentinels by static `event_mask` bitmasks, and splits mode work into
/// active vs off-sentinel bypass paths. Ends in `Term::Ret(None)`.
pub(super) fn fill_sliced<F: FnMut(&mut Function, Value) -> R<()>>(
    (c, start_blk): (&mut Function, Block),
    (cx, k, tables): (&Cx, Kernel, &[TableWord]),
    (sctx, define_outside): (&mut SliceFillCtx<'_>, F),
) -> R<()> {
    let shadow_map = shadow_map_of(cx.plan);
    let all_coefs: Vec<CoefEntry<'_>> = cx.plan.coefs().collect();
    let sp = SlicedFillPlan::build(cx, tables, &all_coefs, &shadow_map, sctx.slice_plan)?;
    let empty_prev = BTreeMap::new();
    let empty_stored = BTreeMap::new();
    let empty_promoted = BTreeMap::new();
    let empty_lazy = BTreeSet::new();
    let mut state = FillState::default();
    let mut fe = FillEmit {
        em: DagEmitter {
            c,
            cx,
            dag: &cx.plan.dag,
            shadow_map: &shadow_map,
            saved_prev: &empty_prev,
            stored_word: &empty_stored,
            post_vals: sctx.post_vals,
            promoted_emit: &empty_promoted,
            lazy_counters: &empty_lazy,
            lazy_vals: None,
            define_outside,
        },
        k,
    };
    let mut cur_blk = start_blk;
    let budget_step = match &sp.budget_plan {
        Some(bp) => {
            let step = resolve_step((fe.em.c, cur_blk), (cx, k), sctx.step_val)?;
            Some(emit_budget_step(&mut fe, cur_blk, bp, step)?)
        }
        None => None,
    };
    let any_mode = if sp.has_mode_work() {
        let mode_words = sctx
            .slice_plan
            .mode_off
            .as_ref()
            .unwrap()
            .mode_words
            .clone();
        Some(
            find_reused_any_mode(sctx.recorded_ors, &mode_words)
                .unwrap_or_else(|| fe.emit_any_mode_raw(cur_blk, &mut state, &mode_words)),
        )
    } else {
        None
    };
    if !sp.switch_groups.is_empty() {
        let (any_sw_diff, sw_diffs) = fe.emit_switch_check(cur_blk, &sp.switch_groups)?;
        cur_blk =
            fe.emit_switch_groups(cur_blk, &sp.switch_groups, Some((any_sw_diff, &sw_diffs)))?;
    }
    if sp.can_quiet_exit() {
        let Some(work_blk) = emit_quiet_fast_exit(
            &mut fe,
            cur_blk,
            &sp,
            (budget_step.as_ref(), any_mode.as_ref(), sctx.event_mask),
        )?
        else {
            return Ok(());
        };
        cur_blk = work_blk;
    }
    if let (Some(ref bp), Some(ref bs)) = (&sp.budget_plan, &budget_step) {
        cur_blk = emit_incremental_budget(&mut fe, cur_blk, &state, bp, (sctx.event_mask, bs))?;
    }
    cur_blk = fe.emit_rule1_groups(
        cur_blk,
        &state,
        (&sp.r1.guarded, &all_coefs, sctx.event_mask),
    )?;
    for (w, targets) in &sp.r1.rem_words {
        fe.emit_one_word(cur_blk, &mut state, (*w, targets))?;
    }
    cur_blk =
        fe.emit_reusable_coefs(cur_blk, &state, (&sp.uncond_coefs, &all_coefs, false), sctx)?;
    if let Some(ref am) = any_mode {
        cur_blk = emit_mode_work(
            &mut fe,
            cur_blk,
            &state,
            (&sp, &all_coefs, &shadow_map, am),
            sctx,
        )?;
    }
    if sp.other_sentinels.is_empty() {
        fe.em.c.block_mut(cur_blk).term = Term::Ret(None);
        return Ok(());
    }
    fe.emit_sentinel_groups(cur_blk, &mut state, &sp.other_sentinels)
}
