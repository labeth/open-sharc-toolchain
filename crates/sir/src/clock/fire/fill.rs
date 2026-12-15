// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Demand-driven, store-as-you-go table refill with sentinel-guarded flip-test bypass
//! (docs/design/clocking.md section 4.21, REQ-TC-954).

use super::super::bind::{Cx, Kernel, TableWord, R};
use super::super::expr::{Dag, Id, Key};
use super::super::table;
use super::super::Ref;
use super::emit::{DagEmitter, EmitCache};
use super::short::unwrap_or_root;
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
struct FillState {
    cache: EmitCache,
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
fn always_src(coef: &table::Coef) -> Option<table::Src> {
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
struct FillEmit<'a, F> {
    em: DagEmitter<'a, F>,
    k: Kernel,
}

impl<F: FnMut(&mut Function, Value) -> R<()>> FillEmit<'_, F> {
    // TRLC-LINKS: REQ-TC-954
    /// Stores `v` into every kernel table slot in `targets` inside block `b`.
    fn store_targets(&mut self, b: Block, v: Value, targets: &[(u32, bool)]) -> R<()> {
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
