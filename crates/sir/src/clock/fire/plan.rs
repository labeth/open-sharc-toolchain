// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Guard condition normalization, select specialization, component group partitioning,
//! topological staging, and downstream guarded-select promotion (docs/design/clocking.md
//! section 4.21, REQ-TC-952).

use super::super::expr::{Dag, Id, Key, Node};
use super::walk_until;
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Memoization table for [`specialize_dag`].
pub(super) type SpecMemo = BTreeMap<(Id, Option<GuardKey>), Id>;

/// Unconditional instance word update `(key, rhs)` in `exact_whole_fast`.
pub(super) type WordUpdate = (Key, Id);

/// Specialized stream output store `(store_inst, addr, val)` in `exact_whole_fast`.
pub(super) type OutStore = (Inst, Id, Id);

/// Raw guarded word groups keyed by normalized [`GuardKey`].
type RawGroups = BTreeMap<GuardKey, Vec<GroupWord>>;

/// Maps from group word `orig` to stage and from guard key to `(stage, group)`.
type GroupGuardIndex<'a> = (
    &'a BTreeMap<Id, usize>,
    &'a BTreeMap<GuardKey, (usize, usize)>,
);

/// Canonical guard key: an integer or boolean DAG node tested for non-zero or zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum GuardKey {
    Nz(Id),
    Zero(Id),
}

impl GuardKey {
    // TRLC-LINKS: REQ-TC-952
    /// The logical negation of this guard key.
    pub(super) fn neg(self) -> Self {
        match self {
            GuardKey::Nz(id) => GuardKey::Zero(id),
            GuardKey::Zero(id) => GuardKey::Nz(id),
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// The underlying DAG node tested by this guard key.
    pub(super) fn node(self) -> Id {
        match self {
            GuardKey::Nz(id) | GuardKey::Zero(id) => id,
        }
    }
}

/// One held word belonging to a guarded component group.
pub(super) struct GroupWord {
    pub(super) key: Key,
    /// The original `Select` node (`next[key]`) after specialization.
    pub(super) orig: Id,
    /// The expression to evaluate and store when the group's guard holds.
    pub(super) val: Id,
}

/// A set of held words sharing a guard condition.
pub(super) struct GuardGroup {
    pub(super) guard: GuardKey,
    pub(super) words: Vec<GroupWord>,
}

/// An unstored `Select` matching guarded group `(stage, group)` whose heavy active arm is
/// hoisted into that group's body block and saved to a private 1-word stack slot.
pub(super) struct PromotedSelect {
    pub(super) sel: Id,
    pub(super) stage: usize,
    pub(super) group: usize,
    pub(super) active: Id,
    pub(super) inactive: Id,
    pub(super) ty: Type,
}

/// Runtime emission info for a promoted guarded select once its defining stage has run.
pub(super) struct PromotedEmit {
    pub(super) slot: Value,
    pub(super) guard_val: Value,
    pub(super) guard_key: GuardKey,
    pub(super) guard_ty: Type,
    pub(super) inactive: Id,
    pub(super) ty: Type,
}

// TRLC-LINKS: REQ-TC-952
/// Peels `Xor(x, 1)` on an `i1` node `c`, inverting `pol`.
fn peel_i1_xor_one(dag: &Dag, c: Id, pol: bool) -> Option<(Id, bool)> {
    if dag.ty(c) != Type::I1 {
        return None;
    }
    let [a, b] = dag.args_of(c, Opcode::Xor)? else {
        return None;
    };
    if dag.const_of(*a) == Some(1) {
        return Some((*b, !pol));
    }
    (dag.const_of(*b) == Some(1)).then_some((*a, !pol))
}

// TRLC-LINKS: REQ-TC-952
/// Returns the non-zero operand if one of `(a, b)` is integer constant 0.
fn other_of_zero(dag: &Dag, a: Id, b: Id) -> Option<Id> {
    if dag.const_of(a) == Some(0) {
        return Some(b);
    }
    (dag.const_of(b) == Some(0)).then_some(a)
}

// TRLC-LINKS: REQ-TC-952
/// Peels `Cmp(Ne/Eq, x, 0)` on an integer or boolean operand, adjusting polarity `pol`.
fn peel_cmp_zero(dag: &Dag, c: Id, pol: bool) -> Option<(Id, bool)> {
    let (i, args) = dag
        .as_op(c)
        .filter(|(i, a)| i.op == Opcode::Cmp && a.len() == 2)?;
    let other = other_of_zero(dag, args[0], args[1])?;
    if !matches!(dag.ty(other), Type::I32 | Type::U32 | Type::I1) {
        return None;
    }
    match i.imm {
        Imm::Cond(Cond::Ne) => Some((other, pol)),
        Imm::Cond(Cond::Eq) => Some((other, !pol)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-952
/// Performs one normalization step on condition `(c, pol)`.
fn peel_cond_step(dag: &Dag, c: Id, pol: bool) -> Option<(Id, bool)> {
    // Of a truth value: `not` of an integer turns every bit, and is 0 only for -1.
    if let Some([b]) = dag
        .args_of(c, Opcode::Not)
        .filter(|_| dag.ty(c) == Type::I1)
    {
        return Some((*b, !pol));
    }
    if let Some(next) = peel_i1_xor_one(dag, c, pol) {
        return Some(next);
    }
    if let Some([b]) = dag.args_of(c, Opcode::Conv) {
        if dag.ty(*b) == Type::I1 {
            return Some((*b, pol));
        }
    }
    peel_cmp_zero(dag, c, pol)
}

// TRLC-LINKS: REQ-TC-952
/// Normalizes condition node `c` with polarity `pol` to a canonical [`GuardKey`].
pub(super) fn norm_cond(dag: &Dag, mut c: Id, mut pol: bool) -> GuardKey {
    while let Some((nc, np)) = peel_cond_step(dag, c, pol) {
        c = nc;
        pol = np;
    }
    if pol {
        GuardKey::Nz(c)
    } else {
        GuardKey::Zero(c)
    }
}

// TRLC-LINKS: REQ-TC-952
/// Specializes a `Select(c, t, e)` node under assumption `assume`.
fn specialize_select(
    (dag, memo): (&mut Dag, &mut SpecMemo),
    (id, i, args): (Id, &Inst, [Id; 3]),
    assume: Option<GuardKey>,
) -> Id {
    let [c, t, e] = args;
    let c2 = specialize_dag((dag, memo), c, assume);
    let kt = norm_cond(dag, c2, true);
    if assume == Some(kt) {
        return specialize_dag((dag, memo), t, assume);
    }
    if assume == Some(kt.neg()) {
        return specialize_dag((dag, memo), e, assume);
    }
    let (t2, e2) = match assume {
        None => {
            let t0 = specialize_dag((dag, memo), t, None);
            let e0 = specialize_dag((dag, memo), e, None);
            (
                specialize_dag((dag, memo), t0, Some(kt)),
                specialize_dag((dag, memo), e0, Some(kt.neg())),
            )
        }
        Some(_) => (
            specialize_dag((dag, memo), t, assume),
            specialize_dag((dag, memo), e, assume),
        ),
    };
    if t2 == e2 {
        t2
    } else if (c2, t2, e2) == (c, t, e) {
        id
    } else {
        dag.op(i, vec![c2, t2, e2])
    }
}

// TRLC-LINKS: REQ-TC-952
/// Specializes a `Node::Op` node under assumption `assume`.
fn specialize_op(
    (dag, memo): (&mut Dag, &mut SpecMemo),
    (id, i, args): (Id, &Inst, Vec<Id>),
    assume: Option<GuardKey>,
) -> Id {
    if i.op == Opcode::Select && args.len() == 3 {
        return specialize_select((dag, memo), (id, i, [args[0], args[1], args[2]]), assume);
    }
    let new_args: Vec<Id> = args
        .iter()
        .map(|a| specialize_dag((dag, memo), *a, assume))
        .collect();
    if new_args == args {
        id
    } else {
        dag.op(i, new_args)
    }
}

// TRLC-LINKS: REQ-TC-952
/// Specializes nested selects in `dag` under enclosing select conditions so expressions
/// guarded by the same condition collapse to identical hash-consed node ids.
pub(super) fn specialize_dag(
    (dag, memo): (&mut Dag, &mut SpecMemo),
    id: Id,
    assume: Option<GuardKey>,
) -> Id {
    if let Some(&r) = memo.get(&(id, assume)) {
        return r;
    }
    let res = match dag.node(id).clone() {
        Node::Op(i, args) => specialize_op((dag, memo), (id, &i, args), assume),
        _ => id,
    };
    memo.insert((id, assume), res);
    res
}

// TRLC-LINKS: REQ-TC-952
/// Returns the two operand ids of `cur` if `cur` is a splittable `Mul` or `And` guard node.
fn factor_pair(dag: &Dag, cur: Id) -> Option<(Id, Id)> {
    let (i, args) = dag.as_op(cur).filter(|(_, a)| a.len() == 2)?;
    let int_split =
        matches!(dag.ty(cur), Type::I32 | Type::U32) && matches!(i.op, Opcode::Mul | Opcode::And);
    let bool_split = dag.ty(cur) == Type::I1 && i.op == Opcode::And;
    (int_split || bool_split).then_some((args[0], args[1]))
}

// TRLC-LINKS: REQ-TC-952
/// Expands `cur` into sub-factors if it is a bool `Conv` or splittable `Mul`/`And`.
fn expand_factor(dag: &Dag, cur: Id) -> Option<Vec<Id>> {
    if let Some([b]) = dag
        .args_of(cur, Opcode::Conv)
        .filter(|a| dag.ty(a[0]) == Type::I1)
    {
        return Some(vec![*b]);
    }
    factor_pair(dag, cur).map(|(a, b)| vec![a, b])
}

// TRLC-LINKS: REQ-TC-952
/// Pushes sub-factors of `cur` onto `work` or records `cur` as an atomic factor in `out`.
fn step_guard_factor(dag: &Dag, cur: Id, (work, out): (&mut Vec<Id>, &mut Vec<Id>)) {
    match expand_factor(dag, cur) {
        Some(kids) => work.extend(kids),
        None => out.push(cur),
    }
}

// TRLC-LINKS: REQ-TC-952
/// Multiplicative and conjunctive factors of integer or boolean node `n` in `dag`
/// (exact: any factor being zero guarantees `n` is zero).
fn guard_factors(dag: &Dag, n: Id) -> Vec<Id> {
    let mut out = Vec::new();
    let mut work = vec![n];
    let mut seen = BTreeSet::new();
    while let Some(cur) = work.pop() {
        if seen.insert(cur) {
            step_guard_factor(dag, cur, (&mut work, &mut out));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-952
/// Whether a guarded group's body contains enough work (multiple words, a heavy op, or at
/// least three pure ops) to justify a branch over branch-free selects.
fn group_worth_branch(dag: &Dag, words: &[GroupWord]) -> bool {
    if words.len() >= 2 {
        return true;
    }
    let roots: Vec<Id> = words.iter().map(|w| w.val).collect();
    let cone = dag.cone(&roots);
    let is_heavy = |&n: &Id| {
        dag.as_op(n).is_some_and(|(i, _)| {
            matches!(
                i.op,
                Opcode::Div | Opcode::Rem | Opcode::Call | Opcode::Select
            )
        })
    };
    if cone.iter().any(is_heavy) {
        return true;
    }
    cone.iter()
        .filter(|&&n| dag.as_op(n).is_some_and(|(i, _)| i.op != Opcode::Const))
        .count()
        >= 3
}

// TRLC-LINKS: REQ-TC-952
/// Classifies a single `next` entry `(k, orig)` as guarded `(GuardKey, val)` or unconditional.
fn match_held_word(dag: &Dag, k: &Key, orig: Id) -> Option<(GuardKey, Id)> {
    let [c, t, e] = dag.args_of(orig, Opcode::Select)? else {
        return None;
    };
    if matches!(dag.node(*e), Node::Prev(p) if p == k) {
        return Some((norm_cond(dag, *c, true), *t));
    }
    matches!(dag.node(*t), Node::Prev(p) if p == k).then(|| (norm_cond(dag, *c, false), *e))
}

// TRLC-LINKS: REQ-TC-952
/// Extracts raw guarded word groups and unconditional words from `next`.
fn extract_raw_groups(dag: &Dag, next: &BTreeMap<Key, Id>) -> (RawGroups, Vec<WordUpdate>) {
    let mut raw: BTreeMap<GuardKey, Vec<GroupWord>> = BTreeMap::new();
    let mut uncond: Vec<(Key, Id)> = Vec::new();
    let live = next
        .iter()
        .filter(|(k, &orig)| !matches!(dag.node(orig), Node::Prev(p) if p == *k));
    for (k, &orig) in live {
        match match_held_word(dag, k, orig) {
            Some((g, val)) => raw.entry(g).or_default().push(GroupWord {
                key: k.clone(),
                orig,
                val,
            }),
            None => uncond.push((k.clone(), orig)),
        }
    }
    (raw, uncond)
}

// TRLC-LINKS: REQ-TC-952
/// Absorbs one `GuardKey::Nz` group into its largest existing factor group if any.
fn absorb_one_group(
    (dag, memo): (&mut Dag, &mut SpecMemo),
    raw: &mut BTreeMap<GuardKey, Vec<GroupWord>>,
    gk: GuardKey,
) {
    let GuardKey::Nz(g) = gk else { return };
    let parent = guard_factors(dag, g)
        .into_iter()
        .filter(|f| *f != g)
        .map(GuardKey::Nz)
        .filter(|pk| raw.contains_key(pk))
        .max_by_key(|pk| raw[pk].len());
    let Some(pk) = parent else { return };
    let Some(moved) = raw.remove(&gk) else { return };
    let specialized: Vec<GroupWord> = moved
        .into_iter()
        .map(|w| GroupWord {
            key: w.key,
            orig: w.orig,
            val: specialize_dag((dag, memo), w.orig, Some(pk)),
        })
        .collect();
    raw.get_mut(&pk).unwrap().extend(specialized);
}

// TRLC-LINKS: REQ-TC-952
/// Absorbs `Mul`/`And`-guarded groups into an existing factor's group, specializing each
/// absorbed word's `orig` select under the enclosing parent guard.
fn absorb_factor_groups(
    (dag, memo): (&mut Dag, &mut SpecMemo),
    raw: &mut BTreeMap<GuardKey, Vec<GroupWord>>,
) {
    let keys: Vec<GuardKey> = raw.keys().copied().collect();
    for gk in keys {
        absorb_one_group((dag, memo), raw, gk);
    }
}

// TRLC-LINKS: REQ-TC-952
/// Computes direct RAW dependencies among guarded groups `groups` via their `orig` nodes.
fn group_deps(dag: &Dag, groups: &[GuardGroup]) -> Vec<BTreeSet<usize>> {
    let mut orig_group: BTreeMap<Id, usize> = BTreeMap::new();
    for (gi, g) in groups.iter().enumerate() {
        g.words.iter().for_each(|w| {
            orig_group.entry(w.orig).or_insert(gi);
        });
    }
    let stop: BTreeSet<Id> = orig_group.keys().copied().collect();
    let mut deps: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); groups.len()];
    for (gi, g) in groups.iter().enumerate() {
        let mut roots = vec![g.guard.node()];
        roots.extend(g.words.iter().map(|w| w.val));
        walk_until((dag, &stop), &roots, |id| {
            if let Some(&gj) = orig_group.get(&id).filter(|&&gj| gj != gi) {
                deps[gi].insert(gj);
            }
        });
    }
    deps
}

// TRLC-LINKS: REQ-TC-952
/// Performs one topological stage-assignment step; returns whether any group was assigned.
fn assign_stages_step(deps: &[BTreeSet<usize>], stage: &mut [Option<usize>]) -> bool {
    let mut changed = false;
    for (i, dset) in deps.iter().enumerate() {
        if stage[i].is_some() || !dset.iter().all(|d| stage[*d].is_some()) {
            continue;
        }
        let s = dset
            .iter()
            .filter_map(|d| stage[*d])
            .max()
            .map_or(0, |m| m + 1);
        stage[i] = Some(s);
        changed = true;
    }
    changed
}

// TRLC-LINKS: REQ-TC-952
/// Assigns acyclic topological stage indices to `deps`; cyclic nodes stay `None`.
fn assign_stages(deps: &[BTreeSet<usize>]) -> Vec<Option<usize>> {
    let mut stage: Vec<Option<usize>> = vec![None; deps.len()];
    while assign_stages_step(deps, &mut stage) {}
    stage
}

// TRLC-LINKS: REQ-TC-952
/// Packs fully staged groups into stage buckets.
fn pack_staged_groups(groups: Vec<GuardGroup>, stage: Vec<Option<usize>>) -> Vec<Vec<GuardGroup>> {
    let max_s = stage.iter().flatten().copied().max().map_or(0, |m| m + 1);
    let mut out: Vec<Vec<GuardGroup>> = (0..max_s).map(|_| Vec::new()).collect();
    for (g, s) in groups.into_iter().zip(stage) {
        out[s.unwrap()].push(g);
    }
    out
}

// TRLC-LINKS: REQ-TC-952
/// Demotes cyclic (`None`) groups back to `uncond`, returning the acyclic subset.
fn demote_cyclic_groups(
    groups: Vec<GuardGroup>,
    stage: Vec<Option<usize>>,
    uncond: &mut Vec<(Key, Id)>,
) -> Vec<GuardGroup> {
    let mut kept = Vec::new();
    for (g, s) in groups.into_iter().zip(stage) {
        match s {
            Some(_) => kept.push(g),
            None => uncond.extend(g.words.into_iter().map(|w| (w.key, w.orig))),
        }
    }
    kept
}

// TRLC-LINKS: REQ-TC-952
/// Assigns guarded groups into acyclic topological stages; any group in a dependency cycle
/// is demoted back to `uncond`.
fn stage_groups(
    dag: &Dag,
    groups: &mut Vec<GuardGroup>,
    uncond: &mut Vec<(Key, Id)>,
) -> Vec<Vec<GuardGroup>> {
    loop {
        let deps = group_deps(dag, groups);
        let stage = assign_stages(&deps);
        let taken = std::mem::take(groups);
        if stage.iter().all(Option::is_some) {
            return pack_staged_groups(taken, stage);
        }
        *groups = demote_cyclic_groups(taken, stage, uncond);
    }
}

// TRLC-LINKS: REQ-TC-952
/// Keeps groups worth branching on and returns smaller groups' words to `uncond`.
fn filter_branch_groups(
    dag: &Dag,
    raw: BTreeMap<GuardKey, Vec<GroupWord>>,
    uncond: &mut Vec<(Key, Id)>,
) -> Vec<GuardGroup> {
    let (kept, dropped): (Vec<_>, Vec<_>) = raw
        .into_iter()
        .partition(|(_, words)| group_worth_branch(dag, words));
    uncond.extend(
        dropped
            .into_iter()
            .flat_map(|(_, words)| words.into_iter().map(|w| (w.key, w.orig))),
    );
    kept.into_iter()
        .map(|(guard, words)| GuardGroup { guard, words })
        .collect()
}

// TRLC-LINKS: REQ-TC-952
/// Partitions `next` into topologically staged guarded component groups and unconditional
/// words, absorbing product-guarded words into their factor's group and specializing each
/// absorbed word's expression under the enclosing guard.
pub(super) fn partition_groups(
    (dag, memo): (&mut Dag, &mut SpecMemo),
    next: &BTreeMap<Key, Id>,
) -> (Vec<Vec<GuardGroup>>, Vec<(Key, Id)>) {
    let (mut raw, mut uncond) = extract_raw_groups(dag, next);
    absorb_factor_groups((dag, memo), &mut raw);
    let mut groups = filter_branch_groups(dag, raw, &mut uncond);
    let mut stages = stage_groups(dag, &mut groups, &mut uncond);
    stages.retain(|s| !s.is_empty());
    (stages, uncond)
}

/// Candidate downstream unstored `Select` eligible for promotion into a guarded group.
struct SelectCand {
    stage: usize,
    sel: Id,
    group: usize,
    active: Id,
    inactive: Id,
}

// TRLC-LINKS: REQ-TC-952
/// Builds cumulative DAG reachability sets `reach_upto[s]` over stages `0..=s`.
fn build_reach_upto(
    dag: &Dag,
    stages: &[Vec<GuardGroup>],
    stop_orig: &BTreeSet<Id>,
) -> Vec<BTreeSet<Id>> {
    let mut reach_upto: Vec<BTreeSet<Id>> = vec![BTreeSet::new(); stages.len()];
    for (s, sg) in stages.iter().enumerate() {
        if s > 0 {
            reach_upto[s] = reach_upto[s - 1].clone();
        }
        let roots: Vec<Id> = sg
            .iter()
            .flat_map(|g| std::iter::once(g.guard.node()).chain(g.words.iter().map(|w| w.val)))
            .collect();
        walk_until((dag, stop_orig), &roots, |id| {
            reach_upto[s].insert(id);
        });
    }
    reach_upto
}

// TRLC-LINKS: REQ-TC-952
/// Checks whether DAG node `id` is an unstored 1-word `Select` matching a guarded group
/// with a cheap pure inactive arm (`Node::Prev` or constant).
fn match_select_cand(
    dag: &Dag,
    id: Id,
    (orig_stage, guard_to_group): GroupGuardIndex<'_>,
) -> Option<SelectCand> {
    let scalar = matches!(dag.ty(id), Type::F32 | Type::I32 | Type::U32 | Type::I1);
    if orig_stage.contains_key(&id) || !scalar {
        return None;
    }
    let [c, t, e] = dag.args_of(id, Opcode::Select)? else {
        return None;
    };
    let (stage, group, active, inactive) =
        if let Some(&(gs, gi)) = guard_to_group.get(&norm_cond(dag, *c, true)) {
            (gs, gi, *t, *e)
        } else if let Some(&(gs, gi)) = guard_to_group.get(&norm_cond(dag, *c, false)) {
            (gs, gi, *e, *t)
        } else {
            return None;
        };
    let cheap = dag.const_of(inactive).is_some() || matches!(dag.node(inactive), Node::Prev(_));
    cheap.then_some(SelectCand {
        stage,
        sel: id,
        group,
        active,
        inactive,
    })
}

// TRLC-LINKS: REQ-TC-952
/// Inspects specialized active arm `active_spec` for acyclicity and work threshold; returns
/// its reached cone if promotion is legal and worthwhile.
fn inspect_active_cone(
    dag: &Dag,
    (active_spec, sel, gs): (Id, Id, usize),
    (orig_stage, stop_orig): (&BTreeMap<Id, usize>, &BTreeSet<Id>),
) -> Option<Vec<Id>> {
    let mut cyclic = false;
    let mut heavy = false;
    let mut ops = 0usize;
    let mut cone = Vec::new();
    walk_until((dag, stop_orig), &[active_spec], |id| {
        cone.push(id);
        if orig_stage.get(&id).is_some_and(|&s| s >= gs) || id == sel {
            cyclic = true;
        }
        if let Some((i, _)) = dag.as_op(id).filter(|_| !stop_orig.contains(&id)) {
            heavy |= matches!(i.op, Opcode::Div | Opcode::Rem | Opcode::Call);
            ops += usize::from(i.op != Opcode::Const);
        }
    });
    (!cyclic && (heavy || ops >= 4)).then_some(cone)
}

// TRLC-LINKS: REQ-TC-952
/// Collects all post-stage roots used when scanning for promotable guarded `Select` nodes.
fn post_stage_roots(
    stages: &[Vec<GuardGroup>],
    uncond: &[(Key, Id)],
    outs: &[(Inst, Id, Id)],
) -> Vec<Id> {
    let mut roots: Vec<Id> = stages
        .iter()
        .skip(1)
        .flatten()
        .flat_map(|g| std::iter::once(g.guard.node()).chain(g.words.iter().map(|w| w.val)))
        .collect();
    roots.extend(uncond.iter().map(|(_, n)| *n));
    roots.extend(outs.iter().flat_map(|(_, a, v)| [*a, *v]));
    roots
}

// TRLC-LINKS: REQ-TC-952
/// Builds `(orig_stage, guard_to_group)` maps over all staged groups.
fn index_group_guards(
    stages: &[Vec<GuardGroup>],
) -> (BTreeMap<Id, usize>, BTreeMap<GuardKey, (usize, usize)>) {
    let mut orig_stage = BTreeMap::new();
    let mut guard_to_group = BTreeMap::new();
    let flat = stages
        .iter()
        .enumerate()
        .flat_map(|(s, sg)| sg.iter().enumerate().map(move |(gi, g)| (s, gi, g)));
    for (s, gi, g) in flat {
        guard_to_group.insert(g.guard, (s, gi));
        g.words.iter().for_each(|w| {
            orig_stage.entry(w.orig).or_insert(s);
        });
    }
    (orig_stage, guard_to_group)
}

/// Stage lookup tables passed into [`try_promote_cand`].
type PromoteCtx<'a> = (
    &'a [Vec<GuardGroup>],
    &'a BTreeMap<Id, usize>,
    &'a BTreeSet<Id>,
);

/// Mutable promotion outputs updated by [`try_promote_cand`].
type PromoteOut<'a> = (
    SelectCand,
    &'a mut [BTreeSet<Id>],
    &'a mut BTreeMap<Id, PromotedSelect>,
);

// TRLC-LINKS: REQ-TC-952
/// Attempts to promote one candidate select `cand` into its owning group, updating
/// `reach_upto` and `promoted` on success.
fn try_promote_cand(
    (dag, memo): (&mut Dag, &mut SpecMemo),
    (stages, orig_stage, stop_orig): PromoteCtx<'_>,
    (cand, reach_upto, promoted): PromoteOut<'_>,
) {
    if reach_upto[cand.stage].contains(&cand.sel) || promoted.contains_key(&cand.sel) {
        return;
    }
    let guard = stages[cand.stage][cand.group].guard;
    let active_spec = specialize_dag((dag, memo), cand.active, Some(guard));
    let Some(cone) = inspect_active_cone(
        dag,
        (active_spec, cand.sel, cand.stage),
        (orig_stage, stop_orig),
    ) else {
        return;
    };
    let ty = dag.ty(cand.sel);
    promoted.insert(
        cand.sel,
        PromotedSelect {
            sel: cand.sel,
            stage: cand.stage,
            group: cand.group,
            active: active_spec,
            inactive: cand.inactive,
            ty,
        },
    );
    reach_upto[cand.stage..]
        .iter_mut()
        .for_each(|r| r.extend(cone.iter().copied()));
}

// TRLC-LINKS: REQ-TC-952
/// Finds unstored `Select(c, active, inactive)` expressions used strictly after Stage `gs`
/// whose condition matches an existing group `(gs, gi)`, with non-trivial acyclic `active`
/// and cheap pure `inactive` (`Node::Prev` or constant), so `active` executes only inside
/// `(gs, gi)`'s body block rather than unconditionally downstream.
pub(super) fn promote_guarded_selects(
    (dag, memo): (&mut Dag, &mut SpecMemo),
    stages: &[Vec<GuardGroup>],
    (uncond, outs): (&[WordUpdate], &[OutStore]),
) -> BTreeMap<Id, PromotedSelect> {
    if stages.is_empty() {
        return BTreeMap::new();
    }
    let (orig_stage, guard_to_group) = index_group_guards(stages);
    let stop_orig: BTreeSet<Id> = orig_stage.keys().copied().collect();
    let mut reach_upto = build_reach_upto(dag, stages, &stop_orig);
    let post_roots = post_stage_roots(stages, uncond, outs);
    let mut cands = Vec::new();
    walk_until((dag, &stop_orig), &post_roots, |id| {
        if let Some(c) = match_select_cand(dag, id, (&orig_stage, &guard_to_group)) {
            cands.push(c);
        }
    });
    cands.sort_by_key(|c| (c.stage, c.sel));
    let mut promoted = BTreeMap::new();
    for cand in cands {
        try_promote_cand(
            (dag, memo),
            (stages, &orig_stage, &stop_orig),
            (cand, &mut reach_upto, &mut promoted),
        );
    }
    promoted
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-952
    /// `not` of a truth value turns the condition; `not` of an integer turns its bits, and says
    /// nothing about whether the integer is 0.
    #[test]
    fn only_a_truth_value_is_negated() {
        for (ty, stays) in [(Type::I1, false), (Type::I32, true)] {
            let mut dag = Dag::default();
            let x = dag.word(0, ty);
            let not = dag.plain((Opcode::Not, ty), Imm::None, vec![x]);
            let zero = dag.konst(ty, 0);
            let is_set = dag.plain(
                (Opcode::Cmp, Type::I1),
                Imm::Cond(Cond::Ne),
                vec![not, zero],
            );
            let want = if stays {
                GuardKey::Nz(not)
            } else {
                GuardKey::Zero(x)
            };
            assert!(norm_cond(&dag, is_set, true) == want, "{ty:?}");
        }
    }
}
