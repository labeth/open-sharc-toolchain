// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Release-stage WAR scheduling, lazy `Prev` save selection, and intra-stage / intra-group
//! WAR/RAW SCC item ordering (docs/design/clocking.md section 4.21, REQ-TC-952).

use super::super::expr::{Dag, Id, Key, Node};
use super::graph::scc_topo_order;
use super::plan::{GroupWord, GuardGroup, OutStore, PromotedSelect, WordUpdate};
use super::{is_computed_op, walk_until, walk_until_fn};
use crate::ir::Inst;
use std::collections::{BTreeMap, BTreeSet};

/// Schedule and lazy/pre-save plan for `exact_whole_fast`.
pub(super) struct UncondPlan {
    pub(super) by_stage: Vec<Vec<(Key, Id)>>,
    pub(super) stage_pre_saved: Vec<BTreeSet<Key>>,
    pub(super) uncond_lazy_saved: BTreeSet<Key>,
    pub(super) kept_guards: BTreeSet<Id>,
}

/// Shared lookup tables for `collect_prev_reads` and intra-stage ordering.
pub(super) struct GroupIndex<'a> {
    pub(super) promoted: &'a BTreeMap<Id, PromotedSelect>,
    pub(super) group_word_stage: &'a BTreeMap<Key, (usize, usize)>,
}

impl GroupIndex<'_> {
    // TRLC-LINKS: REQ-TC-952
    /// Returns the `Prev` key read at node `id` (directly or through a promoted select's
    /// inactive arm when that word is not exclusively owned by the promoted select's group).
    pub(super) fn prev_read_at<'a>(&'a self, dag: &'a Dag, id: Id) -> Option<&'a Key> {
        if let Node::Prev(k) = dag.node(id) {
            return Some(k);
        }
        let p = self.promoted.get(&id)?;
        let Node::Prev(k) = dag.node(p.inactive) else {
            return None;
        };
        (self.group_word_stage.get(k) != Some(&(p.stage, p.group))).then_some(k)
    }

    // TRLC-LINKS: REQ-TC-952
    /// Walks `roots` stopping at `stop` and invokes `on_prev` for every `Prev` read at runtime.
    pub(super) fn collect_prev_reads(
        &self,
        (dag, stop): (&Dag, &BTreeSet<Id>),
        roots: &[Id],
        mut on_prev: impl FnMut(&Key),
    ) {
        walk_until((dag, stop), roots, |id| {
            if let Some(k) = self.prev_read_at(dag, id) {
                on_prev(k);
            }
        });
    }
}

/// State for release-stage WAR scheduling across stages and unconditional words.
struct WarSched<'a> {
    dag: &'a Dag,
    stages: &'a [Vec<GuardGroup>],
    promoted: &'a BTreeMap<Id, PromotedSelect>,
    uncond: &'a [(Key, Id)],
    outs: &'a [(Inst, Id, Id)],
    node_stage: BTreeMap<Id, usize>,
    group_word_stage: BTreeMap<Key, (usize, usize)>,
    promoted_by_group: Vec<Vec<Vec<Id>>>,
    stage_guard_ids: Vec<BTreeSet<Id>>,
    stop_base: BTreeSet<Id>,
    key_idx: BTreeMap<Key, usize>,
}

impl<'a> WarSched<'a> {
    // TRLC-LINKS: REQ-TC-952
    /// Builds lookup tables for release-stage WAR scheduling.
    fn new(
        (dag, stages): (&'a Dag, &'a [Vec<GuardGroup>]),
        promoted: &'a BTreeMap<Id, PromotedSelect>,
        (uncond, outs): (&'a [WordUpdate], &'a [OutStore]),
    ) -> Self {
        let mut node_stage: BTreeMap<Id, usize> = BTreeMap::new();
        let mut group_word_stage: BTreeMap<Key, (usize, usize)> = BTreeMap::new();
        let mut promoted_by_group: Vec<Vec<Vec<Id>>> =
            stages.iter().map(|sg| vec![Vec::new(); sg.len()]).collect();
        let mut stage_guard_ids: Vec<BTreeSet<Id>> = vec![BTreeSet::new(); stages.len()];
        let flat = stages
            .iter()
            .enumerate()
            .flat_map(|(s, sg)| sg.iter().enumerate().map(move |(gi, g)| (s, gi, g)));
        for (s, gi, g) in flat {
            if is_computed_op(dag, g.guard.node()) {
                stage_guard_ids[s].insert(g.guard.node());
            }
            g.words.iter().for_each(|w| {
                node_stage.entry(w.orig).or_insert(s);
                group_word_stage.insert(w.key.clone(), (s, gi));
            });
        }
        for p in promoted.values() {
            node_stage.entry(p.sel).or_insert(p.stage);
            promoted_by_group[p.stage][p.group].push(p.active);
        }
        let stop_base: BTreeSet<Id> = node_stage.keys().copied().collect();
        let key_idx: BTreeMap<Key, usize> = uncond
            .iter()
            .enumerate()
            .map(|(i, (k, _))| (k.clone(), i))
            .collect();
        Self {
            dag,
            stages,
            promoted,
            uncond,
            outs,
            node_stage,
            group_word_stage,
            promoted_by_group,
            stage_guard_ids,
            stop_base,
            key_idx,
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// View of group ownership and promoted selects for `collect_prev_reads`.
    fn group_index(&self) -> GroupIndex<'_> {
        GroupIndex {
            promoted: self.promoted,
            group_word_stage: &self.group_word_stage,
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// Pure RAW stage dependency of each unconditional word.
    fn initial_rel(&self) -> Vec<usize> {
        self.uncond
            .iter()
            .map(|(_, n)| {
                let mut r = 0usize;
                walk_until((self.dag, &self.stop_base), &[*n], |id| {
                    if let Some(&s) = self.node_stage.get(&id) {
                        r = r.max(s + 1);
                    }
                });
                r
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-952
    /// Runtime stop set before release stage `s` starts.
    fn stop_before_for(&self, s: usize, rel: &[usize]) -> BTreeSet<Id> {
        let mut stop = self.stop_base.clone();
        self.stage_guard_ids[..s]
            .iter()
            .for_each(|gs| stop.extend(gs.iter().copied()));
        let earlier = self
            .uncond
            .iter()
            .enumerate()
            .filter(|(i, (_, n))| rel[*i] < s && is_computed_op(self.dag, *n))
            .map(|(_, (_, n))| *n);
        stop.extend(earlier);
        stop
    }

    // TRLC-LINKS: REQ-TC-952
    /// Runtime stop set inside Stage `s` group body blocks.
    fn stop_upto_for(&self, s: usize, before: &BTreeSet<Id>, rel: &[usize]) -> BTreeSet<Id> {
        let mut stop = before.clone();
        stop.extend(self.stage_guard_ids[s].iter().copied());
        let upto = self
            .uncond
            .iter()
            .enumerate()
            .filter(|(i, (_, n))| rel[*i] <= s && is_computed_op(self.dag, *n))
            .map(|(_, (_, n))| *n);
        stop.extend(upto);
        stop
    }

    // TRLC-LINKS: REQ-TC-952
    /// Builds `(stop_before, stop_upto)` across all stages for release schedule `rel`.
    fn build_stops(&self, rel: &[usize]) -> (Vec<BTreeSet<Id>>, Vec<BTreeSet<Id>>) {
        let ns = self.stages.len();
        let before: Vec<BTreeSet<Id>> = (0..=ns).map(|s| self.stop_before_for(s, rel)).collect();
        let upto: Vec<BTreeSet<Id>> = (0..ns)
            .map(|s| self.stop_upto_for(s, &before[s], rel))
            .collect();
        (before, upto)
    }

    // TRLC-LINKS: REQ-TC-952
    /// All body and promoted-active root ids of Stage `s`.
    fn stage_body_roots(&self, s: usize) -> Vec<Id> {
        self.stages[s]
            .iter()
            .enumerate()
            .flat_map(|(gi, g)| {
                g.words
                    .iter()
                    .map(|w| w.val)
                    .chain(self.promoted_by_group[s][gi].iter().copied())
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-952
    /// All nodes referenced by Stage `s` guards or bodies under stops `(before, upto)`.
    fn used_in_stage(
        &self,
        s: usize,
        (before, upto): (&BTreeSet<Id>, &BTreeSet<Id>),
    ) -> BTreeSet<Id> {
        let mut used = BTreeSet::new();
        let guard_roots: Vec<Id> = self.stages[s].iter().map(|g| g.guard.node()).collect();
        walk_until((self.dag, before), &guard_roots, |id| {
            used.insert(id);
        });
        let body_roots = self.stage_body_roots(s);
        walk_until((self.dag, upto), &body_roots, |id| {
            used.insert(id);
        });
        used
    }

    // TRLC-LINKS: REQ-TC-952
    /// Whether unconditional word `i` can be delayed to `target` without interfering with
    /// skipped stages or triggering WAR dominoes on earlier unconditional words.
    fn can_delay(
        &self,
        (i, target): (usize, usize),
        (rel, used, stop_before): (&[usize], &[BTreeSet<Id>], &[BTreeSet<Id>]),
    ) -> bool {
        if target > self.stages.len() || rel[i] >= target {
            return false;
        }
        let (ref ki, ni) = self.uncond[i];
        if (rel[i]..target).any(|s| used[s].contains(&ni)) {
            return false;
        }
        let mut blocks = false;
        self.group_index()
            .collect_prev_reads((self.dag, &stop_before[target]), &[ni], |pk| {
                let earlier = pk != ki && self.key_idx.get(pk).is_some_and(|&j| rel[j] < target);
                blocks |= earlier;
            });
        !blocks
    }

    // TRLC-LINKS: REQ-TC-952
    /// Appends `(i, target)` delay requests for any unconditional word `i` with `rel[i] < limit`
    /// whose `Prev` is read by `roots` stopping at `stop`.
    fn push_prev_delays(
        &self,
        (rel, stop): (&[usize], &BTreeSet<Id>),
        (roots, limit, target): (&[Id], usize, usize),
        want: &mut Vec<(usize, usize)>,
    ) {
        self.group_index()
            .collect_prev_reads((self.dag, stop), roots, |pk| {
                if let Some(&i) = self.key_idx.get(pk).filter(|&&i| rel[i] < limit) {
                    want.push((i, target));
                }
            });
    }

    // TRLC-LINKS: REQ-TC-952
    /// Appends `(word_idx, target_stage)` delay requests arising from Stage `0..ns` bodies
    /// and guards.
    fn want_from_stages(
        &self,
        (rel, stop_before, stop_upto): (&[usize], &[BTreeSet<Id>], &[BTreeSet<Id>]),
        want: &mut Vec<(usize, usize)>,
    ) {
        for s in 0..self.stages.len() {
            let body_roots = self.stage_body_roots(s);
            self.push_prev_delays((rel, &stop_upto[s]), (&body_roots, s + 1, s + 1), want);
            if s > 0 {
                let guard_roots: Vec<Id> = self.stages[s].iter().map(|g| g.guard.node()).collect();
                self.push_prev_delays((rel, &stop_before[s]), (&guard_roots, s, s), want);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-952
    /// Appends `(word_idx, target_stage)` delay requests arising from later unconditional
    /// words and stream outputs.
    fn want_from_uncond_and_outs(
        &self,
        (rel, stop_before): (&[usize], &[BTreeSet<Id>]),
        want: &mut Vec<(usize, usize)>,
    ) {
        for (j, (_, nj)) in self.uncond.iter().enumerate() {
            let r = rel[j];
            if r > 0 {
                self.push_prev_delays((rel, &stop_before[r]), (&[*nj], r, r), want);
            }
        }
        let ns = self.stages.len();
        let out_roots: Vec<Id> = self.outs.iter().flat_map(|(_, a, v)| [*a, *v]).collect();
        self.push_prev_delays((rel, &stop_before[ns]), (&out_roots, ns, ns), want);
    }

    // TRLC-LINKS: REQ-TC-952
    /// Runs one fixed-point delay step; returns whether any `rel[i]` increased.
    fn delay_step(&self, rel: &mut [usize]) -> bool {
        let (stop_before, stop_upto) = self.build_stops(rel);
        let used: Vec<BTreeSet<Id>> = (0..self.stages.len())
            .map(|s| self.used_in_stage(s, (&stop_before[s], &stop_upto[s])))
            .collect();
        let mut want = Vec::new();
        self.want_from_stages((rel, &stop_before, &stop_upto), &mut want);
        self.want_from_uncond_and_outs((rel, &stop_before), &mut want);
        let mut changed = false;
        for (i, target) in want {
            if self.can_delay((i, target), (rel, &used, &stop_before)) {
                rel[i] = target;
                changed = true;
            }
        }
        changed
    }

    // TRLC-LINKS: REQ-TC-952
    /// Records `kept_guards`, `stage_pre_saved`, and `uncond_lazy_saved` for release stage `r`.
    fn record_stage_reads(
        &self,
        (r, rel): (usize, &[usize]),
        (stop, guards_before): (&BTreeSet<Id>, &BTreeSet<Id>),
        out: &mut UncondPlan,
    ) {
        let mut roots: Vec<Id> = self
            .uncond
            .iter()
            .enumerate()
            .filter(|(i, _)| rel[*i] == r)
            .map(|(_, (_, n))| *n)
            .collect();
        if r < self.stages.len() {
            roots.extend(self.stages[r].iter().map(|g| g.guard.node()));
        } else {
            roots.extend(self.outs.iter().flat_map(|(_, a, v)| [*a, *v]));
        }
        walk_until((self.dag, stop), &roots, |id| {
            if guards_before.contains(&id) {
                out.kept_guards.insert(id);
            }
        });
        self.group_index()
            .collect_prev_reads((self.dag, stop), &roots, |pk| {
                if let Some(&(ws, _)) = self.group_word_stage.get(pk).filter(|&&(ws, _)| ws < r) {
                    out.stage_pre_saved[ws].insert(pk.clone());
                }
                if self.key_idx.get(pk).is_some_and(|&i| rel[i] < r) {
                    out.uncond_lazy_saved.insert(pk.clone());
                }
            });
    }

    // TRLC-LINKS: REQ-TC-952
    /// Records `kept_guards`, `stage_pre_saved`, and `uncond_lazy_saved` for Stage `s` group
    /// `(s, gi)` body.
    fn record_group_reads(
        &self,
        (s, gi, rel): (usize, usize, &[usize]),
        (stop, guards_before): (&BTreeSet<Id>, &BTreeSet<Id>),
        out: &mut UncondPlan,
    ) {
        let g = &self.stages[s][gi];
        let mut roots: Vec<Id> = g.words.iter().map(|w| w.val).collect();
        roots.extend(self.promoted_by_group[s][gi].iter().copied());
        walk_until((self.dag, stop), &roots, |id| {
            if guards_before.contains(&id) {
                out.kept_guards.insert(id);
            }
        });
        self.group_index()
            .collect_prev_reads((self.dag, stop), &roots, |pk| {
                if let Some(&(ws, _)) = self
                    .group_word_stage
                    .get(pk)
                    .filter(|pair| pair.0 < s || (pair.0 == s && pair.1 != gi))
                {
                    out.stage_pre_saved[ws].insert(pk.clone());
                }
                if self.key_idx.get(pk).is_some_and(|&i| rel[i] <= s) {
                    out.uncond_lazy_saved.insert(pk.clone());
                }
            });
    }

    // TRLC-LINKS: REQ-TC-952
    /// Computes the final [`UncondPlan`] once `rel` has converged.
    fn finalize(&self, rel: Vec<usize>) -> UncondPlan {
        let ns = self.stages.len();
        let (stop_before, stop_upto) = self.build_stops(&rel);
        let mut guards_before: Vec<BTreeSet<Id>> = vec![BTreeSet::new(); ns + 1];
        for s in 1..=ns {
            guards_before[s] = guards_before[s - 1].clone();
            guards_before[s].extend(self.stage_guard_ids[s - 1].iter().copied());
        }
        let mut out = UncondPlan {
            by_stage: (0..=ns).map(|_| Vec::new()).collect(),
            stage_pre_saved: vec![BTreeSet::new(); ns],
            uncond_lazy_saved: BTreeSet::new(),
            kept_guards: BTreeSet::new(),
        };
        for r in 0..=ns {
            self.record_stage_reads((r, &rel), (&stop_before[r], &guards_before[r]), &mut out);
        }
        for s in 0..ns {
            for gi in 0..self.stages[s].len() {
                self.record_group_reads(
                    (s, gi, &rel),
                    (&stop_upto[s], &guards_before[s]),
                    &mut out,
                );
            }
        }
        for ((k, n), r) in self.uncond.iter().cloned().zip(rel) {
            out.by_stage[r].push((k, n));
        }
        out
    }
}

// TRLC-LINKS: REQ-TC-952
/// Computes the release stage `0..=stages.len()` for each unconditional word, per-stage
/// guarded-group `Prev` saves, lazy unconditional `Prev` saves (preventing WAR domino
/// delays of upstream filter states), and which stage guards must remain live across stages.
pub(super) fn schedule_uncond_and_war(
    (dag, stages): (&Dag, &[Vec<GuardGroup>]),
    promoted: &BTreeMap<Id, PromotedSelect>,
    (uncond, outs): (&[WordUpdate], &[OutStore]),
) -> UncondPlan {
    let sched = WarSched::new((dag, stages), promoted, (uncond, outs));
    let mut rel = sched.initial_rel();
    while sched.delay_step(&mut rel) {}
    sched.finalize(rel)
}

/// Stage items to order via [`order_stage_items`].
pub(super) struct StageItems<'a> {
    pub(super) words: &'a [(Key, Id)],
    pub(super) guards: &'a [GuardGroup],
    pub(super) outs: &'a [(Inst, Id, Id)],
    pub(super) stop_before: &'a BTreeSet<Id>,
    pub(super) uncond_lazy_saved: &'a BTreeSet<Key>,
}

// TRLC-LINKS: REQ-TC-952
/// Records `idx` as the first owner of `n` in `node_owner` when `n` is a computed op.
fn record_computed_owner(dag: &Dag, node_owner: &mut BTreeMap<Id, usize>, (n, idx): (Id, usize)) {
    if is_computed_op(dag, n) {
        node_owner.entry(n).or_insert(idx);
    }
}

/// Owner lookup maps and priority vector built by [`stage_item_maps`].
type StageItemMaps = (BTreeMap<Key, usize>, BTreeMap<Id, usize>, Vec<(i64, u8)>);

// TRLC-LINKS: REQ-TC-952
/// Builds `(key_owner, node_owner, priority)` tables for stage items `words`, `guards`, `outs`.
fn stage_item_maps(dag: &Dag, items: &StageItems) -> StageItemMaps {
    let nw = items.words.len();
    let total = nw + items.guards.len() + items.outs.len();
    let mut priority: Vec<(i64, u8)> = vec![(i64::MAX, 2); total];
    let mut key_owner: BTreeMap<Key, usize> = BTreeMap::new();
    let mut node_owner: BTreeMap<Id, usize> = BTreeMap::new();
    for (i, (k, n)) in items.words.iter().enumerate() {
        priority[i] = (k.1, 1);
        key_owner.insert(k.clone(), i);
        record_computed_owner(dag, &mut node_owner, (*n, i));
    }
    for (gi, g) in items.guards.iter().enumerate() {
        let u = nw + gi;
        priority[u] = (i64::MAX - 1, 0);
        record_computed_owner(dag, &mut node_owner, (g.guard.node(), u));
    }
    (key_owner, node_owner, priority)
}

// TRLC-LINKS: REQ-TC-952
/// Root DAG ids of stage item `u`.
fn stage_item_roots(items: &StageItems, u: usize) -> Vec<Id> {
    let nw = items.words.len();
    let ng = items.guards.len();
    if u < nw {
        vec![items.words[u].1]
    } else if u < nw + ng {
        vec![items.guards[u - nw].guard.node()]
    } else {
        let (_, a, v) = &items.outs[u - nw - ng];
        vec![*a, *v]
    }
}

/// Owner maps and adjacency list updated by [`add_stage_item_edges`].
type StageEdgeMaps<'a> = (
    &'a BTreeMap<Key, usize>,
    &'a BTreeMap<Id, usize>,
    &'a mut [BTreeSet<usize>],
);

// TRLC-LINKS: REQ-TC-952
/// Adds RAW (`owner -> u`) and WAR (`u -> w_idx`) edges for stage item `u`.
fn add_stage_item_edges(
    (dag, gi): (&Dag, &GroupIndex),
    (items, u): (&StageItems, usize),
    (key_owner, node_owner, adj): StageEdgeMaps<'_>,
) {
    let roots = stage_item_roots(items, u);
    let stop_at = |id: Id| {
        items.stop_before.contains(&id) || node_owner.get(&id).is_some_and(|&owner| owner != u)
    };
    walk_until_fn(
        (dag, &roots),
        (stop_at, |id| {
            if let Some(&owner) = node_owner.get(&id).filter(|&&o| o != u) {
                adj[owner].insert(u);
            }
            let Some(k) = gi.prev_read_at(dag, id) else {
                return;
            };
            let Some(&w_idx) = key_owner.get(k) else {
                return;
            };
            if w_idx != u && !items.uncond_lazy_saved.contains(k) {
                adj[u].insert(w_idx);
            }
        }),
    );
}

// TRLC-LINKS: REQ-TC-952
/// Orders the items of stage `s` (`words`, `guards`, and `outs`) into topologically
/// sorted WAR/RAW strongly connected components so each word is stored as soon as its
/// same-stage readers finish while preserving ascending-offset component locality.
pub(super) fn order_stage_items(dag: &Dag, gi: &GroupIndex, items: &StageItems) -> Vec<Vec<usize>> {
    let nw = items.words.len();
    let ng = items.guards.len();
    let total = nw + ng + items.outs.len();
    if total == 0 {
        return Vec::new();
    }
    let (key_owner, node_owner, mut priority) = stage_item_maps(dag, items);
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); total];
    for oi in 1..items.outs.len() {
        adj[nw + ng + oi - 1].insert(nw + ng + oi);
    }
    for u in 0..total {
        add_stage_item_edges((dag, gi), (items, u), (&key_owner, &node_owner, &mut adj));
    }
    for g_idx in 0..ng {
        let u = nw + g_idx;
        let max_war = adj[u]
            .iter()
            .filter(|&&v| v < nw)
            .map(|&v| items.words[v].0 .1)
            .max();
        let max_raw = (0..nw)
            .filter(|&w| adj[w].contains(&u))
            .map(|w| items.words[w].0 .1)
            .max();
        priority[u] = (max_war.or(max_raw).unwrap_or(i64::MAX - 1), 0);
    }
    scc_topo_order(&adj, &priority)
}

// TRLC-LINKS: REQ-TC-952
/// Adds WAR edges from item `u` (rooted at `root`) to intra-group words it reads as `Prev`.
fn add_group_war_edges(
    (dag, stop_body, gi): (&Dag, &BTreeSet<Id>, &GroupIndex),
    (u, root): (usize, Id),
    (gkey_owner, adj): (&BTreeMap<Key, usize>, &mut [BTreeSet<usize>]),
) {
    gi.collect_prev_reads((dag, stop_body), &[root], |k| {
        if let Some(&w_idx) = gkey_owner.get(k).filter(|&&w| w != u) {
            adj[u].insert(w_idx);
        }
    });
}

// TRLC-LINKS: REQ-TC-952
/// Orders the words and promoted-select stores of one guarded group body block into WAR
/// strongly connected components so each store happens as soon as its intra-group readers
/// finish.
pub(super) fn order_group_items(
    (dag, stop_body): (&Dag, &BTreeSet<Id>),
    gi: &GroupIndex,
    (words, promoted_ids): (&[GroupWord], &[Id]),
) -> Vec<Vec<usize>> {
    let nw = words.len();
    let total = nw + promoted_ids.len();
    if total == 0 {
        return Vec::new();
    }
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); total];
    let mut priority: Vec<(i64, u8)> = vec![(i64::MAX, 0); total];
    let mut gkey_owner: BTreeMap<Key, usize> = BTreeMap::new();
    for (i, w) in words.iter().enumerate() {
        priority[i] = (w.key.1, 1);
        gkey_owner.insert(w.key.clone(), i);
    }
    let roots = words
        .iter()
        .map(|w| w.val)
        .chain(promoted_ids.iter().map(|sel| gi.promoted[sel].active));
    for (u, root) in roots.enumerate() {
        add_group_war_edges((dag, stop_body, gi), (u, root), (&gkey_owner, &mut adj));
    }
    for pi in 0..promoted_ids.len() {
        let u = nw + pi;
        let max_war = adj[u]
            .iter()
            .filter(|&&v| v < nw)
            .map(|&v| words[v].key.1)
            .max();
        priority[u] = (max_war.unwrap_or(i64::MAX - 1), 0);
    }
    scc_topo_order(&adj, &priority)
}
