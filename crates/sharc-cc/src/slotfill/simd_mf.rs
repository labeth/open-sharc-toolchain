// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Post-allocation SIMD multifunction (`MUL + ALU`, PGR 3-33) pairing inside straight-line
//! SIMD runs (`REQ-TC-661`).
//!
//! Operates inside `slotfill` using exact SIMD `(live_r | live_s)` exit liveness across
//! `SimdOff` ([`super::simd_live`]), 2-word SIMD memory disambiguation (PGR 6-27), and
//! strict ALU/shifter flag-order preservation for MIR translation validation (`sharc-cc-tv`).
//!
//! Because `FMul` touches neither ALU nor shifter status flags, independent or latency-0 WAR
//! `(MUL, ALU)` pairs inside a SIMD run can break false anti-dependences, Kempe-swap operand
//! webs into legal operand banks (`R0..R3`, `R4..R7`, `R8..R11`, `R12..R15`), and bundle
//! into multifunction instructions on both ADSP-2146x and SHARC+ with zero extra moves or
//! spills and unchanged callee-saved / `-fipa-ra` clobber sets.

use super::simd_live::{part_full_r_def, simd_renamable_use};
use super::{mem_independent, Item, Run};
use crate::bundle;
use crate::mir::{Comp, MFunc, Op1, Op2, Reg, MI};
use sharc_isa::machine::Dep;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

/// Maximum search distance (in flattened parts) for a co-issuable `(MUL, ALU)` partner.
const PAIR_WINDOW: usize = 32;
/// Maximum connected Kempe chain size explored per bank swap.
const MAX_KEMPE: usize = 8;
/// Maximum rename + bundle rounds per SIMD run.
const ROUNDS: usize = 2;

/// One maximal intra-run def-use web of a physical data register `R0..R15`.
#[derive(Clone, Debug)]
struct Web {
    reg: u8,
    def: Option<usize>,
    uses: Vec<usize>,
    last_use: usize,
    pinned: bool,
}

impl Web {
    // TRLC-LINKS: REQ-TC-661
    fn start(&self) -> usize {
        self.def.unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-661
    fn interferes(&self, o: &Web) -> bool {
        if self.def.is_none() || o.def.is_none() {
            return self.start() <= o.last_use && o.start() <= self.last_use;
        }
        (self.start() < o.last_use && o.start() < self.last_use) || self.def == o.def
    }
}

/// Indexed intra-run webs grouped by current physical register `R0..R15`.
struct Webs {
    items: Vec<Web>,
    by_reg: [Vec<usize>; 16],
}

impl Webs {
    // TRLC-LINKS: REQ-TC-661
    fn from_items(items: Vec<Web>) -> Self {
        let mut by_reg: [Vec<usize>; 16] = std::array::from_fn(|_| Vec::new());
        for (id, w) in items.iter().enumerate() {
            by_reg[w.reg as usize].push(id);
        }
        Self { items, by_reg }
    }

    // TRLC-LINKS: REQ-TC-661
    fn swap_regs(&mut self, (sa, sb): (&[usize], &[usize]), (ra, rb): (u8, u8)) {
        let (a, b) = (ra as usize, rb as usize);
        self.by_reg[a].retain(|id| !sa.contains(id));
        self.by_reg[b].retain(|id| !sb.contains(id));
        for &id in sa {
            self.items[id].reg = rb;
            self.by_reg[b].push(id);
        }
        for &id in sb {
            self.items[id].reg = ra;
            self.by_reg[a].push(id);
        }
    }
}

/// Incremental builder for intra-run def-use [`Webs`].
struct WebBuilder {
    items: Vec<Web>,
    cur: [Option<usize>; 16],
}

impl WebBuilder {
    // TRLC-LINKS: REQ-TC-661
    fn new() -> Self {
        Self {
            items: Vec::new(),
            cur: [None; 16],
        }
    }

    // TRLC-LINKS: REQ-TC-661
    fn ensure_web(&mut self, r: u8, at: usize) -> usize {
        if let Some(id) = self.cur[r as usize] {
            return id;
        }
        let id = self.items.len();
        self.items.push(Web {
            reg: r,
            def: None,
            uses: Vec::new(),
            last_use: at,
            pinned: true,
        });
        self.cur[r as usize] = Some(id);
        id
    }

    // TRLC-LINKS: REQ-TC-661
    fn record_uses(&mut self, i: usize, mi: &MI, uses: &[Reg]) {
        let ok = simd_renamable_use(mi);
        for n in r_nums(uses) {
            let id = self.ensure_web(n, i);
            let w = &mut self.items[id];
            if w.uses.last() != Some(&i) {
                w.uses.push(i);
            }
            w.last_use = w.last_use.max(i);
            w.pinned |= !ok;
        }
    }

    // TRLC-LINKS: REQ-TC-661
    fn record_defs(&mut self, (i, mi): (usize, &MI), defs: &[Reg], locked: &BTreeSet<usize>) {
        for n in r_nums(defs) {
            if part_full_r_def(mi, Reg::R(n), true) {
                let id = self.items.len();
                self.items.push(Web {
                    reg: n,
                    def: Some(i),
                    uses: Vec::new(),
                    last_use: i,
                    pinned: locked.contains(&i),
                });
                self.cur[n as usize] = Some(id);
            } else {
                let id = self.ensure_web(n, i);
                self.items[id].last_use = self.items[id].last_use.max(i);
                self.items[id].pinned = true;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-661
    fn pin_live_out(&mut self, live_out: u16, end: usize) {
        for r in 0..16u8 {
            if (live_out & (1u16 << r)) != 0 {
                let id = self.ensure_web(r, end);
                self.items[id].last_use = end;
                self.items[id].pinned = true;
            }
        }
    }
}

/// Local reachability tables within [`PAIR_WINDOW`] distinguishing latency-0 WAR edges.
struct Reach {
    any: Vec<u64>,
    pos: Vec<u64>,
    len2: Vec<u64>,
}

impl Reach {
    // TRLC-LINKS: REQ-TC-661
    fn build(n: usize, edges: &[(usize, usize, i32)]) -> Self {
        let succ = local_succs(n, edges);
        let mut r = Self {
            any: vec![0u64; n],
            pos: vec![0u64; n],
            len2: vec![0u64; n],
        };
        let limit = (1u64 << (PAIR_WINDOW + 1)) - 1;
        for i in (0..n).rev() {
            r.propagate(i, &succ[i], limit);
        }
        r
    }

    // TRLC-LINKS: REQ-TC-661
    fn propagate(&mut self, i: usize, succs: &[(usize, i32)], limit: u64) {
        for &(t, lat) in succs {
            let d = t - i;
            let tail = (self.any[t] << d) & limit;
            self.any[i] |= (1u64 << d) | tail;
            self.len2[i] |= tail;
            self.pos[i] |= if lat >= 1 {
                (1u64 << d) | tail
            } else {
                (self.pos[t] << d) & limit
            };
        }
    }

    // TRLC-LINKS: REQ-TC-661
    fn coissuable(&self, a: usize, b: usize) -> bool {
        let (lo, hi) = (a.min(b), a.max(b));
        let d = hi - lo;
        if d == 0 || d > PAIR_WINDOW {
            return false;
        }
        let bit = 1u64 << d;
        (self.any[lo] & bit) == 0 || ((self.pos[lo] & bit) == 0 && (self.len2[lo] & bit) == 0)
    }
}

// TRLC-LINKS: REQ-TC-661
fn local_succs(n: usize, edges: &[(usize, usize, i32)]) -> Vec<Vec<(usize, i32)>> {
    let mut succ = vec![Vec::new(); n];
    for &(f, t, lat) in edges {
        if t > f && t - f <= PAIR_WINDOW {
            succ[f].push((t, lat));
        }
    }
    succ
}

/// Operand `(reg_num, inst_idx, target_bank)` requirement.
type Req = (u8, usize, u8);
/// Kempe swap step `(set_a, set_b, old_reg, new_reg)`.
type SwapStep = (Vec<usize>, Vec<usize>, u8, u8);
/// Borrowed Kempe swap pair for rewriting flattened instructions.
type SwapRef<'a> = ((&'a [usize], &'a [usize]), (u8, u8));
/// Dependence edge `(from, to, latency)` inside a SIMD run.
type Edge = (usize, usize, i32);
/// Ready-queue entry `(negated_priority, part_index)`.
type ReadyItem = Reverse<(i32, usize)>;
/// Mutable `(skipped, deferred)` lists used during group selection.
type ReadyLists<'a> = (&'a mut Vec<ReadyItem>, &'a mut Vec<ReadyItem>);

/// Mutable state for pairing unlocked `(MUL, ALU)` ops inside one SIMD run.
struct PairState {
    flat: Vec<MI>,
    inst_of: Vec<usize>,
    matched: Vec<bool>,
    partner: Vec<Option<usize>>,
    webs: Webs,
    reach: Reach,
    allowed_r: u16,
}

// TRLC-LINKS: REQ-TC-661
/// Attempts post-RA SIMD multifunction `MUL + ALU` pairing on the current SIMD `Run`.
/// Keeps the rewritten run iff its estimated cost (instructions + DAG + result stalls)
/// strictly improves, or matches cost with fewer instructions.
pub(super) fn pair_simd_run(r: &mut Run<'_>, priv_tables: &BTreeMap<Reg, usize>) -> bool {
    if !eligible_run(r) {
        return false;
    }
    let old = r.listing();
    let (flat0, locked0, _) = flatten_locked(&old);
    if !has_both_unlocked(&flat0, &locked0) {
        return false;
    }
    let best = search_best(r, &old);
    if !accept_candidate(&old, &best) {
        return false;
    }
    let mut items: Vec<Item> = best.iter().map(|m| Item::new(r.mf, m, true)).collect();
    super::mark_priv_tables(&mut items, priv_tables);
    r.items = items;
    r.kills.clear();
    true
}

// TRLC-LINKS: REQ-TC-661
fn eligible_run(r: &Run<'_>) -> bool {
    r.simd && r.allowed_r != 0 && !r.items.iter().any(|it| !it.gone && it.stub)
}

// TRLC-LINKS: REQ-TC-661
fn accept_candidate(old: &[MI], best: &[MI]) -> bool {
    if best == old {
        return false;
    }
    let sharc_plus = crate::target::cpu().has_dp();
    !sharc_plus || count_mf_pairs(best) > count_mf_pairs(old)
}

// TRLC-LINKS: REQ-TC-661
fn search_best(r: &Run<'_>, old: &[MI]) -> Vec<MI> {
    let mut best = old.to_vec();
    let mut best_score = run_score(r, old);
    if let Some(cand) = try_anti_dep_pass(r, &best) {
        update_best(r, (&mut best_score, &mut best), cand);
    }
    for _ in 0..ROUNDS {
        let Some((renamed, partners)) = rename_round(r, &best) else {
            break;
        };
        let cand = bundle_simd(r, &renamed, &partners);
        if !update_best(r, (&mut best_score, &mut best), cand) {
            break;
        }
    }
    best
}

// TRLC-LINKS: REQ-TC-661
fn update_best(
    r: &Run<'_>,
    (best_score, best): (&mut (u64, usize), &mut Vec<MI>),
    cand: Vec<MI>,
) -> bool {
    let sc = run_score(r, &cand);
    if sc < *best_score {
        *best_score = sc;
        *best = cand;
        true
    } else {
        false
    }
}

// TRLC-LINKS: REQ-TC-661
fn count_mf_pairs(insts: &[MI]) -> usize {
    insts
        .iter()
        .filter(|m| matches!(m, MI::Multi(p) if has_mf_pair(p)))
        .count()
}

// TRLC-LINKS: REQ-TC-661
/// Estimated `(cycles, instructions)` of a SIMD run: instructions + DAG stalls + SHARC+
/// 2-cycle result stalls (matching `crate::ordered_cost`).
fn run_score(r: &Run<'_>, insts: &[MI]) -> (u64, usize) {
    let mut all = r.before.clone();
    all.extend(insts.iter().cloned());
    let dag = dag_stalls(&all, crate::dag_window());
    let res = if crate::postsched::enabled() {
        result_stalls(r.mf, &all, r.before.len())
    } else {
        0
    };
    (insts.len() as u64 + dag + res, insts.len())
}

// TRLC-LINKS: REQ-TC-661
fn dag_stalls(all: &[MI], w: usize) -> u64 {
    (0..all.len())
        .flat_map(|p| (1..=w).map(move |d| (p, d)))
        .filter_map(|(p, d)| all.get(p + d).map(|x| crate::dag_stall_at(&all[p], x, d)))
        .sum()
}

// TRLC-LINKS: REQ-TC-661
fn result_stalls(mf: &MFunc, all: &[MI], lead: usize) -> u64 {
    (lead..all.len())
        .map(|i| {
            result_stall_at(
                mf,
                &all[i.saturating_sub(crate::result_window())..i],
                &all[i],
            )
        })
        .sum()
}

// TRLC-LINKS: REQ-TC-661
fn mi_parts(m: &MI) -> &[MI] {
    match m {
        MI::Multi(v) => v.as_slice(),
        x => std::slice::from_ref(x),
    }
}

// TRLC-LINKS: REQ-TC-661
fn result_stall_at(mf: &MFunc, prev: &[MI], cur: &MI) -> u64 {
    prev.iter()
        .enumerate()
        .map(|(idx, p)| {
            let d = (prev.len() - idx) as i32;
            mi_parts(p)
                .iter()
                .flat_map(|x| mi_parts(cur).iter().map(move |y| (x, y)))
                .map(|(x, y)| crate::sched::result_stall(mf, (x, y), d))
                .max()
                .unwrap_or(0)
        })
        .max()
        .unwrap_or(0) as u64
}

// TRLC-LINKS: REQ-TC-661
fn try_anti_dep_pass(r: &Run<'_>, sched: &[MI]) -> Option<Vec<MI>> {
    let (mut flat, locked, _) = flatten_locked(sched);
    let locked_defs = existing_mf_defs(&flat, &locked);
    if !break_anti_deps(&mut flat, &locked_defs, (r.live_out, r.allowed_r)) {
        return None;
    }
    let none = vec![None; flat.len()];
    Some(bundle_simd(r, &flat, &none))
}

// TRLC-LINKS: REQ-TC-661
fn flatten_locked(sched: &[MI]) -> (Vec<MI>, Vec<bool>, Vec<usize>) {
    let (mut flat, mut locked, mut inst_of) = (Vec::new(), Vec::new(), Vec::new());
    for (idx, mi) in sched.iter().enumerate() {
        match mi {
            MI::Multi(parts) => {
                let mf = has_mf_pair(parts);
                flat.extend(parts.iter().cloned());
                locked.extend(std::iter::repeat_n(mf, parts.len()));
                inst_of.extend(std::iter::repeat_n(idx, parts.len()));
            }
            _ => {
                flat.push(mi.clone());
                locked.push(false);
                inst_of.push(idx);
            }
        }
    }
    (flat, locked, inst_of)
}

// TRLC-LINKS: REQ-TC-661
fn has_mf_pair(parts: &[MI]) -> bool {
    parts
        .iter()
        .filter(|p| bundle::pair_unit(p).is_some())
        .count()
        >= 2
}

// TRLC-LINKS: REQ-TC-661
fn has_both_unlocked(flat: &[MI], locked: &[bool]) -> bool {
    let (mut mul, mut alu) = (false, false);
    for (i, mi) in flat.iter().enumerate() {
        if locked[i] {
            continue;
        }
        match bundle::pair_unit(mi) {
            Some(false) => mul = true,
            Some(true) => alu = true,
            None => {}
        }
    }
    mul && alu
}

// TRLC-LINKS: REQ-TC-661
fn existing_mf_defs(flat: &[MI], locked: &[bool]) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    for (i, &is_locked) in locked.iter().enumerate() {
        if is_locked {
            collect_locked_uses(flat, i, &mut out);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-661
fn collect_locked_uses(flat: &[MI], i: usize, out: &mut BTreeSet<usize>) {
    for n in r_nums(&flat[i].defs_uses().1) {
        if let Some(d) = reaching_def(flat, i, n) {
            out.insert(d);
        }
    }
}

// TRLC-LINKS: REQ-TC-661
fn reaching_def(flat: &[MI], use_i: usize, reg: u8) -> Option<usize> {
    for i in (0..use_i).rev() {
        if flat[i].defs_uses().0.contains(&Reg::R(reg)) {
            return part_full_r_def(&flat[i], Reg::R(reg), true).then_some(i);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-661
fn build_webs(flat: &[MI], live_out: u16, locked: &BTreeSet<usize>) -> Webs {
    let mut b = WebBuilder::new();
    for (i, mi) in flat.iter().enumerate() {
        let (defs, uses) = mi.defs_uses();
        b.record_uses(i, mi, &uses);
        b.record_defs((i, mi), &defs, locked);
    }
    b.pin_live_out(live_out, flat.len());
    Webs::from_items(b.items)
}

// TRLC-LINKS: REQ-TC-661
fn r_nums(regs: &[Reg]) -> impl Iterator<Item = u8> + '_ {
    regs.iter().filter_map(|r| match *r {
        Reg::R(n) if n < 16 => Some(n),
        _ => None,
    })
}

// TRLC-LINKS: REQ-TC-661
fn break_anti_deps(
    flat: &mut [MI],
    locked: &BTreeSet<usize>,
    (live_out, allowed_r): (u16, u16),
) -> bool {
    let mut webs = build_webs(flat, live_out, locked);
    let mut has_pinned = [false; 16];
    for w in &webs.items {
        has_pinned[w.reg as usize] |= w.pinned;
    }
    let mut kept_one = [false; 16];
    let mut changed = false;
    for id in 0..webs.items.len() {
        let r = webs.items[id].reg as usize;
        if webs.by_reg[r].len() < 2 || webs.items[id].pinned {
            continue;
        }
        if !has_pinned[r] && !kept_one[r] {
            kept_one[r] = true;
            continue;
        }
        let pref = preferred_bank(flat, &webs.items[id]);
        let Some(cand) = free_reg_for(&webs, id, (allowed_r, pref)) else {
            continue;
        };
        rewrite_flat(flat, &webs, ((&[id], &[]), (r as u8, cand)));
        webs.swap_regs((&[id], &[]), (r as u8, cand));
        changed = true;
    }
    changed
}

// TRLC-LINKS: REQ-TC-661
fn preferred_bank(flat: &[MI], w: &Web) -> Option<u8> {
    let r = Reg::R(w.reg);
    w.uses.iter().find_map(|&u| use_preferred_bank(&flat[u], r))
}

// TRLC-LINKS: REQ-TC-661
fn use_preferred_bank(mi: &MI, r: Reg) -> Option<u8> {
    match bundle::pair_unit(mi) {
        Some(false) => {
            let other = mi.defs_uses().1.into_iter().find(|&x| x != r);
            Some(match other {
                Some(Reg::R(n)) if n < 4 => 1,
                _ => 0,
            })
        }
        Some(true) => {
            let uses = mi.defs_uses().1;
            Some(match uses.as_slice() {
                [a, b] if *b == r && *a != r => 3,
                _ => 2,
            })
        }
        None => None,
    }
}

// TRLC-LINKS: REQ-TC-661
fn free_reg_for(webs: &Webs, id: usize, (allowed_r, pref): (u16, Option<u8>)) -> Option<u8> {
    let w = &webs.items[id];
    (0..16u8)
        .filter(|&c| {
            c != w.reg
                && (allowed_r & (1u16 << c)) != 0
                && !webs.by_reg[c as usize]
                    .iter()
                    .any(|&j| w.interferes(&webs.items[j]))
        })
        .min_by_key(|&c| {
            let n = webs.by_reg[c as usize].len();
            let miss = usize::from(pref.is_some_and(|b| c / 4 != b));
            (n > 0, miss, n, c)
        })
}

// TRLC-LINKS: REQ-TC-661
fn rename_round(r: &Run<'_>, sched: &[MI]) -> Option<(Vec<MI>, Vec<Option<usize>>)> {
    let (flat, locked, inst_of) = flatten_locked(sched);
    if !has_both_unlocked(&flat, &locked) {
        return None;
    }
    let edges = simd_deps(r, &flat);
    let reach = Reach::build(flat.len(), &edges);
    let locked_defs = existing_mf_defs(&flat, &locked);
    let webs = build_webs(&flat, r.live_out, &locked_defs);
    let n = flat.len();
    let mut st = PairState {
        flat,
        inst_of,
        matched: locked,
        partner: vec![None; n],
        webs,
        reach,
        allowed_r: r.allowed_r,
    };
    let mut paired = 0usize;
    for x in 0..n {
        if !st.matched[x] && bundle::pair_unit(&st.flat[x]) == Some(false) && st.try_pair_mul(x) {
            paired += 1;
        }
    }
    (paired > 0).then_some((st.flat, st.partner))
}

impl PairState {
    // TRLC-LINKS: REQ-TC-661
    fn try_pair_mul(&mut self, x: usize) -> bool {
        let lo = x.saturating_sub(PAIR_WINDOW);
        let hi = (x + PAIR_WINDOW + 1).min(self.flat.len());
        let mut cands: Vec<usize> = (lo..hi).filter(|&y| self.alu_cand(x, y)).collect();
        cands.sort_by_key(|&y| (self.inst_of[y].abs_diff(self.inst_of[x]), y.abs_diff(x)));
        for y in cands {
            if self.try_rename_pair(x, y) {
                self.matched[x] = true;
                self.matched[y] = true;
                self.partner[x] = Some(y);
                self.partner[y] = Some(x);
                return true;
            }
        }
        false
    }

    // TRLC-LINKS: REQ-TC-661
    fn alu_cand(&self, x: usize, y: usize) -> bool {
        if self.matched[y] || bundle::pair_unit(&self.flat[y]) != Some(true) {
            return false;
        }
        let (a, b) = (&self.flat[x], &self.flat[y]);
        self.reach.coissuable(x, y) && !same_def(a, b) && can_mf_bundle(a, b)
    }

    // TRLC-LINKS: REQ-TC-661
    fn try_rename_pair(&mut self, x: usize, y: usize) -> bool {
        for reqs in bank_plans(&self.flat[x], &self.flat[y], (x, y)) {
            if let Some((web_ids, swaps)) = self.solve_plan(&reqs) {
                self.commit_plan(&web_ids, &swaps);
                return true;
            }
        }
        false
    }

    // TRLC-LINKS: REQ-TC-661
    fn commit_plan(&mut self, web_ids: &[usize], swaps: &[SwapStep]) {
        for (sa, sb, ra, rb) in swaps {
            rewrite_flat(&mut self.flat, &self.webs, ((sa, sb), (*ra, *rb)));
        }
        for &w in web_ids {
            self.webs.items[w].pinned = true;
        }
    }

    // TRLC-LINKS: REQ-TC-661
    fn solve_plan(&mut self, reqs: &[Req]) -> Option<(Vec<usize>, Vec<SwapStep>)> {
        let web_ids: Vec<usize> = reqs
            .iter()
            .map(|&(reg, op_i, _)| find_web_for(&self.webs, op_i, reg))
            .collect::<Option<Vec<_>>>()?;
        let mut pinned = BTreeSet::new();
        let mut swaps: Vec<SwapStep> = Vec::new();
        for (&w_id, &(_, _, bank)) in web_ids.iter().zip(reqs) {
            if !self.place_in_bank((w_id, bank), &pinned, &mut swaps) {
                self.rollback_swaps(&swaps);
                return None;
            }
            pinned.insert(w_id);
        }
        Some((web_ids, swaps))
    }

    // TRLC-LINKS: REQ-TC-661
    fn place_in_bank(
        &mut self,
        (w_id, bank): (usize, u8),
        pinned: &BTreeSet<usize>,
        swaps: &mut Vec<SwapStep>,
    ) -> bool {
        if self.webs.items[w_id].reg / 4 == bank {
            return true;
        }
        let Some(step) = pick_best_swap(&self.webs, (w_id, bank), (pinned, self.allowed_r)) else {
            return false;
        };
        self.webs.swap_regs((&step.0, &step.1), (step.2, step.3));
        swaps.push(step);
        true
    }

    // TRLC-LINKS: REQ-TC-661
    fn rollback_swaps(&mut self, swaps: &[SwapStep]) {
        for (sa, sb, ra, rb) in swaps.iter().rev() {
            self.webs.swap_regs((sa, sb), (*rb, *ra));
        }
    }
}

// TRLC-LINKS: REQ-TC-661
fn can_mf_bundle(a: &MI, b: &MI) -> bool {
    bundle::comps_pair(a, b) && !bundle::dual_add_sub(a, b) && bundle::groups_possible(a, b)
}

// TRLC-LINKS: REQ-TC-661
fn find_web_for(webs: &Webs, use_i: usize, reg: u8) -> Option<usize> {
    webs.by_reg[reg as usize].iter().copied().find(|&id| {
        let w = &webs.items[id];
        w.start() <= use_i && use_i <= w.last_use && w.uses.contains(&use_i)
    })
}

// TRLC-LINKS: REQ-TC-661
fn pick_best_swap(
    webs: &Webs,
    (w_id, bank): (usize, u8),
    (pinned, allowed_r): (&BTreeSet<usize>, u16),
) -> Option<SwapStep> {
    let ra = webs.items[w_id].reg;
    let lo = bank * 4;
    let mut best: Option<((usize, usize), SwapStep)> = None;
    for cand in lo..lo + 4 {
        if cand == ra || (allowed_r & (1u16 << cand)) == 0 {
            continue;
        }
        let Some((sa, sb)) = kempe_chain(webs, (w_id, cand), pinned) else {
            continue;
        };
        let score = (usize::from(!sb.is_empty()), sa.len() + sb.len());
        if best.as_ref().is_none_or(|b| score < b.0) {
            best = Some((score, (sa, sb, ra, cand)));
        }
    }
    best.map(|b| b.1)
}

// TRLC-LINKS: REQ-TC-661
fn kempe_chain(
    webs: &Webs,
    (start, rb): (usize, u8),
    pinned: &BTreeSet<usize>,
) -> Option<(Vec<usize>, Vec<usize>)> {
    if !can_start_kempe(webs, (start, rb), pinned) {
        return None;
    }
    let ra = webs.items[start].reg;
    let (mut sa, mut sb) = (vec![start], Vec::new());
    let (mut ia, mut ib) = (0usize, 0usize);
    while ia < sa.len() || ib < sb.len() {
        let ok_a = expand_side((webs, pinned), (&sa, &mut sb), (&mut ia, rb));
        let ok_b = ok_a && expand_side((webs, pinned), (&sb, &mut sa), (&mut ib, ra));
        if !ok_b {
            return None;
        }
    }
    Some((sa, sb))
}

// TRLC-LINKS: REQ-TC-661
fn can_start_kempe(webs: &Webs, (start, rb): (usize, u8), pinned: &BTreeSet<usize>) -> bool {
    webs.items[start].reg != rb && !webs.items[start].pinned && !pinned.contains(&start)
}

// TRLC-LINKS: REQ-TC-661
fn expand_side(
    (webs, pinned): (&Webs, &BTreeSet<usize>),
    (src, dst): (&[usize], &mut Vec<usize>),
    (idx, other_reg): (&mut usize, u8),
) -> bool {
    while *idx < src.len() {
        let w = src[*idx];
        *idx += 1;
        if !expand_into(webs, (w, other_reg, src.len()), (pinned, dst)) {
            return false;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-661
fn expand_into(
    webs: &Webs,
    (src_id, other_reg, other_len): (usize, u8, usize),
    (pinned, dst): (&BTreeSet<usize>, &mut Vec<usize>),
) -> bool {
    let src = &webs.items[src_id];
    for &j in &webs.by_reg[other_reg as usize] {
        let w = &webs.items[j];
        if dst.contains(&j) || !src.interferes(w) {
            continue;
        }
        if w.pinned || pinned.contains(&j) || other_len + dst.len() >= MAX_KEMPE {
            return false;
        }
        dst.push(j);
    }
    true
}

// TRLC-LINKS: REQ-TC-661
fn rewrite_flat(flat: &mut [MI], webs: &Webs, ((sa, sb), (ra, rb)): SwapRef<'_>) {
    let mut touched = BTreeSet::new();
    for &id in sa.iter().chain(sb) {
        touched.extend(webs.items[id].def);
        touched.extend(webs.items[id].uses.iter().copied());
    }
    let (a, b) = (Reg::R(ra), Reg::R(rb));
    for k in touched {
        let def_m = (has_def(webs, sa, k), has_def(webs, sb, k));
        let use_m = (has_use(webs, sa, k), has_use(webs, sb, k));
        flat[k].map_regs(&mut |r, is_def| {
            let (ma, mb) = if is_def { def_m } else { use_m };
            swap_reg_if(r, (a, b), (ma, mb))
        });
    }
}

// TRLC-LINKS: REQ-TC-661
fn has_def(webs: &Webs, set: &[usize], k: usize) -> bool {
    set.iter().any(|&w| webs.items[w].def == Some(k))
}

// TRLC-LINKS: REQ-TC-661
fn has_use(webs: &Webs, set: &[usize], k: usize) -> bool {
    set.iter().any(|&w| webs.items[w].uses.contains(&k))
}

// TRLC-LINKS: REQ-TC-661
fn swap_reg_if(r: Reg, (a, b): (Reg, Reg), (ma, mb): (bool, bool)) -> Reg {
    if ma && r == a {
        b
    } else if mb && r == b {
        a
    } else {
        r
    }
}

// TRLC-LINKS: REQ-TC-661
fn same_def(a: &MI, b: &MI) -> bool {
    let da = a.defs_uses().0;
    let db = b.defs_uses().0;
    da.iter().any(|r| db.contains(r))
}

// TRLC-LINKS: REQ-TC-661
fn bank_plans(mul: &MI, alu: &MI, (x, y): (usize, usize)) -> Vec<Vec<Req>> {
    let (_, mu) = mul.defs_uses();
    let [Reg::R(m0), Reg::R(m1)] = mu.as_slice() else {
        return Vec::new();
    };
    if *m0 >= 16 || *m1 >= 16 || m0 == m1 {
        return Vec::new();
    }
    let alu_opts = alu_bank_opts(alu, y);
    let mul_opts = [[(*m0, x, 0), (*m1, x, 1)], [(*m0, x, 1), (*m1, x, 0)]];
    let mut plans = Vec::new();
    for mo in mul_opts {
        for ao in &alu_opts {
            let mut v = Vec::with_capacity(4);
            v.extend_from_slice(&mo);
            v.extend_from_slice(ao);
            plans.push(v);
        }
    }
    plans.sort_by_key(|p| p.iter().filter(|&&(r, _, b)| r / 4 != b).count());
    plans
}

// TRLC-LINKS: REQ-TC-661
fn alu_bank_opts(alu: &MI, y: usize) -> Vec<Vec<Req>> {
    let MI::Comp(None, c) = alu else {
        return Vec::new();
    };
    match c {
        Comp::Op2(op, _, Reg::R(a), Reg::R(b)) if *a < 16 && *b < 16 && a != b => {
            if matches!(op, Op2::Add | Op2::FAdd) {
                vec![vec![(*a, y, 2), (*b, y, 3)], vec![(*a, y, 3), (*b, y, 2)]]
            } else {
                vec![vec![(*a, y, 2), (*b, y, 3)]]
            }
        }
        Comp::Op1(_, _, Reg::R(a)) if *a < 16 => vec![vec![(*a, y, 2)]],
        _ => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-661
/// Exact SIMD dependence DAG over `ops`: register RAW/WAR/WAW (with SHARC+ result latencies),
/// 2-word SIMD memory aliasing, and strict ALU/shifter flag order for MIR TV.
fn simd_deps(r: &Run<'_>, ops: &[MI]) -> Vec<(usize, usize, i32)> {
    let items: Vec<Item> = ops.iter().map(|m| Item::new(r.mf, m, true)).collect();
    let mut edges = Vec::new();
    add_reg_and_mem_edges(r, (ops, &items), &mut edges);
    add_flag_edges(ops, &mut edges);
    edges
}

// TRLC-LINKS: REQ-TC-661
fn add_reg_and_mem_edges(
    r: &Run<'_>,
    (ops, items): (&[MI], &[Item]),
    edges: &mut Vec<(usize, usize, i32)>,
) {
    let n = ops.len();
    for i in 0..n {
        for j in i + 1..n {
            add_pair_edges(r, (ops, items), ((i, j), edges));
        }
    }
}

// TRLC-LINKS: REQ-TC-661
fn add_pair_edges(
    r: &Run<'_>,
    (ops, items): (&[MI], &[Item]),
    ((i, j), edges): ((usize, usize), &mut Vec<Edge>),
) {
    let (xi, xj) = (&items[i], &items[j]);
    if let Some(lat) = pair_reg_lat(r.mf, (&ops[i], &ops[j]), (xi, xj)) {
        edges.push((i, j, lat));
    }
    if !mem_independent((&xi.mem, &xj.mem), (r.private, true)) {
        edges.push((i, j, machine().latency(Dep::Memory)));
    }
}

// TRLC-LINKS: REQ-TC-661
fn pair_reg_lat(mf: &MFunc, (a, b): (&MI, &MI), (xi, xj): (&Item, &Item)) -> Option<i32> {
    let raw = xi.defs.iter().any(|r| xj.uses.contains(r));
    let waw = xi.defs.iter().any(|r| xj.defs.contains(r));
    let war_reg = xi.uses.iter().find(|r| xj.defs.contains(r)).copied();
    if !raw && !waw && war_reg.is_none() {
        return None;
    }
    let base = match (raw, waw) {
        (true, _) => machine().latency(Dep::True),
        (false, true) => machine().latency(Dep::Output),
        _ => 0,
    };
    let raw_lat = if raw { raw_latency(mf, (a, b)) } else { 0 };
    let war_lat = war_reg.map_or(0, war_latency);
    Some(base.max(raw_lat).max(war_lat))
}

// TRLC-LINKS: REQ-TC-661
/// The next instruction plus the stall of `b` right behind `a` (results, DAG registers).
fn raw_latency(mf: &MFunc, (a, b): (&MI, &MI)) -> i32 {
    let next = machine().latency(Dep::True);
    let res = next + crate::sched::result_stall(mf, (a, b), 1);
    let dag = next + crate::dag_stall_at(a, b, 1) as i32;
    res.max(dag)
}

// TRLC-LINKS: REQ-TC-661
fn machine() -> &'static dyn sharc_isa::machine::Machine {
    crate::target::machine()
}

// TRLC-LINKS: REQ-TC-661
/// Keeps DAG/system register WAR ordered at latency >= 1; data-reg WAR may co-issue.
fn war_latency(reg: Reg) -> i32 {
    i32::from(!matches!(reg, Reg::R(_)))
}

/// Tracks strict ALU-flag and shifter-flag writer ordering + conditional reader fences.
#[derive(Default)]
struct FlagTracker {
    last_alu: Option<usize>,
    last_sh: Option<usize>,
    readers: Vec<usize>,
}

impl FlagTracker {
    // TRLC-LINKS: REQ-TC-661
    fn record_read(&mut self, i: usize, edges: &mut Vec<(usize, usize, i32)>) {
        let lat = machine().latency(Dep::True);
        for p in [self.last_alu, self.last_sh].into_iter().flatten() {
            edges.push((p, i, lat));
        }
        self.readers.push(i);
    }

    // TRLC-LINKS: REQ-TC-661
    fn record_write(&mut self, is_alu: bool, i: usize, edges: &mut Vec<(usize, usize, i32)>) {
        let slot = if is_alu {
            &mut self.last_alu
        } else {
            &mut self.last_sh
        };
        if let Some(p) = *slot {
            edges.push((p, i, machine().latency(Dep::Output)));
        }
        // a reader stays before the next writer (an order, not a latency)
        edges.extend(
            self.readers
                .iter()
                .filter(|&&rd| rd < i)
                .map(|&rd| (rd, i, 1)),
        );
        *slot = Some(i);
    }
}

// TRLC-LINKS: REQ-TC-661
/// Strict ALU-flag and shifter-flag writer ordering + conditional reader fences.
fn add_flag_edges(ops: &[MI], edges: &mut Vec<(usize, usize, i32)>) {
    let mut ft = FlagTracker::default();
    for (i, mi) in ops.iter().enumerate() {
        let (alu, sh, rd) = flag_effects(mi);
        if rd {
            ft.record_read(i, edges);
        }
        if alu {
            ft.record_write(true, i, edges);
        }
        if sh {
            ft.record_write(false, i, edges);
        }
    }
}

// TRLC-LINKS: REQ-TC-661
fn flag_effects(mi: &MI) -> (bool, bool, bool) {
    match mi {
        MI::Mov(c, ..) => (false, false, c.is_some()),
        MI::Comp(c, k) => {
            let (alu, sh, carry) = comp_flags(k);
            (alu, sh, c.is_some() || carry)
        }
        _ => (false, false, false),
    }
}

// TRLC-LINKS: REQ-TC-661
fn comp_flags(k: &Comp) -> (bool, bool, bool) {
    match k {
        Comp::Op2(Op2::Mul(..) | Op2::FMul, ..)
        | Comp::MrMul(..)
        | Comp::MrMac(..)
        | Comp::MrSat(..)
        | Comp::MrRnd(..)
        | Comp::MrSatTo(..)
        | Comp::MrClear(..)
        | Comp::MrRead(..)
        | Comp::MrWrite(..)
        | Comp::Dp(crate::dp::DpKind::Mul, _) => (false, false, false),
        Comp::Op2(Op2::Lshift | Op2::Ashift | Op2::Rot, ..)
        | Comp::Btst(..)
        | Comp::Op1(
            Op1::LshiftI(_)
            | Op1::AshiftI(_)
            | Op1::RotI(_)
            | Op1::Fext(..)
            | Op1::Fdep(..)
            | Op1::BsetI(_)
            | Op1::BclrI(_)
            | Op1::Leftz,
            ..,
        ) => (false, true, false),
        Comp::Op2(Op2::AddCi | Op2::SubCi, ..) => (true, false, true),
        Comp::Fixup(..) => (true, true, false),
        _ => (true, false, false),
    }
}

/// Critical-path list scheduler for one straight-line SIMD run.
struct SimdSched<'a, 'b> {
    r: &'a Run<'b>,
    ops: &'a [MI],
    partners: &'a [Option<usize>],
    succ: Vec<Vec<(usize, i32)>>,
    prio: Vec<i32>,
    left: Vec<usize>,
    ready: Vec<i32>,
    waiting: BinaryHeap<Reverse<(i32, i32, usize)>>,
    avail: BinaryHeap<Reverse<(i32, usize)>>,
    cycle: i32,
}

impl<'a, 'b> SimdSched<'a, 'b> {
    // TRLC-LINKS: REQ-TC-661
    fn new(r: &'a Run<'b>, ops: &'a [MI], partners: &'a [Option<usize>]) -> Self {
        let n = ops.len();
        let edges = simd_deps(r, ops);
        let mut succ = vec![Vec::new(); n];
        let mut left = vec![0usize; n];
        for &(f, t, lat) in &edges {
            succ[f].push((t, lat));
            left[t] += 1;
        }
        let mut prio = vec![1i32; n];
        for k in (0..n).rev() {
            prio[k] = succ[k]
                .iter()
                .map(|&(t, l)| l.max(1) + prio[t])
                .max()
                .unwrap_or(1);
        }
        let waiting = (0..n)
            .filter(|&k| left[k] == 0)
            .map(|k| Reverse((0, -prio[k], k)))
            .collect();
        Self {
            r,
            ops,
            partners,
            succ,
            prio,
            left,
            ready: vec![0i32; n],
            waiting,
            avail: BinaryHeap::new(),
            cycle: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-661
    fn run(mut self) -> Vec<MI> {
        let mut out = Vec::new();
        while !self.waiting.is_empty() || !self.avail.is_empty() {
            self.drain();
            if self.avail.is_empty() {
                self.cycle = self.cycle.max(self.waiting.peek().unwrap().0 .0);
                self.drain();
            }
            let group = self.pick_group();
            out.push(emit_group(self.r.mf, self.ops, group));
            self.cycle += 1;
        }
        out
    }

    // TRLC-LINKS: REQ-TC-661
    fn drain(&mut self) {
        while let Some(&Reverse((rc, p, k))) = self.waiting.peek() {
            if rc > self.cycle {
                break;
            }
            self.waiting.pop();
            self.avail.push(Reverse((p, k)));
        }
    }

    // TRLC-LINKS: REQ-TC-661
    fn pick_group(&mut self) -> Vec<usize> {
        let mut group = Vec::new();
        let mut skipped = Vec::new();
        let mut deferred = Vec::new();
        while let Some(item @ Reverse((_, k))) = self.avail.pop() {
            if self.should_defer(k, &skipped) {
                deferred.push(item);
                continue;
            }
            if !self.group_fits(&group, k) {
                skipped.push(item);
                continue;
            }
            self.commit_with_mate(k, &mut group, (&mut skipped, &mut deferred));
        }
        if group.is_empty() {
            self.release_one_deferred(&mut group, &mut deferred);
        }
        self.avail.extend(skipped);
        self.avail.extend(deferred);
        group
    }

    // TRLC-LINKS: REQ-TC-661
    fn should_defer(&self, k: usize, skipped: &[Reverse<(i32, usize)>]) -> bool {
        let Some(mate) = self.partners[k] else {
            return false;
        };
        let war_releases = self.succ[k].contains(&(mate, 0)) && self.left[mate] == 1;
        !war_releases && !in_avail_or_skipped(mate, &self.avail, skipped)
    }

    // TRLC-LINKS: REQ-TC-661
    fn commit_with_mate(&mut self, k: usize, group: &mut Vec<usize>, lists: ReadyLists<'_>) {
        group.push(k);
        self.place_part(k);
        let Some(mate) = self.partners[k] else {
            return;
        };
        if self.group_fits(group, mate) && self.pull_mate(mate, lists) {
            group.push(mate);
            self.place_part(mate);
        }
    }

    // TRLC-LINKS: REQ-TC-661
    fn release_one_deferred(&mut self, group: &mut Vec<usize>, deferred: &mut Vec<ReadyItem>) {
        deferred.sort_unstable();
        if let Some(Reverse((_, k))) = deferred.first().copied() {
            deferred.remove(0);
            group.push(k);
            self.place_part(k);
        }
    }

    // TRLC-LINKS: REQ-TC-661
    fn pull_mate(&mut self, mate: usize, (skipped, deferred): ReadyLists<'_>) -> bool {
        remove_queued(skipped, mate)
            || remove_queued(deferred, mate)
            || remove_heap(&mut self.avail, mate)
    }

    // TRLC-LINKS: REQ-TC-661
    fn place_part(&mut self, k: usize) {
        for idx in 0..self.succ[k].len() {
            let (t, lat) = self.succ[k][idx];
            self.ready[t] = self.ready[t].max(self.cycle + lat);
            self.left[t] -= 1;
            if self.left[t] == 0 {
                self.enqueue_ready(t);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-661
    fn enqueue_ready(&mut self, t: usize) {
        if self.ready[t] <= self.cycle {
            self.avail.push(Reverse((-self.prio[t], t)));
        } else {
            self.waiting
                .push(Reverse((self.ready[t], -self.prio[t], t)));
        }
    }

    // TRLC-LINKS: REQ-TC-661
    fn group_fits(&self, group: &[usize], k: usize) -> bool {
        if group.is_empty() {
            return true;
        }
        let mut idx: Vec<usize> = group.iter().copied().chain([k]).collect();
        idx.sort_unstable();
        let parts: Vec<MI> = idx.iter().map(|&i| self.ops[i].clone()).collect();
        if bundle::has_dual(&parts) || bundle::realize(self.r.mf, &parts).is_none() {
            return false;
        }
        let cur = Item::new(
            self.r.mf,
            &MI::Multi(group.iter().map(|&i| self.ops[i].clone()).collect()),
            true,
        );
        let cand = Item::new(self.r.mf, &self.ops[k], true);
        !self.r.new_dual_bus(&cur, &cand)
    }
}

// TRLC-LINKS: REQ-TC-661
/// Bundles `ops` under `simd_deps` using critical-path list scheduling, giving a priority
/// boost to matched `(MUL, ALU)` partners so newly aligned pairs co-issue together.
fn bundle_simd(r: &Run<'_>, ops: &[MI], partners: &[Option<usize>]) -> Vec<MI> {
    SimdSched::new(r, ops, partners).run()
}

// TRLC-LINKS: REQ-TC-661
fn in_avail_or_skipped(
    mate: usize,
    avail: &BinaryHeap<Reverse<(i32, usize)>>,
    skipped: &[Reverse<(i32, usize)>],
) -> bool {
    skipped.iter().any(|x| x.0 .1 == mate) || avail.iter().any(|x| x.0 .1 == mate)
}

// TRLC-LINKS: REQ-TC-661
fn remove_queued(q: &mut Vec<Reverse<(i32, usize)>>, mate: usize) -> bool {
    let Some(pos) = q.iter().position(|x| x.0 .1 == mate) else {
        return false;
    };
    q.remove(pos);
    true
}

// TRLC-LINKS: REQ-TC-661
fn remove_heap(avail: &mut BinaryHeap<Reverse<(i32, usize)>>, mate: usize) -> bool {
    let mut buf = Vec::new();
    let mut found = false;
    while let Some(x) = avail.pop() {
        if x.0 .1 == mate && !found {
            found = true;
        } else {
            buf.push(x);
        }
    }
    avail.extend(buf);
    found
}

// TRLC-LINKS: REQ-TC-661
fn emit_group(mf: &MFunc, ops: &[MI], mut group: Vec<usize>) -> MI {
    group.sort_unstable();
    let parts: Vec<MI> = group.iter().map(|&i| ops[i].clone()).collect();
    match parts.as_slice() {
        [one] => one.clone(),
        _ => MI::Multi(bundle::realize(mf, &parts).unwrap_or(parts)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Addr, Imm};
    use crate::target::with as with_cpu;
    use sharc_isa::target::Cpu;

    fn r(n: u8) -> Reg {
        Reg::R(n)
    }

    fn fmul(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FMul, r(d), r(a), r(b)))
    }

    fn fadd(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FAdd, r(d), r(a), r(b)))
    }

    fn ld(d: u8, off: i32) -> MI {
        MI::Ld(r(d), false, Addr::Off(Reg::I(4), off))
    }

    fn st(s: u8, off: i32) -> MI {
        MI::St(r(s), false, Addr::Off(Reg::I(4), off))
    }

    // TRLC-LINKS: REQ-TC-661
    /// Post-RA SIMD MF pairing Kempe-swaps wrong-bank operands and bundles independent
    /// `FMul` + `FAdd` inside a SIMD region on both ADSP-2146x and ADSP-2156x.
    #[test]
    fn pairs_wrong_bank_simd_mul_and_alu_on_both_cpus() {
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            with_cpu(cpu, || {
                let mut mf = MFunc {
                    name: "f".into(),
                    insts: vec![
                        // Ensure R0..R15 are in allowed_r.
                        MI::Li(r(0), Imm::Num(0)),
                        MI::Li(r(4), Imm::Num(0)),
                        MI::Li(r(8), Imm::Num(0)),
                        MI::Li(r(12), Imm::Num(0)),
                        MI::SimdOn(vec![], 0),
                        // Wrong banks: FMul reads R8, R9 (bank 2); FAdd reads R0, R1 (bank 0).
                        ld(8, 0),
                        ld(9, 2),
                        ld(0, 4),
                        ld(1, 6),
                        fmul(2, 8, 9),
                        fadd(3, 0, 1),
                        fmul(6, 8, 1),
                        fadd(7, 2, 3),
                        st(6, 8),
                        st(7, 10),
                        MI::SimdOff(0),
                        MI::Li(r(0), Imm::Num(0)),
                        MI::Li(r(1), Imm::Num(0)),
                        MI::Li(r(2), Imm::Num(0)),
                        MI::Li(r(3), Imm::Num(0)),
                        MI::Li(r(4), Imm::Num(0)),
                        MI::Li(r(8), Imm::Num(0)),
                        MI::Li(r(9), Imm::Num(0)),
                        MI::Li(r(12), Imm::Num(0)),
                        MI::Ret,
                    ],
                    ..Default::default()
                };
                crate::slotfill::run(&mut mf);
                assert!(
                    count_mf_pairs(&mf.insts) >= 1,
                    "{cpu:?}: expected SIMD MF pair, got {:?}",
                    mf.insts
                );
            });
        }
    }
}
