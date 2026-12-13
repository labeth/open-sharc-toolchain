// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-CFOPT
//! Event guard chains: one test per iteration instead of one per event guard.
//!
//! A Faust loop body tests its rare events (zero crossings, triggers) many times per sample:
//! every event region (`cbr.pN`, [`crate::freq::COLD`]) and every branch whose condition
//! implies an event flag (`cmp.ne (mul flag, x), 0`, [`crate::freq::ColdOps`]) is a guard
//! that the common path passes with a flag test and a not-taken jump. When the flags of a
//! run of guards are all known before the first one, the run is versioned:
//!
//! ```text
//! G: ... ; any = or flags.. ; cbr (any != 0), S(), S'()
//! S:  G's original terminator, the original region below it (every guard tested)
//! S': a copy of the region's hot blocks in which every guard goes straight to its hot side
//! J(.., live-outs): the first block every path through the region reaches
//! ```
//!
//! When `any` is zero every flag is zero, so every guard in the region would have taken its
//! hot side: the copy computes what the original computes. The original runs only when an
//! event happens. The copy holds only the region's hot blocks (at most [`COPY_MAX`]
//! instructions), and a run pays only with at least [`MIN_GUARDS`] guards whose tests cost
//! more than the `or`s of their flags. The event path pays the extra test: decision
//! ADR-TC-IFCONV-EVCHAIN (research asm-ref/trk/GAP2.md row G, G2).

use crate::freq::{self, ColdOps};
use crate::ir::*;
use crate::loopcopy;
use crate::opt::{AddrFacts, Assumed};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// Fewest guards a versioned run must fold.
pub const MIN_GUARDS: usize = 3;
/// Largest copy (instructions of the region's hot blocks).
pub const COPY_MAX: usize = 256;
/// Largest number of flag-dependent head instructions sunk into the versioned region.
const SINK_MAX: usize = 32;
/// Largest number of speculative all-hot instructions cloned into `head` to derive flags.
const DERIVE_MAX: usize = 128;
/// Largest number of hot instructions hoisted across an earlier guard into `head` (keeps
/// separate SIMD filter banks from merging into one oversized block). 128 lets trk's second
/// filter bank join the first, so one merged test covers every band and [`crate::evgate`]
/// gates it (2146x 199.4 -> 193.6, SHARC+ 212.7 -> 209.3 c/s); 64 kept two tests.
const HOIST_MAX: usize = 128;

/// The analyses a search needs: cold blocks, event flags, dominators and defining blocks.
struct Ctx<'a> {
    cold: Vec<bool>,
    ops: ColdOps<'a>,
    idom: Vec<Option<Block>>,
    def_block: BTreeMap<Value, usize>,
}

/// Speculative all-hot-path instructions cloned into `head` to evaluate flags defined inside
/// `hot` before the combined guard.
#[derive(Default)]
struct DerivedPlan {
    /// Ordered `(block, inst_idx)` pairs along the hot spine to clone into `head`.
    slice: Vec<(usize, usize)>,
    /// Hot-edge incoming value for each block parameter inside `hot`.
    hot_param: BTreeMap<Value, Value>,
    /// Values defined in `head` read by `slice` (protected from head-tail sinking).
    head_reads: BTreeSet<Value>,
}

/// A run to version: head `head` (its terminator moves to `S`), join `join`, the region
/// between them (`region`, `hot` without its cold blocks), the guards to fold and the flags.
struct Chain {
    head: usize,
    join: usize,
    region: BTreeSet<usize>,
    hot: BTreeSet<usize>,
    guards: BTreeSet<usize>,
    flags: Vec<Value>,
    derived: DerivedPlan,
}

/// Read/write address lists collected over a region or kept prefix.
#[derive(Default)]
struct MemSets {
    loads: Vec<(Value, Type)>,
    stores: Vec<(Value, Type)>,
}

/// Borrowed view of a `(head, join, region)` subgraph.
struct RegionRef<'a> {
    head: usize,
    join: usize,
    region: &'a BTreeSet<usize>,
}

/// Shared analyses for hoisting guard-independent instructions.
struct HoistCx<'a> {
    cx: &'a Ctx<'a>,
    facts: &'a AddrFacts,
    empty: Assumed,
}

/// Running state while scanning a join block for hoistable instructions.
struct HoistScan<'a> {
    r_mem: &'a MemSets,
    term_only: &'a BTreeSet<Value>,
    hoist: BTreeSet<usize>,
    hoisted_vals: BTreeSet<Value>,
    kept: MemSets,
    barrier: bool,
}

/// Shared context for deriving speculative all-hot-path flags.
struct DeriveCx<'a> {
    cx: &'a Ctx<'a>,
    head: usize,
    sp: &'a [usize],
    hot_seq: &'a [usize],
    pos_of: &'a BTreeMap<usize, usize>,
    hot_param: &'a BTreeMap<Value, Value>,
}

/// Accumulator while walking the backward slice of derived flags.
struct SliceAcc {
    slice: BTreeSet<(usize, usize)>,
    head_reads: BTreeSet<Value>,
    seen: BTreeSet<Value>,
    work: Vec<Value>,
}

/// Collected guards, flags, and derived-flag roots of a candidate chain.
struct GuardScan {
    guards: BTreeSet<usize>,
    flags: Vec<Value>,
    need_derive: Vec<Value>,
}

// ENGMODEL-LINKS: SM-TC-EVCHAIN-RUN
// TRLC-LINKS: REQ-TC-303
/// Versions the guard runs of innermost loops; true if anything changed. `SIR_EVCHAIN=0`
/// turns the pass off (A/B measurements).
pub fn merge_event_guards(f: &mut Function) -> bool {
    if f.attrs.opt_size || std::env::var("SIR_EVCHAIN").is_ok_and(|v| v == "0") {
        return false;
    }
    let mut changed = false;
    for _ in 0..16 {
        if !hoist_one_for_guards(f) {
            break;
        }
        changed = true;
    }
    for _ in 0..8 {
        let Some(c) = find_chain(f) else {
            break;
        };
        apply(f, &c);
        changed = true;
    }
    changed
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Hoists guard-independent hot computations from a later spine block `join` up into the
/// first guard block `head` of an innermost loop when doing so exposes at least one new
/// event-guard flag at `head`.
fn hoist_one_for_guards(f: &mut Function) -> bool {
    let cold = freq::cold_blocks(f);
    if !cold.contains(&true) {
        return false;
    }
    let fq = freq::block_freq(f);
    let cx = Ctx {
        cold,
        ops: ColdOps::new(f, &fq),
        idom: idoms(f),
        def_block: def_blocks(f),
    };
    let hcx = HoistCx {
        cx: &cx,
        facts: &AddrFacts::new(f),
        empty: Assumed::new(),
    };
    let plan = loopcopy::innermost_loops(f)
        .iter()
        .find_map(|l| find_hoist_in_loop(f, &hcx, l));
    let Some((head, join, hoist)) = plan else {
        return false;
    };
    move_insts(f, (head, join), &hoist);
    true
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Searches innermost loop `l` for a `(head, join, inst_indices)` hoist opportunity,
/// preferring the nearest preceding spine guard `head` before `join` so hoisted values do
/// not stretch live ranges across unrelated earlier filter blocks.
fn find_hoist_in_loop(
    f: &Function,
    hcx: &HoistCx,
    l: &loopcopy::Loop,
) -> Option<(usize, usize, BTreeSet<usize>)> {
    let sp = spine(f, hcx.cx, l)?;
    (1..sp.len()).find_map(|b| find_hoist_for_join(f, hcx, (&sp, b, &l.body)))
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Searches preceding spine guards before `sp[b]` for a hoist into `head`.
fn find_hoist_for_join(
    f: &Function,
    hcx: &HoistCx,
    (sp, b, body): (&[usize], usize, &BTreeSet<usize>),
) -> Option<(usize, usize, BTreeSet<usize>)> {
    let join = sp[b];
    for &head in sp[..b].iter().rev() {
        if let Some(hoist) = try_hoist_pair(f, hcx, (head, join, &sp[b..], body)) {
            return Some((head, join, hoist));
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Validates `(head, join)` and returns hoistable instruction indices if hoisting exposes a
/// new guard flag at `head`.
fn try_hoist_pair(
    f: &Function,
    hcx: &HoistCx,
    (head, join, tail_spine, body): (usize, usize, &[usize], &BTreeSet<usize>),
) -> Option<BTreeSet<usize>> {
    guard_flag(f, hcx.cx, head)?;
    let future = future_unknown_flags(f, hcx.cx, (head, tail_spine));
    if future.is_empty() {
        return None;
    }
    let region = region_between(f, head, join);
    let reg = RegionRef {
        head,
        join,
        region: &region,
    };
    if !valid_hoist_region(f, &reg, body) {
        return None;
    }
    pick_hoist_insts(f, hcx, (&reg, &future))
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Guard flags on `tail_spine` that are not yet known at `head`.
fn future_unknown_flags(
    f: &Function,
    cx: &Ctx,
    (head, tail_spine): (usize, &[usize]),
) -> Vec<Value> {
    let mut out = Vec::new();
    for y in tail_spine.iter().filter_map(|&b| guard_flag(f, cx, b)) {
        if !known_at(cx, y, head) && !out.contains(&y) {
            out.push(y);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Verifies `reg` is single-exit to `reg.join`, acyclic, inside `body`, and free of
/// calls/volatiles/stateful intrinsics.
fn valid_hoist_region(f: &Function, reg: &RegionRef, body: &BTreeSet<usize>) -> bool {
    if !reg.region.is_subset(body) || !all_targets_in(f, reg) {
        return false;
    }
    let clean = reg
        .region
        .iter()
        .all(|&b| f.blocks[b].insts.iter().all(|i| !is_barrier_inst(i)));
    clean && region_acyclic(f, reg)
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Whether every block in `{reg.head} ∪ reg.region` has at least one successor and every
/// successor lies in `reg.region ∪ {reg.join}`.
fn all_targets_in(f: &Function, reg: &RegionRef) -> bool {
    std::iter::once(reg.head)
        .chain(reg.region.iter().copied())
        .all(|b| {
            let ts = f.blocks[b].term.targets();
            !ts.is_empty()
                && ts.iter().all(|t| {
                    let x = t.block.0 as usize;
                    x == reg.join || reg.region.contains(&x)
                })
        })
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Whether the subgraph induced by `reg.region` reachable from `reg.head` has no cycles.
fn region_acyclic(f: &Function, reg: &RegionRef) -> bool {
    let mut state: BTreeMap<usize, u8> = BTreeMap::new();
    for t in f.blocks[reg.head].term.targets() {
        let s = t.block.0 as usize;
        let in_reg = s != reg.join && reg.region.contains(&s);
        if in_reg && !dfs_acyclic(f, reg, (s, &mut state)) {
            return false;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Iterative 3-color cycle check over `reg.region`.
fn dfs_acyclic(
    f: &Function,
    reg: &RegionRef,
    (start, state): (usize, &mut BTreeMap<usize, u8>),
) -> bool {
    let mut stack = vec![(start, 0usize)];
    while !stack.is_empty() {
        if !dfs_step(f, reg, (&mut stack, state)) {
            return false;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Advances one edge of the iterative cycle DFS; returns `false` on a back-edge.
fn dfs_step(
    f: &Function,
    reg: &RegionRef,
    (stack, state): (&mut Vec<(usize, usize)>, &mut BTreeMap<usize, u8>),
) -> bool {
    let Some((cur, idx)) = stack.last_mut() else {
        return true;
    };
    let b = *cur;
    if *idx == 0 {
        if state.get(&b) == Some(&2) {
            stack.pop();
            return true;
        }
        state.insert(b, 1);
    }
    let ts = f.blocks[b].term.targets();
    if *idx >= ts.len() {
        state.insert(b, 2);
        stack.pop();
        return true;
    }
    let next = ts[*idx].block.0 as usize;
    *idx += 1;
    dfs_visit_edge(reg, next, (stack, state))
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Checks target `next` during DFS: rejects a grey node, pushes an unvisited region node.
fn dfs_visit_edge(
    reg: &RegionRef,
    next: usize,
    (stack, state): (&mut Vec<(usize, usize)>, &mut BTreeMap<usize, u8>),
) -> bool {
    if next == reg.join || !reg.region.contains(&next) {
        return true;
    }
    match state.get(&next).copied().unwrap_or(0) {
        1 => false,
        0 => {
            stack.push((next, 0));
            true
        }
        _ => true,
    }
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Picks the hoistable instruction indices of `reg.join` that can legally move to `reg.head`,
/// returning `Some` only if at least one flag in `future` becomes defined in `reg.head`.
fn pick_hoist_insts(
    f: &Function,
    hcx: &HoistCx,
    (reg, future): (&RegionRef, &[Value]),
) -> Option<BTreeSet<usize>> {
    let r_mem = collect_region_mem(f, reg.region);
    let term_only = join_term_only_vals(f, reg.join);
    let mut st = HoistScan {
        r_mem: &r_mem,
        term_only: &term_only,
        hoist: BTreeSet::new(),
        hoisted_vals: BTreeSet::new(),
        kept: MemSets::default(),
        barrier: false,
    };
    for (k, inst) in f.blocks[reg.join].insts.iter().enumerate() {
        scan_hoist_inst(f, (hcx, reg.head), (k, inst, &mut st));
    }
    let useful = future.iter().any(|y| st.hoisted_vals.contains(y));
    (useful && st.hoist.len() <= HOIST_MAX).then_some(st.hoist)
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Classifies one instruction in `join` as hoisted or kept in `st`.
fn scan_hoist_inst(
    f: &Function,
    (hcx, head): (&HoistCx, usize),
    (k, inst, st): (usize, &Inst, &mut HoistScan),
) {
    if can_hoist_inst(f, hcx, (head, st, inst)) {
        st.hoist.insert(k);
        st.hoisted_vals.extend(inst.result);
    } else {
        st.barrier |= is_barrier_inst(inst);
        record_mem(f, inst, &mut st.kept);
    }
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Single-instruction legality check for hoisting from `join` to `head`.
fn can_hoist_inst(
    f: &Function,
    hcx: &HoistCx,
    (head, st, inst): (usize, &HoistScan, &Inst),
) -> bool {
    if is_barrier_inst(inst) || may_trap(inst) {
        return false;
    }
    if inst.result.is_some_and(|r| st.term_only.contains(&r)) {
        return false;
    }
    let ops_ok = inst
        .args
        .iter()
        .all(|a| known_at(hcx.cx, *a, head) || st.hoisted_vals.contains(a));
    ops_ok && hoist_mem_ok(f, hcx, (st, inst))
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Memory legality check for hoisting `inst` past `st.r_mem` and `st.kept`.
fn hoist_mem_ok(f: &Function, hcx: &HoistCx, (st, inst): (&HoistScan, &Inst)) -> bool {
    match inst.op {
        Opcode::Load => hoist_load_ok(hcx, st, inst),
        Opcode::Store => hoist_store_ok(f, hcx, (st, inst)),
        _ => mem_effect(inst) == 0,
    }
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Whether non-volatile `Load` `inst` is disjoint from all stores in `st.r_mem` and `st.kept`.
fn hoist_load_ok(hcx: &HoistCx, st: &HoistScan, inst: &Inst) -> bool {
    let Some(ty) = inst.ty else { return false };
    let acc = (inst.args[0], ty);
    let r_ok = disjoint_all(hcx, acc, &st.r_mem.stores);
    let k_ok = disjoint_all(hcx, acc, &st.kept.stores);
    !st.barrier && r_ok && k_ok
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Whether non-volatile `Store` `inst` is disjoint from all loads/stores in `st.r_mem` and
/// `st.kept`.
fn hoist_store_ok(f: &Function, hcx: &HoistCx, (st, inst): (&HoistScan, &Inst)) -> bool {
    let acc = (inst.args[0], f.ty(inst.args[1]));
    let r_ok = disjoint_all(hcx, acc, &st.r_mem.loads) && disjoint_all(hcx, acc, &st.r_mem.stores);
    let k_ok = disjoint_all(hcx, acc, &st.kept.loads) && disjoint_all(hcx, acc, &st.kept.stores);
    !st.barrier && r_ok && k_ok
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Values defined in `join` by a compare or constant whose only use is `join`'s terminator.
fn join_term_only_vals(f: &Function, join: usize) -> BTreeSet<Value> {
    let uses = value_use_counts(f);
    let tuses = f.blocks[join].term.uses();
    let mut out = BTreeSet::new();
    for i in &f.blocks[join].insts {
        let Some(r) = i.result else { continue };
        let keep_local = matches!(i.op, Opcode::Cmp | Opcode::Const);
        if keep_local && uses.get(&r) == Some(&1) && tuses.contains(&r) {
            out.insert(r);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Collects all load and store `(addr, ty)` pairs inside `region`.
fn collect_region_mem(f: &Function, region: &BTreeSet<usize>) -> MemSets {
    let mut m = MemSets::default();
    for &b in region {
        for i in &f.blocks[b].insts {
            record_mem(f, i, &mut m);
        }
    }
    m
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Appends `inst`'s load or store `(addr, ty)` to `m`.
fn record_mem(f: &Function, inst: &Inst, m: &mut MemSets) {
    match inst.op {
        Opcode::Load => {
            if let Some(ty) = inst.ty {
                m.loads.push((inst.args[0], ty));
            }
        }
        Opcode::Store => m.stores.push((inst.args[0], f.ty(inst.args[1]))),
        _ => {}
    }
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Whether `(addr, ty)` is provably disjoint from every access in `list`.
fn disjoint_all(hcx: &HoistCx, acc: (Value, Type), list: &[(Value, Type)]) -> bool {
    list.iter()
        .all(|&other| hcx.facts.disjoint((&hcx.empty, 0), acc, other))
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Whether `inst` is a call, intrinsic, volatile access, stack or circular-buffer op.
fn is_barrier_inst(i: &Inst) -> bool {
    i.flags.vol
        || matches!(
            i.op,
            Opcode::Call
                | Opcode::CallInd
                | Opcode::Intrin
                | Opcode::Stack
                | Opcode::CircNew
                | Opcode::CircAdd
                | Opcode::CircPtr
        )
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Whether `inst` can trap (integer division or remainder).
fn may_trap(i: &Inst) -> bool {
    matches!(i.op, Opcode::Div | Opcode::Rem) && i.ty.is_some_and(|t| t.is_int())
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Moves instructions at indices `hoist` from `join` to the end of `head`, preserving order.
fn move_insts(f: &mut Function, (head, join): (usize, usize), hoist: &BTreeSet<usize>) {
    let old = std::mem::take(&mut f.blocks[join].insts);
    let mut keep = Vec::with_capacity(old.len().saturating_sub(hoist.len()));
    let mut moved = Vec::with_capacity(hoist.len());
    for (k, inst) in old.into_iter().enumerate() {
        if hoist.contains(&k) {
            moved.push(inst);
        } else {
            keep.push(inst);
        }
    }
    f.blocks[join].insts = keep;
    f.blocks[head].insts.extend(moved);
}

// TRLC-LINKS: REQ-TC-303
/// The best run of some innermost loop of `f`, if one pays.
fn find_chain(f: &Function) -> Option<Chain> {
    let cold = freq::cold_blocks(f);
    if !cold.contains(&true) {
        return None;
    }
    let fq = freq::block_freq(f);
    let cx = Ctx {
        cold,
        ops: ColdOps::new(f, &fq),
        idom: idoms(f),
        def_block: def_blocks(f),
    };
    loopcopy::innermost_loops(f)
        .iter()
        .find_map(|l| best_chain(f, &cx, l))
}

// TRLC-LINKS: REQ-TC-303
/// The block defining each value (parameters included).
fn def_blocks(f: &Function) -> BTreeMap<Value, usize> {
    let mut m = BTreeMap::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        let results = b.insts.iter().filter_map(|i| i.result);
        for v in b.params.iter().copied().chain(results) {
            m.insert(v, bi);
        }
    }
    m
}

// TRLC-LINKS: REQ-TC-303
/// The blocks of loop `l` that run on every iteration (those dominating its one latch), in
/// dominator order, without the header.
fn spine(f: &Function, cx: &Ctx, l: &loopcopy::Loop) -> Option<Vec<usize>> {
    let to_header = |b: &usize| {
        let ts = f.blocks[*b].term.targets();
        ts.iter().any(|t| t.block.0 as usize == l.header)
    };
    let latches: Vec<usize> = l.body.iter().copied().filter(to_header).collect();
    let [latch] = latches[..] else {
        return None;
    };
    let dom = |a: usize, b: usize| dominates(&cx.idom, Block(a as u32), Block(b as u32));
    let on: Vec<usize> = l
        .body
        .iter()
        .copied()
        .filter(|b| *b != l.header && dom(*b, latch))
        .collect();
    let mut sp = on.clone();
    sp.sort_by_key(|b| on.iter().filter(|a| dom(**a, *b)).count());
    Some(sp)
}

// TRLC-LINKS: REQ-TC-303
/// The flag value of guard block `b` (`cbr c, Cold, Hot` with `c` true only when the flag is
/// non-zero), if `b` is one.
fn guard_flag(f: &Function, cx: &Ctx, b: usize) -> Option<Value> {
    let Term::CondBr(c, t, x) = &f.blocks[b].term else {
        return None;
    };
    let (tb, xb) = (t.block.0 as usize, x.block.0 as usize);
    let event = cx.cold[tb] && !cx.cold[xb];
    let hot_split = tb != xb && !cx.cold[b];
    if event && hot_split {
        cx.ops.implying(f, *c)
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-303
/// The run of loop `l` that folds the most guards, if one pays.
fn best_chain(f: &Function, cx: &Ctx, l: &loopcopy::Loop) -> Option<Chain> {
    let sp = spine(f, cx, l)?;
    (0..sp.len())
        .filter_map(|a| chain_from(f, cx, (&sp, a, &l.body)))
        .filter(|c| pays(f, c))
        .max_by_key(|c| c.guards.len())
}

// TRLC-LINKS: REQ-TC-303
/// The longest valid run starting at spine block `sp[a]` (a guard): the join moves down the
/// spine while the region stays valid ([`chain_to`]) and inside the loop body `body`.
fn chain_from(
    f: &Function,
    cx: &Ctx,
    (sp, a, body): (&[usize], usize, &BTreeSet<usize>),
) -> Option<Chain> {
    guard_flag(f, cx, sp[a])?;
    let mut best = None;
    for &join in &sp[a + 1..] {
        match chain_to(f, cx, (sp[a], join, sp)) {
            Some(c) if c.region.is_subset(body) => best = Some(c),
            _ => break,
        }
    }
    best
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// The run from `head` to `join`, if valid: every guard in its hot blocks has a flag known at
/// the end of `head` (or derivable along the all-hot path), every edge into a cold block is
/// such a guard's, and every flag is an integer of the first flag's type.
fn chain_to(f: &Function, cx: &Ctx, (head, join, sp): (usize, usize, &[usize])) -> Option<Chain> {
    let region = region_between(f, head, join);
    let hot: BTreeSet<usize> = region.iter().copied().filter(|b| !cx.cold[*b]).collect();
    let scan = scan_chain_guards(f, cx, (head, &hot))?;
    if !flags_uniform_int(f, &scan.flags) {
        return None;
    }
    let reg = RegionRef {
        head,
        join,
        region: &region,
    };
    let derived = if scan.need_derive.is_empty() {
        DerivedPlan::default()
    } else {
        build_derived_plan(f, cx, (&reg, &hot, sp, &scan.need_derive))?
    };
    let c = Chain {
        head,
        join,
        region,
        hot,
        guards: scan.guards,
        flags: scan.flags,
        derived,
    };
    live_outs_hot(f, &c).then_some(c)
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Collects all guards, flags, and hot-defined flags in `{head} ∪ hot`, failing if any block
/// enters a cold block without a recognised guard flag.
fn scan_chain_guards(
    f: &Function,
    cx: &Ctx,
    (head, hot): (usize, &BTreeSet<usize>),
) -> Option<GuardScan> {
    let mut scan = GuardScan {
        guards: BTreeSet::new(),
        flags: Vec::new(),
        need_derive: Vec::new(),
    };
    for b in std::iter::once(head).chain(hot.iter().copied()) {
        record_guard_block(f, cx, (b, head, &mut scan))?;
    }
    (!scan.flags.is_empty()).then_some(scan)
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Inspects hot block `b` and records its guard flag into `scan`.
fn record_guard_block(
    f: &Function,
    cx: &Ctx,
    (b, head, scan): (usize, usize, &mut GuardScan),
) -> Option<()> {
    let Some(y) = guard_flag(f, cx, b) else {
        return (!enters_cold(f, cx, b)).then_some(());
    };
    scan.guards.insert(b);
    if !scan.flags.contains(&y) {
        scan.flags.push(y);
    }
    if !known_at(cx, y, head) && !scan.need_derive.contains(&y) {
        scan.need_derive.push(y);
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-303
/// Whether every flag in `flags` has the same integer type.
fn flags_uniform_int(f: &Function, flags: &[Value]) -> bool {
    let ty = f.ty(flags[0]);
    ty.is_int() && flags.iter().all(|v| f.ty(*v) == ty)
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Builds a speculative all-hot-path slice in `head` for guard flags defined inside `hot`.
/// Sound because when every earlier flag is zero, no cold block executes and the hot slice
/// computes the exact same bit pattern as the region; when any earlier flag is non-zero, the
/// OR is already non-zero and execution takes the original unmodified region `S`.
fn build_derived_plan(
    f: &Function,
    cx: &Ctx,
    (reg, hot, sp, need_derive): (&RegionRef, &BTreeSet<usize>, &[usize], &[Value]),
) -> Option<DerivedPlan> {
    if !all_targets_in(f, reg) || !region_acyclic(f, reg) {
        return None;
    }
    let clean = reg
        .region
        .iter()
        .all(|&b| f.blocks[b].insts.iter().all(|i| !is_barrier_inst(i)));
    if !clean {
        return None;
    }
    let (hot_seq, hot_param) = walk_hot_path(f, cx, (reg.head, reg.join, hot))?;
    let pos_of: BTreeMap<usize, usize> = hot_seq.iter().enumerate().map(|(p, &b)| (b, p)).collect();
    let dcx = DeriveCx {
        cx,
        head: reg.head,
        sp,
        hot_seq: &hot_seq,
        pos_of: &pos_of,
        hot_param: &hot_param,
    };
    let acc = collect_derived_slice(f, &dcx, need_derive)?;
    let slice = acc
        .slice
        .into_iter()
        .map(|(p, idx)| (hot_seq[p], idx))
        .collect();
    Some(DerivedPlan {
        slice,
        hot_param,
        head_reads: acc.head_reads,
    })
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Walks the unique all-hot spine from `head` through every block of `hot` to `join`,
/// recording the hot-edge argument for every block parameter in `hot`.
fn walk_hot_path(
    f: &Function,
    cx: &Ctx,
    (head, join, hot): (usize, usize, &BTreeSet<usize>),
) -> Option<(Vec<usize>, BTreeMap<Value, Value>)> {
    let mut seq = vec![head];
    let mut hot_param = BTreeMap::new();
    let mut cur = head;
    for _ in 0..=hot.len() {
        let tgt = hot_successor(f, cx, cur)?;
        let next = tgt.block.0 as usize;
        if next == join {
            return (seq.len() == hot.len() + 1).then_some((seq, hot_param));
        }
        if !hot.contains(&next) || seq.contains(&next) {
            return None;
        }
        record_hot_params(&f.blocks[next], tgt, &mut hot_param);
        seq.push(next);
        cur = next;
    }
    None
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Records incoming argument mappings from `tgt` into `hot_param` for `next_blk`.
fn record_hot_params(next_blk: &BlockData, tgt: &Target, hot_param: &mut BTreeMap<Value, Value>) {
    for (k, &arg) in tgt.args.iter().enumerate() {
        hot_param.insert(next_blk.params[k], arg);
    }
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// The unique hot-side successor target of `b` (false edge for a guard, plain target for
/// `Br`).
fn hot_successor<'a>(f: &'a Function, cx: &Ctx, b: usize) -> Option<&'a Target> {
    if guard_flag(f, cx, b).is_some() {
        if let Term::CondBr(_, _, x) = &f.blocks[b].term {
            return Some(x);
        }
    }
    if let Term::Br(t) = &f.blocks[b].term {
        return Some(t);
    }
    None
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Computes the backward dependency slice of `need_derive` inside `dcx.hot_seq[1..]`.
fn collect_derived_slice(f: &Function, dcx: &DeriveCx, need_derive: &[Value]) -> Option<SliceAcc> {
    let mut acc = SliceAcc {
        slice: BTreeSet::new(),
        head_reads: BTreeSet::new(),
        seen: BTreeSet::new(),
        work: need_derive.to_vec(),
    };
    while let Some(v) = acc.work.pop() {
        if acc.seen.insert(v) {
            visit_derived_val(f, dcx, (v, &mut acc))?;
        }
    }
    Some(acc)
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Processes one value `v` in the backward slice of derived hot flags.
fn visit_derived_val(f: &Function, dcx: &DeriveCx, (v, acc): (Value, &mut SliceAcc)) -> Option<()> {
    if known_at(dcx.cx, v, dcx.head) {
        if dcx.cx.def_block.get(&v) == Some(&dcx.head) {
            acc.head_reads.insert(v);
        }
        return Some(());
    }
    if let Some(&arg) = dcx.hot_param.get(&v) {
        acc.work.push(arg);
        return Some(());
    }
    add_derived_inst(f, dcx, (v, acc))
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Validates and adds the defining instruction of `v` inside `dcx.hot_seq[1..]` to `acc`.
fn add_derived_inst(f: &Function, dcx: &DeriveCx, (v, acc): (Value, &mut SliceAcc)) -> Option<()> {
    let blk = *dcx.cx.def_block.get(&v)?;
    let &pos = dcx.pos_of.get(&blk)?;
    if pos == 0 {
        return None;
    }
    let idx = f.blocks[blk]
        .insts
        .iter()
        .position(|i| i.result == Some(v))?;
    let inst = &f.blocks[blk].insts[idx];
    if !derived_inst_legal(f, dcx, (blk, pos, idx, inst)) {
        return None;
    }
    acc.slice.insert((pos, idx));
    if acc.slice.len() > DERIVE_MAX {
        return None;
    }
    acc.work.extend(inst.args.iter().copied());
    Some(())
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Legality check for a speculative hot-path flag instruction: pure non-trapping op, or a
/// non-volatile load from a `head`-dominating address in a spine block with no prior hot
/// store on `hot_seq[1..]`.
fn derived_inst_legal(
    f: &Function,
    dcx: &DeriveCx,
    (blk, pos, idx, inst): (usize, usize, usize, &Inst),
) -> bool {
    if is_barrier_inst(inst) || may_trap(inst) {
        return false;
    }
    if inst.op == Opcode::Load {
        return dcx.sp.contains(&blk)
            && known_at(dcx.cx, inst.args[0], dcx.head)
            && !hot_store_before(f, dcx.hot_seq, (pos, idx));
    }
    mem_effect(inst) == 0
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Whether any store appears in `hot_seq[1..pos]` or in `hot_seq[pos].insts[..idx]`.
fn hot_store_before(f: &Function, hot_seq: &[usize], (pos, idx): (usize, usize)) -> bool {
    let earlier = hot_seq[1..pos]
        .iter()
        .any(|&b| f.blocks[b].insts.iter().any(|i| i.op == Opcode::Store));
    let same = f.blocks[hot_seq[pos]].insts[..idx]
        .iter()
        .any(|i| i.op == Opcode::Store);
    earlier || same
}

// TRLC-LINKS: REQ-TC-303
/// Flag `y` is defined in a block dominating `head` (or in `head`).
fn known_at(cx: &Ctx, y: Value, head: usize) -> bool {
    cx.def_block
        .get(&y)
        .is_some_and(|d| dominates(&cx.idom, Block(*d as u32), Block(head as u32)))
}

// TRLC-LINKS: REQ-TC-303
/// Block `b` branches to a cold block.
fn enters_cold(f: &Function, cx: &Ctx, b: usize) -> bool {
    let ts = f.blocks[b].term.targets();
    ts.iter().any(|t| cx.cold[t.block.0 as usize])
}

// TRLC-LINKS: REQ-TC-303
/// The blocks reachable from `head`'s successors without passing `join` (or `head`).
fn region_between(f: &Function, head: usize, join: usize) -> BTreeSet<usize> {
    let mut seen = BTreeSet::new();
    let mut work: Vec<usize> = vec![head];
    while let Some(b) = work.pop() {
        let ts = f.blocks[b].term.targets();
        let next = ts.iter().map(|t| t.block.0 as usize);
        let fresh: Vec<usize> = next
            .filter(|x| *x != join && *x != head && seen.insert(*x))
            .collect();
        work.extend(fresh);
    }
    seen
}

// TRLC-LINKS: REQ-TC-303
/// Every value the region defines and code outside it reads comes from a hot block (the copy
/// then has it too).
fn live_outs_hot(f: &Function, c: &Chain) -> bool {
    live_outs(f, &c.region)
        .iter()
        .all(|(_, b)| c.hot.contains(b))
}

// TRLC-LINKS: REQ-TC-303
/// The values defined in `region` and read outside it, with their defining blocks, in a
/// stable order.
fn live_outs(f: &Function, region: &BTreeSet<usize>) -> Vec<(Value, usize)> {
    let defs: BTreeMap<Value, usize> = def_blocks(f)
        .into_iter()
        .filter(|(_, b)| region.contains(b))
        .collect();
    let outside = (0..f.blocks.len()).filter(|b| !region.contains(b));
    let used = outside.flat_map(|b| loopcopy::uses_of_block(&f.blocks[b]));
    let mut out: Vec<(Value, usize)> = Vec::new();
    for u in used {
        let fresh = !out.iter().any(|(v, _)| *v == u);
        if let (Some(&d), true) = (defs.get(&u), fresh) {
            out.push((u, d));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-303
/// Enough guards, a test cheaper than theirs, and a copy within [`COPY_MAX`].
fn pays(f: &Function, c: &Chain) -> bool {
    let size: usize = c.hot.iter().map(|b| f.blocks[*b].insts.len()).sum();
    let saved = GUARD_CYCLES * c.guards.len();
    // `or`s, the compare and the test with its flag stall.
    let test = c.flags.len() + 3;
    c.guards.len() >= MIN_GUARDS && saved > test && size <= COPY_MAX
}

/// Cycles a folded guard saves on the common path: its flag test and not-taken jump with its
/// flag stall (PGR 4-115).
const GUARD_CYCLES: usize = 3;

// ENGMODEL-LINKS: STATE-EVC-HEAD, STATE-EVC-ORIGINAL, TR-EVC-NO-EVENT, TR-EVC-EVENT, TR-EVC-GUARD, EVT-SM-EVC-FLAGS-CLEAR, EVT-SM-EVC-FLAG-SET, EVT-SM-EVC-GUARD-TESTED
// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Versions the run: `S` takes the head's terminator (and flag-dependent tail instructions),
/// `S'` and the copies take the hot region with folded guards and zeroed flags, the join gets
/// the live-outs, and the head tests the flags.
fn apply(f: &mut Function, c: &Chain) {
    let s = f.add_block().0 as usize;
    let hb = &mut f.blocks[c.head];
    let term = std::mem::replace(&mut hb.term, Term::Unreachable);
    let prob = hb.prob.take();
    f.blocks[s].term = term;
    f.blocks[s].prob = prob;
    sink_head_flag_uses(f, c, s);
    let mut hot = c.hot.clone();
    hot.insert(s);
    let mut region = c.region.clone();
    region.insert(s);
    let outs = live_outs(f, &region);
    let mut guards = c.guards.clone();
    guards.remove(&c.head);
    guards.insert(s);
    let cp = copy_hot(f, (&hot, &guards), (c.join, &c.flags, s));
    join_live_outs(f, (&region, &cp), (c.join, &outs));
    let test_vals = emit_derived_flags(f, c);
    let mark_cold = !c.derived.slice.is_empty();
    test_flags(f, (c.head, mark_cold), (&test_vals, s, cp.blocks[&s]));
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Materialises any speculative all-hot-path flag slice at the end of `c.head` and returns
/// the flag values to OR in [`test_flags`].
fn emit_derived_flags(f: &mut Function, c: &Chain) -> Vec<Value> {
    if c.derived.slice.is_empty() {
        return c.flags.clone();
    }
    let mut val_map: BTreeMap<Value, Value> = BTreeMap::new();
    let mut cloned = Vec::with_capacity(c.derived.slice.len());
    for &(blk, idx) in &c.derived.slice {
        let mut ni = f.blocks[blk].insts[idx].clone();
        for a in &mut ni.args {
            *a = resolve_derived_arg(*a, &c.derived.hot_param, &val_map);
        }
        if let Some(old_r) = ni.result {
            let new_r = f.new_value(f.ty(old_r));
            val_map.insert(old_r, new_r);
            ni.result = Some(new_r);
        }
        cloned.push(ni);
    }
    f.blocks[c.head].insts.extend(cloned);
    c.flags
        .iter()
        .map(|&fl| resolve_derived_arg(fl, &c.derived.hot_param, &val_map))
        .collect()
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Resolves operand `v` through `hot_param` forwarding chains and cloned slice definitions.
fn resolve_derived_arg(
    mut v: Value,
    hot_param: &BTreeMap<Value, Value>,
    val_map: &BTreeMap<Value, Value>,
) -> Value {
    for _ in 0..64 {
        if let Some(&mapped) = val_map.get(&v) {
            return mapped;
        }
        if let Some(&arg) = hot_param.get(&v) {
            v = arg;
            continue;
        }
        break;
    }
    v
}

// TRLC-LINKS: REQ-TC-612
/// Moves flag-dependent tail instructions (and cold-only pure instructions) from `c.head` to
/// the start of `s` so the hot copy `S'` folds them under `flag == 0`.
fn sink_head_flag_uses(f: &mut Function, c: &Chain, s: usize) {
    let moved = pick_head_tail(f, c);
    if moved.is_empty() {
        return;
    }
    let old = std::mem::take(&mut f.blocks[c.head].insts);
    let (mut keep, mut sunk) = (
        Vec::with_capacity(old.len()),
        Vec::with_capacity(moved.len()),
    );
    for (k, i) in old.into_iter().enumerate() {
        if moved.contains(&k) {
            sunk.push(i);
        } else {
            keep.push(i);
        }
    }
    f.blocks[c.head].insts = keep;
    f.blocks[s].insts = sunk;
}

// TRLC-LINKS: REQ-TC-612
/// Selects a legal subset of pure instructions after the last flag definition in `c.head`
/// that depend on `c.flags` (or are cold-only) and can move into `S`/`S'`.
fn pick_head_tail(f: &Function, c: &Chain) -> BTreeSet<usize> {
    let insts = &f.blocks[c.head].insts;
    let start = insts
        .iter()
        .rposition(|i| i.result.is_some_and(|r| c.flags.contains(&r)))
        .map_or(0, |p| p + 1);
    let uses = value_use_counts(f);
    let mut moved = seed_tail(f, c, start);
    if moved.is_empty() {
        return BTreeSet::new();
    }
    close_tail_forward(insts, start, &mut moved);
    pull_single_use_cmps(insts, &uses, &mut moved);
    if moved.len() > SINK_MAX || !tail_legal(f, (c, insts), &moved) {
        return BTreeSet::new();
    }
    moved
}

// TRLC-LINKS: REQ-TC-612
/// Seeds `moved` with instructions in `head[start..]` that simplify when `c.flags == 0`, or
/// pure instructions used only in cold blocks or `head`'s moved terminator.
fn seed_tail(f: &Function, c: &Chain, start: usize) -> BTreeSet<usize> {
    let insts = &f.blocks[c.head].insts;
    let mut moved = BTreeSet::new();
    for (k, i) in insts.iter().enumerate().skip(start) {
        let flag_fold = i.args.iter().any(|a| c.flags.contains(a)) && simplifies_at_zero(i.op);
        let cold_pure = mem_effect(i) == 0 && i.result.is_some_and(|r| cold_only_use(f, c, r));
        if flag_fold || cold_pure {
            moved.insert(k);
        }
    }
    moved
}

// TRLC-LINKS: REQ-TC-612
/// Closes `moved` forward within `insts[start..]` so no staying instruction reads a moved def.
fn close_tail_forward(insts: &[Inst], start: usize, moved: &mut BTreeSet<usize>) {
    let mut defs: BTreeSet<Value> = moved.iter().filter_map(|&k| insts[k].result).collect();
    for (k, i) in insts.iter().enumerate().skip(start) {
        if !moved.contains(&k) && i.args.iter().any(|a| defs.contains(a)) {
            moved.insert(k);
            defs.extend(i.result);
        }
    }
}

// TRLC-LINKS: REQ-TC-612
/// Pulls single-use `cmp` producers of moved `select`s into `moved` so `isel` keeps them
/// deferred in the same block.
fn pull_single_use_cmps(
    insts: &[Inst],
    uses: &BTreeMap<Value, usize>,
    moved: &mut BTreeSet<usize>,
) {
    let mut extra = Vec::new();
    for &k in moved.iter() {
        if insts[k].op != Opcode::Select {
            continue;
        }
        let cond = insts[k].args[0];
        if uses.get(&cond) != Some(&1) {
            continue;
        }
        if let Some(ck) = insts
            .iter()
            .position(|i| i.result == Some(cond) && i.op == Opcode::Cmp)
        {
            extra.push(ck);
        }
    }
    moved.extend(extra);
}

// TRLC-LINKS: REQ-TC-612
/// Checks that every moved instruction is pure (no memory ops, avoiding live-range stretching
/// across stores) and does not turn an `i1` guard condition used outside `c.region` into a
/// block parameter at `c.join`.
fn tail_legal(f: &Function, (c, insts): (&Chain, &[Inst]), moved: &BTreeSet<usize>) -> bool {
    moved.iter().all(|&k| inst_tail_legal(f, c, &insts[k]))
}

// TRLC-LINKS: REQ-TC-612
/// Single-instruction legality check for head tail sinking.
fn inst_tail_legal(f: &Function, c: &Chain, i: &Inst) -> bool {
    let blocked = matches!(
        i.op,
        Opcode::Call
            | Opcode::CallInd
            | Opcode::Intrin
            | Opcode::Stack
            | Opcode::CircNew
            | Opcode::CircAdd
            | Opcode::CircPtr
    );
    if mem_effect(i) != 0 || i.flags.vol || blocked {
        return false;
    }
    let escaping_i1 =
        i.ty == Some(Type::I1) && i.result.is_some_and(|r| used_outside_region(f, c, r));
    let needed_by_derived = i.result.is_some_and(|r| c.derived.head_reads.contains(&r));
    !escaping_i1 && !needed_by_derived
}

// TRLC-LINKS: REQ-TC-612
/// Whether value `v` is used in any block outside `c.head`, `c.region`, and `S`.
fn used_outside_region(f: &Function, c: &Chain, v: Value) -> bool {
    let s = f.blocks.len() - 1;
    for (bi, b) in f.blocks.iter().enumerate() {
        if bi == c.head || bi == s || c.region.contains(&bi) {
            continue;
        }
        if b.insts.iter().any(|i| i.args.contains(&v)) || b.term.uses().contains(&v) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-612
/// 0 for pure ops, 1 for plain loads, 2 for stores or other side effects.
fn mem_effect(i: &Inst) -> u8 {
    match i.op {
        Opcode::Load if !i.flags.vol => 1,
        Opcode::Load => 2,
        o if o.has_side_effects() => 2,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-612
/// Whether `op` simplifies when an operand becomes zero.
fn simplifies_at_zero(op: Opcode) -> bool {
    matches!(
        op,
        Opcode::Sub
            | Opcode::Add
            | Opcode::Mul
            | Opcode::And
            | Opcode::Or
            | Opcode::Xor
            | Opcode::Cmp
            | Opcode::Conv
    )
}

// TRLC-LINKS: REQ-TC-612
/// Whether every use of `v` lies in `c.region \ c.hot` (cold blocks) or in `S` (the moved
/// terminator of `c.head`).
fn cold_only_use(f: &Function, c: &Chain, v: Value) -> bool {
    let mut any = false;
    for (bi, b) in f.blocks.iter().enumerate() {
        let used = b.insts.iter().any(|i| i.args.contains(&v)) || b.term.uses().contains(&v);
        if !used {
            continue;
        }
        any = true;
        let is_cold = c.region.contains(&bi) && !c.hot.contains(&bi);
        let is_s_term = bi == f.blocks.len() - 1;
        if !(is_cold || is_s_term) {
            return false;
        }
    }
    any
}

// TRLC-LINKS: REQ-TC-612
/// Total use counts of values across `f`.
fn value_use_counts(f: &Function) -> BTreeMap<Value, usize> {
    let mut m = BTreeMap::new();
    for b in &f.blocks {
        let inst_uses = b.insts.iter().flat_map(|i| i.args.iter().copied());
        for a in inst_uses.chain(b.term.uses()) {
            *m.entry(a).or_default() += 1;
        }
    }
    m
}

/// A copy of the hot blocks: block, definition, and use maps from the originals.
struct Copy {
    blocks: BTreeMap<usize, usize>,
    defs: BTreeMap<Value, Value>,
    vals: BTreeMap<Value, Value>,
}

// ENGMODEL-LINKS: STATE-EVC-COPY
// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// Copies the blocks `hot` with fresh values; in the copy each block of `guards` branches
/// straight to its hot side, edges to `join` stay, edges between hot blocks go to the copies,
/// and every flag in `flags` is substituted with `0`.
fn copy_hot(
    f: &mut Function,
    (hot, guards): (&BTreeSet<usize>, &BTreeSet<usize>),
    (join, flags, s_entry): (usize, &[Value], usize),
) -> Copy {
    let mut defs = BTreeMap::new();
    for v in loopcopy::defined_in(f, hot) {
        defs.insert(v, f.new_value(f.ty(v)));
    }
    let mut vals = defs.clone();
    let fty = f.ty(flags[0]);
    let zero = f.new_value(fty);
    for &fl in flags {
        vals.insert(fl, zero);
    }
    let base = f.blocks.len();
    let blocks: BTreeMap<usize, usize> = hot
        .iter()
        .enumerate()
        .map(|(k, b)| (*b, base + k))
        .collect();
    let cp = Copy { blocks, defs, vals };
    for b in hot {
        let mut nb = copy_block(&f.blocks[*b], (&cp, join), guards.contains(b));
        if *b == s_entry {
            nb.insts
                .insert(0, inst((zero, fty), Opcode::Const, (Imm::Int(0), vec![])));
        }
        f.blocks.push(nb);
    }
    cp
}

// TRLC-LINKS: REQ-TC-303
/// The copy of block `bd` under `cp` (edges to `join` keep their target), its guard folded
/// when `fold`.
fn copy_block(bd: &BlockData, (cp, join): (&Copy, usize), fold: bool) -> BlockData {
    let mut nb = bd.clone();
    nb.params = nb.params.iter().map(|p| cp.defs[p]).collect();
    for i in &mut nb.insts {
        i.result = i.result.map(|r| cp.defs[&r]);
    }
    loopcopy::subst_in(&mut nb, &cp.vals);
    if fold {
        fold_guard(&mut nb);
    }
    let retarget = |t: &mut Target| {
        let x = t.block.0 as usize;
        if x != join {
            t.block = Block(cp.blocks[&x] as u32);
        }
    };
    nb.term.targets_mut().into_iter().for_each(retarget);
    nb
}

// ENGMODEL-LINKS: STATE-EVC-COPY
// TRLC-LINKS: REQ-TC-303
/// A guard `cbr c, Cold, Hot(args)` becomes `br Hot(args)`.
fn fold_guard(b: &mut BlockData) {
    if let Term::CondBr(_, _, x) = &b.term {
        b.term = Term::Br(x.clone());
        b.prob = None;
    }
}

// ENGMODEL-LINKS: STATE-EVC-JOIN, TR-EVC-ORIGINAL-DONE, TR-EVC-COPY-DONE, EVT-SM-EVC-REGION-DONE
// TRLC-LINKS: REQ-TC-303
/// The join takes every live-out as a new parameter (the original's value from `region`, the
/// copy's from the copy); code outside both reads the parameter.
fn join_live_outs(
    f: &mut Function,
    (region, cp): (&BTreeSet<usize>, &Copy),
    (join, outs): (usize, &[(Value, usize)]),
) {
    let mut map = BTreeMap::new();
    for (v, _) in outs {
        let p = f.add_param(Block(join as u32), f.ty(*v));
        map.insert(*v, p);
    }
    let copies: BTreeSet<usize> = cp.blocks.values().copied().collect();
    let orig: Vec<Value> = outs.iter().map(|(v, _)| *v).collect();
    let copied: Vec<Value> = orig.iter().map(|v| cp.vals[v]).collect();
    for (bi, b) in f.blocks.iter_mut().enumerate() {
        if copies.contains(&bi) {
            pass_to(b, join, &copied);
        } else if region.contains(&bi) {
            pass_to(b, join, &orig);
        } else {
            loopcopy::subst_in(b, &map);
        }
    }
}

// TRLC-LINKS: REQ-TC-303
/// Appends `args` to every edge of block `b` into `join`.
fn pass_to(b: &mut BlockData, join: usize, args: &[Value]) {
    for t in b.term.targets_mut() {
        if t.block.0 as usize == join {
            t.args.extend_from_slice(args);
        }
    }
}

// TRLC-LINKS: REQ-TC-303, REQ-TC-612
/// The head ends `any = or flags..; cbr (any != 0), S(), S'()` (or `cbr any, S(), S'()` when
/// the flags are `i1`).
fn test_flags(
    f: &mut Function,
    (head, mark_cold): (usize, bool),
    (flags, s, s_copy): (&[Value], usize, usize),
) {
    let ty = f.ty(flags[0]);
    let mut insts = Vec::new();
    let mut any = flags[0];
    for y in &flags[1..] {
        let r = f.new_value(ty);
        insts.push(inst((r, ty), Opcode::Or, (Imm::None, vec![any, *y])));
        any = r;
    }
    let cond = if ty == Type::I1 {
        any
    } else {
        let zero = f.new_value(ty);
        insts.push(inst((zero, ty), Opcode::Const, (Imm::Int(0), vec![])));
        let t = f.new_value(Type::I1);
        insts.push(inst(
            (t, Type::I1),
            Opcode::Cmp,
            (Imm::Cond(Cond::Ne), vec![any, zero]),
        ));
        t
    };
    let tgt = |b: usize| Target {
        block: Block(b as u32),
        args: vec![],
    };
    let hb = &mut f.blocks[head];
    hb.insts.extend(insts);
    hb.term = Term::CondBr(cond, tgt(s), tgt(s_copy));
    if mark_cold {
        hb.prob = Some(freq::COLD / 2);
    }
}

// TRLC-LINKS: REQ-TC-303
/// An instruction `r: ty = op imm args`.
fn inst((r, ty): (Value, Type), op: Opcode, (imm, args): (Imm, Vec<Value>)) -> Inst {
    Inst {
        result: Some(r),
        ty: Some(ty),
        op,
        flags: Flags::default(),
        imm,
        args,
    }
}
