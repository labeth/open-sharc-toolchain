// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Cold-only carried-home demotion (docs/faust.md, event regions; GAP2 rows E/F/G).
//!
//! Loop memory promotion ([`crate::opt::promote_loop_memory`]) can promote event-only state
//! words into loop header parameters when the producer pre-loads a cache word before a cold
//! event guard. Across the hot path those parameters are never read by any computation — they
//! are only forwarded through block parameters and event-guard joins, inflating register
//! pressure and emitting stack-spill phi copies on every iteration.
//!
//! When a promoted carried home `p` of a loop-invariant, loop-disjoint address `H` has all
//! of its real reads and all of its updates strictly inside [`crate::freq::cold_blocks`],
//! and no feasible path overwrites `H` while an older value of `p`'s forwarding chain is
//! still needed, `p` is demoted back to `H`:
//!
//! * cold update edges `src -> dst(v)` emit `store H, v`;
//! * cold blocks that read the chain emit `load H` at block entry;
//! * the header parameter and all forwarding block parameters vanish completely (zero hot
//!   instructions, zero live registers, zero phi copies);
//! * loop exits read `H` directly (with redundant `store H, load H` write-backs removed).
//!
//! `SIR_COLDDEMOTE=0` turns the pass off for A/B measurements.

use crate::freq;
use crate::ir::*;
use crate::loopcopy::{self, Loop};
use crate::opt::{AddrFacts, Assumed};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// One cold-only carried home eligible for demotion back to `addr`.
struct Plan {
    header: usize,
    body: BTreeSet<usize>,
    addr: Value,
    ty: Type,
    /// Block -> the unique parameter in `chain` defined at that block (and its param index).
    chain_param: BTreeMap<usize, (usize, Value)>,
    /// All values in `p`'s forwarding chain (including `p`).
    chain: BTreeSet<Value>,
}

/// Per-function analysis context shared across candidate checks.
struct Cx<'a> {
    f: &'a Function,
    cold: Vec<bool>,
    idom: Vec<Option<Block>>,
    preds: Vec<Vec<Block>>,
    defs: BTreeMap<Value, &'a Inst>,
    def_blk: BTreeMap<Value, usize>,
    facts: AddrFacts,
    assume: &'a Assumed,
}

/// Combined loop and function context.
struct LoopCx<'a> {
    cx: &'a Cx<'a>,
    l: &'a Loop,
}

/// Forwarding block-parameter chain starting at a loop header parameter.
struct Chain {
    param: BTreeMap<usize, (usize, Value)>,
    vals: BTreeSet<Value>,
}

/// Shared state for validating cold-only reads and updates of a chain.
struct ColdCheck<'a> {
    lcx: &'a LoopCx<'a>,
    ch: &'a Chain,
    updates: &'a [usize],
}

/// Graph reachability query between two blocks avoiding `stop`.
struct PathQuery {
    src: usize,
    dst: usize,
    stop: usize,
}

/// Precomputed address alias facts for rewriting exit uses of a demoted parameter.
struct ExitCx<'a> {
    plan: &'a Plan,
    hp: Value,
    facts: AddrFacts,
    empty: Assumed,
    addr_key: (crate::opt::Root, i64),
}

// TRLC-LINKS: REQ-TC-614
/// Demotes cold-only carried homes in innermost loops back to their memory homes; returns
/// whether anything changed.
pub(crate) fn demote_cold_carried(f: &mut Function, assume: &Assumed) -> bool {
    if std::env::var("SIR_COLDDEMOTE").is_ok_and(|v| v == "0") {
        return false;
    }
    let mut changed = false;
    for _ in 0..64 {
        let Some(plan) = find_plan(f, assume) else {
            break;
        };
        apply(f, &plan);
        changed = true;
    }
    changed
}

// TRLC-LINKS: REQ-TC-614
/// Finds the first cold-only carried home in any innermost loop of `f`.
fn find_plan(f: &Function, assume: &Assumed) -> Option<Plan> {
    let cold = freq::cold_blocks(f);
    if !cold.contains(&true) {
        return None;
    }
    let cx = Cx {
        f,
        cold,
        idom: idoms(f),
        preds: f.preds(),
        defs: defs_map(f),
        def_blk: def_blocks(f),
        facts: AddrFacts::new(f),
        assume,
    };
    for l in loopcopy::innermost_loops(f) {
        let lcx = LoopCx { cx: &cx, l: &l };
        if let Some(p) = find_in_loop(&lcx) {
            return Some(p);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-614
/// Searches innermost loop `lcx.l` for a cold-only carried home.
fn find_in_loop(lcx: &LoopCx) -> Option<Plan> {
    let latches = loop_latches(lcx.cx.f, lcx.l);
    let pre_ok = !latches.is_empty() && single_preheader(&lcx.cx.preds, lcx.l);
    if !pre_ok || !body_calls_clean(lcx.cx.f, &lcx.l.body) {
        return None;
    }
    let entry_args = single_edge_args(&lcx.cx.f.blocks[lcx.l.pre], lcx.l.header)?;
    let hp = &lcx.cx.f.blocks[lcx.l.header].params;
    for (p_idx, &p) in hp.iter().enumerate() {
        if let Some(plan) = check_param(lcx, &latches, (p_idx, p, entry_args[p_idx])) {
            return Some(plan);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-614
/// Validates header parameter `p` as a cold-only carried home of its entry-load address.
fn check_param(
    lcx: &LoopCx,
    latches: &[usize],
    (p_idx, p, entry_arg): (usize, Value, Value),
) -> Option<Plan> {
    let (addr, ty) = entry_home(lcx, entry_arg)?;
    if !addr_disjoint_in_loop(lcx, (addr, ty)) {
        return None;
    }
    let ch = build_chain(lcx, (p_idx, p))?;
    if !latches_pass_chain(lcx, latches, (p_idx, p, &ch)) {
        return None;
    }
    if !all_body_uses_and_updates_cold(lcx, &ch) {
        return None;
    }
    Some(Plan {
        header: lcx.l.header,
        body: lcx.l.body.clone(),
        addr,
        ty,
        chain_param: ch.param,
        chain: ch.vals,
    })
}

// TRLC-LINKS: REQ-TC-614
/// Returns `(addr, ty)` when `entry_arg` is a non-volatile single-word load from an address
/// `addr` dominating `lcx.l.pre`, with no conflicting store between the load and `header`.
fn entry_home(lcx: &LoopCx, entry_arg: Value) -> Option<(Value, Type)> {
    let (addr, ty, db) = entry_load_info(lcx, entry_arg)?;
    let load_pos = lcx.cx.f.blocks[db]
        .insts
        .iter()
        .position(|i| i.result == Some(entry_arg))?;
    let assume = remapped_assume(lcx.cx.f, lcx.l.header, lcx.cx.assume);
    let inst_ok = |i: &Inst| entry_inst_ok(lcx, (&assume, addr, ty), i);
    if !lcx.cx.f.blocks[db].insts[load_pos + 1..]
        .iter()
        .all(&inst_ok)
    {
        return None;
    }
    if db != lcx.l.pre && !intervening_clean(lcx, db, inst_ok) {
        return None;
    }
    Some((addr, ty))
}

// TRLC-LINKS: REQ-TC-614
/// Extracts `(addr, ty, def_block)` for a non-volatile single-word load dominating `l.pre`.
fn entry_load_info(lcx: &LoopCx, entry_arg: Value) -> Option<(Value, Type, usize)> {
    let li = *lcx.cx.defs.get(&entry_arg)?;
    if li.op != Opcode::Load || li.flags.vol {
        return None;
    }
    let ty = li.ty?;
    if ty.words() != 1 || matches!(ty, Type::Acc | Type::Circ(_)) {
        return None;
    }
    let addr = li.args[0];
    if !dom_blk(lcx.cx, addr, lcx.l.pre) {
        return None;
    }
    let db = *lcx.cx.def_blk.get(&entry_arg)?;
    let dom = dominates(&lcx.cx.idom, Block(db as u32), Block(lcx.l.pre as u32));
    dom.then_some((addr, ty, db))
}

// TRLC-LINKS: REQ-TC-614
/// Whether instruction `i` between entry load and loop entry cannot alias `(addr, ty)`.
fn entry_inst_ok(lcx: &LoopCx, (assume, addr, ty): (&Assumed, Value, Type), i: &Inst) -> bool {
    match i.op {
        Opcode::Store => {
            !i.flags.vol
                && lcx.cx.facts.disjoint(
                    (assume, lcx.l.header),
                    (addr, ty),
                    (i.args[0], lcx.cx.f.ty(i.args[1])),
                )
        }
        Opcode::Call => i.flags.nomem,
        o => !o.has_side_effects(),
    }
}

// TRLC-LINKS: REQ-TC-614
/// Checks every block reachable from `db` to `lcx.l.pre` without entering `body` satisfies
/// `ok`.
fn intervening_clean(lcx: &LoopCx, db: usize, ok: impl Fn(&Inst) -> bool) -> bool {
    let mut seen = BTreeSet::new();
    let mut work = non_body_succs(lcx.cx.f, db, (&lcx.l.body, db));
    while let Some(b) = work.pop() {
        if !seen.insert(b) {
            continue;
        }
        if !lcx.cx.f.blocks[b].insts.iter().all(&ok) {
            return false;
        }
        if b != lcx.l.pre {
            work.extend(non_body_succs(lcx.cx.f, b, (&lcx.l.body, db)));
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-614
/// Successors of `b` outside `body` and distinct from `stop`.
fn non_body_succs(f: &Function, b: usize, (body, stop): (&BTreeSet<usize>, usize)) -> Vec<usize> {
    f.blocks[b]
        .term
        .targets()
        .into_iter()
        .map(|t| t.block.0 as usize)
        .filter(|n| !body.contains(n) && *n != stop)
        .collect()
}

// TRLC-LINKS: REQ-TC-614
/// Verifies every load/store inside `lcx.l.body` is provably disjoint from `(addr, ty)`.
fn addr_disjoint_in_loop(lcx: &LoopCx, (addr, ty): (Value, Type)) -> bool {
    let assume = remapped_assume(lcx.cx.f, lcx.l.header, lcx.cx.assume);
    lcx.l
        .body
        .iter()
        .all(|&b| block_disjoint(lcx, b, (&assume, addr, ty)))
}

// TRLC-LINKS: REQ-TC-614
/// Checks all loads and stores in block `b` are non-volatile and disjoint from `(addr, ty)`.
fn block_disjoint(lcx: &LoopCx, b: usize, (assume, addr, ty): (&Assumed, Value, Type)) -> bool {
    for i in &lcx.cx.f.blocks[b].insts {
        let (a, ta) = match i.op {
            Opcode::Load => (i.args[0], i.ty.unwrap_or(Type::I32)),
            Opcode::Store => (i.args[0], lcx.cx.f.ty(i.args[1])),
            _ => continue,
        };
        let ok = !i.flags.vol
            && lcx
                .cx
                .facts
                .disjoint((assume, lcx.l.header), (addr, ty), (a, ta));
        if !ok {
            return false;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-614
/// Remaps versioning assumptions onto the current header `h` by matching carried pointers.
fn remapped_assume(f: &Function, h: usize, assume: &Assumed) -> Assumed {
    let params = &f.blocks[h].params;
    assume
        .iter()
        .filter(|(_, _, p)| params.contains(p))
        .map(|(_, r, p)| (h, r.clone(), *p))
        .collect()
}

// TRLC-LINKS: REQ-TC-614
/// Builds the forwarding block-parameter chain starting from header parameter `p`; returns
/// `None` if any block in `lcx.l.body` would hold more than one parameter in the chain.
fn build_chain(lcx: &LoopCx, (p_idx, p): (usize, Value)) -> Option<Chain> {
    let mut ch = Chain {
        param: [(lcx.l.header, (p_idx, p))].into_iter().collect(),
        vals: [p].into_iter().collect(),
    };
    let mut work = vec![p];
    while let Some(v) = work.pop() {
        propagate_chain_val(lcx, v, (&mut ch, &mut work))?;
    }
    Some(ch)
}

// TRLC-LINKS: REQ-TC-614
/// Propagates chain value `v` across all in-loop edges of `lcx.l.body`.
fn propagate_chain_val(
    lcx: &LoopCx,
    v: Value,
    (ch, work): (&mut Chain, &mut Vec<Value>),
) -> Option<()> {
    for &b in &lcx.l.body {
        propagate_chain_block(lcx, (b, v), (ch, work))?;
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-614
/// Propagates chain value `v` across outgoing in-loop edges of block `b`.
fn propagate_chain_block(
    lcx: &LoopCx,
    (b, v): (usize, Value),
    (ch, work): (&mut Chain, &mut Vec<Value>),
) -> Option<()> {
    for t in lcx.cx.f.blocks[b].term.targets() {
        let dst = t.block.0 as usize;
        if dst != lcx.l.header && lcx.l.body.contains(&dst) {
            propagate_chain_edge(lcx.cx.f, (v, dst, t), (ch, work))?;
        }
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-614
/// Adds any target parameter of edge `t` receiving `v` into `ch`, failing on conflict.
fn propagate_chain_edge(
    f: &Function,
    (v, dst, t): (Value, usize, &Target),
    (ch, work): (&mut Chain, &mut Vec<Value>),
) -> Option<()> {
    for (k, &a) in t.args.iter().enumerate() {
        if a == v {
            record_chain_param(f, (dst, k), (ch, work))?;
        }
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-614
/// Records `(dst, k)` as the chain parameter of block `dst`, failing if another param exists.
fn record_chain_param(
    f: &Function,
    (dst, k): (usize, usize),
    (ch, work): (&mut Chain, &mut Vec<Value>),
) -> Option<()> {
    let q = f.blocks[dst].params[k];
    if let Some(&(ok, oq)) = ch.param.get(&dst) {
        return (ok == k && oq == q).then_some(());
    }
    ch.param.insert(dst, (k, q));
    ch.vals.insert(q);
    work.push(q);
    Some(())
}

// TRLC-LINKS: REQ-TC-614
/// Verifies every latch passes a value in `ch` for `p_idx` and at least one update exists.
fn latches_pass_chain(
    lcx: &LoopCx,
    latches: &[usize],
    (p_idx, p, ch): (usize, Value, &Chain),
) -> bool {
    let mut any_other = false;
    for &lb in latches {
        let Some(other) = latch_edges_in_chain(lcx, lb, (p_idx, p, ch)) else {
            return false;
        };
        any_other |= other;
    }
    any_other
}

// TRLC-LINKS: REQ-TC-614
/// Checks all edges from latch `lb` to `header`; returns `Some(any_other)` or `None`.
fn latch_edges_in_chain(
    lcx: &LoopCx,
    lb: usize,
    (p_idx, p, ch): (usize, Value, &Chain),
) -> Option<bool> {
    let mut any_other = false;
    for t in lcx.cx.f.blocks[lb].term.targets() {
        if t.block.0 as usize != lcx.l.header {
            continue;
        }
        let &arg = t.args.get(p_idx)?;
        if !ch.vals.contains(&arg) {
            return None;
        }
        any_other |= arg != p;
    }
    Some(any_other)
}

// TRLC-LINKS: REQ-TC-614
/// Verifies all real reads and all updates of `ch` inside `lcx.l.body` occur in cold blocks,
/// and no feasible path overwrites `H` before a still-needed older chain value.
fn all_body_uses_and_updates_cold(lcx: &LoopCx, ch: &Chain) -> bool {
    let Some(updates) = collect_cold_updates(lcx, ch) else {
        return false;
    };
    let cc = ColdCheck {
        lcx,
        ch,
        updates: &updates,
    };
    let body_ok = lcx.l.body.iter().all(|&b| block_uses_coherent(&cc, b));
    body_ok && exit_uses_only_header(lcx, ch)
}

// TRLC-LINKS: REQ-TC-614
/// Collects all blocks in `lcx.l.body` updating `ch`; returns `None` if any update is in a
/// non-cold block or no updates exist.
fn collect_cold_updates(lcx: &LoopCx, ch: &Chain) -> Option<Vec<usize>> {
    let mut updates = Vec::new();
    for &b in &lcx.l.body {
        collect_block_updates(lcx, (b, ch), &mut updates)?;
    }
    (!updates.is_empty()).then_some(updates)
}

// TRLC-LINKS: REQ-TC-614
/// Inspects outgoing edges of `b` for updates to `ch`, rejecting any non-cold update.
fn collect_block_updates(
    lcx: &LoopCx,
    (b, ch): (usize, &Chain),
    updates: &mut Vec<usize>,
) -> Option<()> {
    for t in lcx.cx.f.blocks[b].term.targets() {
        let Some(&(k, _)) = ch.param.get(&(t.block.0 as usize)) else {
            continue;
        };
        if ch.vals.contains(&t.args[k]) {
            continue;
        }
        if !lcx.cx.cold[b] {
            return None;
        }
        updates.push(b);
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-614
/// Checks all instruction, terminator-condition, and edge-argument uses of `cc.ch` in `b`.
fn block_uses_coherent(cc: &ColdCheck, b: usize) -> bool {
    let cur = dom_chain_val(cc.lcx.cx, &cc.ch.param, b);
    inst_uses_coherent(cc, b, cur)
        && term_cond_coherent(cc, b, cur)
        && edge_args_coherent(cc, b, cur)
}

// TRLC-LINKS: REQ-TC-614
/// Checks every instruction operand in `b` reading a chain value is cold and coherent.
fn inst_uses_coherent(cc: &ColdCheck, b: usize, cur: Option<Value>) -> bool {
    let insts = &cc.lcx.cx.f.blocks[b].insts;
    insts
        .iter()
        .flat_map(|i| i.args.iter())
        .filter(|a| cc.ch.vals.contains(a))
        .all(|&a| cc.lcx.cx.cold[b] && coherent_read(cc, b, (a, cur)))
}

// TRLC-LINKS: REQ-TC-614
/// Checks a terminator condition in `b` reading a chain value is cold and coherent.
fn term_cond_coherent(cc: &ColdCheck, b: usize, cur: Option<Value>) -> bool {
    let Some(c) = term_cond(&cc.lcx.cx.f.blocks[b].term) else {
        return true;
    };
    !cc.ch.vals.contains(&c) || (cc.lcx.cx.cold[b] && coherent_read(cc, b, (c, cur)))
}

// TRLC-LINKS: REQ-TC-614
/// Checks all edge arguments leaving `b`: passthroughs to `ch` must be coherent; any other
/// edge argument reading `ch` must also be in a cold block.
fn edge_args_coherent(cc: &ColdCheck, b: usize, cur: Option<Value>) -> bool {
    cc.lcx.cx.f.blocks[b]
        .term
        .targets()
        .into_iter()
        .all(|t| target_args_coherent(cc, (b, cur), t))
}

// TRLC-LINKS: REQ-TC-614
/// Validates chain uses in target `t`'s edge arguments leaving block `b`.
fn target_args_coherent(cc: &ColdCheck, (b, cur): (usize, Option<Value>), t: &Target) -> bool {
    let dst_k = cc.ch.param.get(&(t.block.0 as usize)).map(|&(k, _)| k);
    for (k, &a) in t.args.iter().enumerate() {
        if !cc.ch.vals.contains(&a) {
            continue;
        }
        let needs_cold = dst_k != Some(k);
        if (needs_cold && !cc.lcx.cx.cold[b]) || !coherent_read(cc, b, (a, cur)) {
            return false;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-614
/// Verifies blocks outside `lcx.l.body` only read the header parameter `p` of `ch`.
fn exit_uses_only_header(lcx: &LoopCx, ch: &Chain) -> bool {
    let p = ch.param[&lcx.l.header].1;
    for (bi, b) in lcx.cx.f.blocks.iter().enumerate() {
        if lcx.l.body.contains(&bi) {
            continue;
        }
        let bad = b
            .insts
            .iter()
            .flat_map(|i| i.args.iter())
            .chain(b.term.uses().iter())
            .any(|v| ch.vals.contains(v) && *v != p);
        if bad {
            return false;
        }
    }
    true
}

// TRLC-LINKS: REQ-TC-614
/// Nearest dominating block of `b` that defines a parameter in `chain_param`.
fn dom_chain_val(
    cx: &Cx,
    chain_param: &BTreeMap<usize, (usize, Value)>,
    mut b: usize,
) -> Option<Value> {
    loop {
        if let Some(&(_, v)) = chain_param.get(&b) {
            return Some(v);
        }
        b = cx.idom[b]?.0 as usize;
    }
}

// TRLC-LINKS: REQ-TC-614
/// Whether reading `used` at block `b` always sees the value stored in `H`: either `used` IS
/// the nearest dominating chain value `cur`, or every update block reaching `b` without
/// passing through `used`'s def is mutually exclusive with `b`.
fn coherent_read(cc: &ColdCheck, b: usize, (used, cur): (Value, Option<Value>)) -> bool {
    if Some(used) == cur {
        return true;
    }
    let Some(&u_blk) = cc.lcx.cx.def_blk.get(&used) else {
        return false;
    };
    cc.updates.iter().all(|&w| {
        let q = PathQuery {
            src: w,
            dst: b,
            stop: u_blk,
        };
        !reaches_without(cc.lcx.cx.f, &q) || mutually_exclusive(cc.lcx.cx, (w, b))
    })
}

// TRLC-LINKS: REQ-TC-614
/// Whether block `q.src` can reach `q.dst` without passing through `q.stop`.
fn reaches_without(f: &Function, q: &PathQuery) -> bool {
    let mut seen = BTreeSet::new();
    let mut work = vec![q.src];
    while let Some(x) = work.pop() {
        if x == q.dst {
            return true;
        }
        if seen.insert(x) {
            push_succs_except(f, (x, q.stop), &mut work);
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-614
/// Pushes successors of `x` other than `stop` onto `work`.
fn push_succs_except(f: &Function, (x, stop): (usize, usize), work: &mut Vec<usize>) {
    for t in f.blocks[x].term.targets() {
        let n = t.block.0 as usize;
        if n != stop {
            work.push(n);
        }
    }
}

// TRLC-LINKS: REQ-TC-614
/// Whether `a` is guarded by a condition `ca` and `b` by an opposing condition `cb` that
/// cannot hold simultaneously (identical condition, same `cmp.ne flag, 0`, or `flag != 0`
/// opposed to `(or .. flag ..) == 0`).
fn mutually_exclusive(cx: &Cx, (a, b): (usize, usize)) -> bool {
    let ga = branch_guards(cx, a);
    let gb = branch_guards(cx, b);
    ga.iter().any(|&(ca, sa)| {
        gb.iter()
            .any(|&(cb, sb)| sa != sb && guards_contradict(cx, (ca, sa), (cb, sb)))
    })
}

// TRLC-LINKS: REQ-TC-614
/// Checks that `(ca == sa)` and `(cb == sb)` (with `sa != sb`) cannot both hold.
fn guards_contradict(cx: &Cx, (ca, sa): (Value, bool), (cb, _sb): (Value, bool)) -> bool {
    if ca == cb {
        return true;
    }
    let (t_cond, f_cond) = if sa { (ca, cb) } else { (cb, ca) };
    if let (Some(tf), Some(ff)) = (ne_zero_flag(cx, t_cond), ne_zero_flag(cx, f_cond)) {
        return or_contains(cx, (ff, tf), 16);
    }
    or_contains(cx, (f_cond, t_cond), 16)
}

// TRLC-LINKS: REQ-TC-614
/// Returns `x` when `c` is `cmp.ne x, 0`.
fn ne_zero_flag(cx: &Cx, c: Value) -> Option<Value> {
    let i = *cx.defs.get(&c)?;
    let ne = i.op == Opcode::Cmp && matches!(i.imm, Imm::Cond(Cond::Ne));
    let z = i
        .args
        .get(1)
        .and_then(|x| cx.defs.get(x))
        .is_some_and(|d| d.op == Opcode::Const && matches!(d.imm, Imm::Int(0)));
    (ne && z).then(|| i.args[0])
}

// TRLC-LINKS: REQ-TC-614
/// Whether `tree` is `leaf` or an `or`-tree containing `leaf` (so `tree == 0` implies
/// `leaf == 0`).
fn or_contains(cx: &Cx, (tree, leaf): (Value, Value), depth: u32) -> bool {
    if tree == leaf {
        return true;
    }
    if depth == 0 {
        return false;
    }
    cx.defs
        .get(&tree)
        .filter(|i| i.op == Opcode::Or)
        .is_some_and(|i| {
            i.args
                .iter()
                .any(|a| or_contains(cx, (*a, leaf), depth - 1))
        })
}

// TRLC-LINKS: REQ-TC-614
/// Single-predecessor branch edges `(cond, side)` dominating block `target`.
fn branch_guards(cx: &Cx, target: usize) -> Vec<(Value, bool)> {
    let mut out = Vec::new();
    for b in &cx.f.blocks {
        let Term::CondBr(c, t, x) = &b.term else {
            continue;
        };
        let (tb, xb) = (t.block.0 as usize, x.block.0 as usize);
        if tb == xb {
            continue;
        }
        if single_pred_dom(cx, tb, target) {
            out.push((*c, true));
        }
        if single_pred_dom(cx, xb, target) {
            out.push((*c, false));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-614
/// Whether `edge_blk` has a single predecessor and dominates `target`.
fn single_pred_dom(cx: &Cx, edge_blk: usize, target: usize) -> bool {
    cx.preds[edge_blk].len() == 1
        && dominates(&cx.idom, Block(edge_blk as u32), Block(target as u32))
}

// TRLC-LINKS: REQ-TC-614
/// Applies `plan`: inserts cold loads/stores on `plan.addr`, rewires exit uses, and removes
/// all chain parameters and their arguments.
fn apply(f: &mut Function, p: &Plan) {
    emit_cold_loads(f, p);
    emit_cold_stores(f, p);
    rewrite_exit_uses(f, p);
    strip_chain_params(f, p);
}

// TRLC-LINKS: REQ-TC-614
/// Inserts `r = load p.addr` at the start of every cold block in `p.body` with a
/// non-passthrough use of `p.chain`, replacing those uses with `r`.
fn emit_cold_loads(f: &mut Function, p: &Plan) {
    for &b in &p.body {
        if block_needs_cold_load(&f.blocks[b], p) {
            let r = f.new_value(p.ty);
            replace_cold_load_uses(&mut f.blocks[b], p, r);
            f.blocks[b].insts.insert(0, load_inst(r, p.ty, p.addr));
        }
    }
}

// TRLC-LINKS: REQ-TC-614
/// Whether block `bd` has any non-passthrough use of `p.chain`.
fn block_needs_cold_load(bd: &BlockData, p: &Plan) -> bool {
    let has_inst = bd
        .insts
        .iter()
        .any(|i| i.args.iter().any(|a| p.chain.contains(a)));
    let has_cond = term_cond(&bd.term).is_some_and(|c| p.chain.contains(&c));
    let has_other_arg = bd.term.targets().into_iter().any(|t| {
        let dst_k = p.chain_param.get(&(t.block.0 as usize)).map(|&(k, _)| k);
        t.args
            .iter()
            .enumerate()
            .any(|(k, a)| dst_k != Some(k) && p.chain.contains(a))
    });
    has_inst || has_cond || has_other_arg
}

// TRLC-LINKS: REQ-TC-614
/// Replaces every non-passthrough use of `p.chain` in block `bd` with `r`.
fn replace_cold_load_uses(bd: &mut BlockData, p: &Plan, r: Value) {
    for i in &mut bd.insts {
        replace_inst_chain_args(i, &p.chain, r);
    }
    match &mut bd.term {
        Term::CondBr(c, ..) | Term::Switch(c, ..) | Term::Ret(Some(c)) if p.chain.contains(c) => {
            *c = r;
        }
        _ => {}
    }
    for t in bd.term.targets_mut() {
        replace_non_passthrough_args(t, p, r);
    }
}

// TRLC-LINKS: REQ-TC-614
/// Replaces any operand of `i` belonging to `chain` with `r`.
fn replace_inst_chain_args(i: &mut Inst, chain: &BTreeSet<Value>, r: Value) {
    for a in &mut i.args {
        if chain.contains(a) {
            *a = r;
        }
    }
}

// TRLC-LINKS: REQ-TC-614
/// Replaces non-passthrough target arguments matching `p.chain` with `r`.
fn replace_non_passthrough_args(t: &mut Target, p: &Plan, r: Value) {
    let dst_k = p.chain_param.get(&(t.block.0 as usize)).map(|&(k, _)| k);
    for (k, a) in t.args.iter_mut().enumerate() {
        if dst_k != Some(k) && p.chain.contains(a) {
            *a = r;
        }
    }
}

// TRLC-LINKS: REQ-TC-614
/// Emits `store p.addr, new_v` on every cold edge passing a non-chain value into a chain
/// parameter (splitting conditional edges when needed).
fn emit_cold_stores(f: &mut Function, p: &Plan) {
    let blocks: Vec<usize> = p.body.iter().copied().collect();
    for b in blocks {
        emit_block_cold_stores(f, b, p);
    }
}

// TRLC-LINKS: REQ-TC-614
/// Emits cold stores for outgoing update edges of block `b`.
fn emit_block_cold_stores(f: &mut Function, b: usize, p: &Plan) {
    let is_uncond = matches!(f.blocks[b].term, Term::Br(_));
    let n_t = f.blocks[b].term.targets().len();
    for ti in 0..n_t {
        emit_edge_cold_store(f, (b, ti, is_uncond), p);
    }
}

// TRLC-LINKS: REQ-TC-614
/// Emits a cold store for edge `(b, ti)` if it passes a non-chain update into a chain param.
fn emit_edge_cold_store(f: &mut Function, (b, ti, is_uncond): (usize, usize, bool), p: &Plan) {
    let t = f.blocks[b].term.targets()[ti].clone();
    let Some(&(k, _)) = p.chain_param.get(&(t.block.0 as usize)) else {
        return;
    };
    let arg = t.args[k];
    if p.chain.contains(&arg) {
        return;
    }
    if is_uncond {
        f.blocks[b].insts.push(store_inst(p.addr, arg));
        return;
    }
    let split = f.add_block().0 as usize;
    f.blocks[split].insts.push(store_inst(p.addr, arg));
    f.blocks[split].term = Term::Br(t);
    *f.blocks[b].term.targets_mut()[ti] = Target {
        block: Block(split as u32),
        args: Vec::new(),
    };
}

// TRLC-LINKS: REQ-TC-614
/// Rewrites uses of `p` outside `p.body`: drops redundant `store p.addr, p` write-backs and
/// reloads `p.addr` for any other exit use.
fn rewrite_exit_uses(f: &mut Function, p: &Plan) {
    let facts = AddrFacts::new(f);
    let addr_key = facts.key_of(p.addr);
    let ecx = ExitCx {
        plan: p,
        hp: p.chain_param[&p.header].1,
        facts,
        empty: Assumed::new(),
        addr_key,
    };
    for bi in 0..f.blocks.len() {
        if !p.body.contains(&bi) {
            rewrite_exit_block(f, bi, &ecx);
        }
    }
}

// TRLC-LINKS: REQ-TC-614
/// Rewrites exit block `bi`: strips redundant write-backs of `ecx.hp` and inserts a reload
/// if `ecx.hp` is still read.
fn rewrite_exit_block(f: &mut Function, bi: usize, ecx: &ExitCx) {
    let old = std::mem::take(&mut f.blocks[bi].insts);
    let (out, mut need_load) = filter_exit_insts(f, old, ecx);
    need_load |= f.blocks[bi].term.uses().contains(&ecx.hp);
    f.blocks[bi].insts = out;
    if need_load {
        let r = f.new_value(ecx.plan.ty);
        let subst: BTreeMap<Value, Value> = [(ecx.hp, r)].into_iter().collect();
        loopcopy::subst_in(&mut f.blocks[bi], &subst);
        f.blocks[bi]
            .insts
            .insert(0, load_inst(r, ecx.plan.ty, ecx.plan.addr));
    }
}

// TRLC-LINKS: REQ-TC-614
/// Filters redundant write-backs from `old` and reports whether `ecx.hp` is still read.
fn filter_exit_insts(f: &Function, old: Vec<Inst>, ecx: &ExitCx) -> (Vec<Inst>, bool) {
    let mut out = Vec::with_capacity(old.len());
    let mut modified = false;
    let mut need_load = false;
    for i in old {
        if !modified && is_redundant_writeback(&i, ecx) {
            continue;
        }
        need_load |= i.args.contains(&ecx.hp);
        modified |= exit_inst_clobbers(f, &i, ecx);
        out.push(i);
    }
    (out, need_load)
}

// TRLC-LINKS: REQ-TC-614
/// Whether `i` is a non-volatile `store p.addr, hp` write-back of the demoted home.
fn is_redundant_writeback(i: &Inst, ecx: &ExitCx) -> bool {
    let is_st = i.op == Opcode::Store && !i.flags.vol;
    if !is_st || i.args[1] != ecx.hp {
        return false;
    }
    ecx.facts.key_of(i.args[0]) == ecx.addr_key
}

// TRLC-LINKS: REQ-TC-614
/// Whether `i` may clobber `ecx.plan.addr`.
fn exit_inst_clobbers(f: &Function, i: &Inst, ecx: &ExitCx) -> bool {
    match i.op {
        Opcode::Store => {
            i.flags.vol
                || !ecx.facts.disjoint(
                    (&ecx.empty, 0),
                    (ecx.plan.addr, ecx.plan.ty),
                    (i.args[0], f.ty(i.args[1])),
                )
        }
        Opcode::Call => !i.flags.nomem,
        o => o.has_side_effects(),
    }
}

// TRLC-LINKS: REQ-TC-614
/// Removes all chain parameters from their blocks and matching arguments from incoming edges.
fn strip_chain_params(f: &mut Function, p: &Plan) {
    for (&blk, &(k, _)) in &p.chain_param {
        f.blocks[blk].params.remove(k);
    }
    for b in &mut f.blocks {
        strip_block_target_args(b, &p.chain_param);
    }
}

// TRLC-LINKS: REQ-TC-614
/// Removes chain parameter arguments from all outgoing edges of `b`.
fn strip_block_target_args(b: &mut BlockData, chain_param: &BTreeMap<usize, (usize, Value)>) {
    for t in b.term.targets_mut() {
        if let Some(&(k, _)) = chain_param.get(&(t.block.0 as usize)) {
            t.args.remove(k);
        }
    }
}

// TRLC-LINKS: REQ-TC-614
fn loop_latches(f: &Function, l: &Loop) -> Vec<usize> {
    let h = Block(l.header as u32);
    l.body
        .iter()
        .copied()
        .filter(|b| f.blocks[*b].term.targets().iter().any(|t| t.block == h))
        .collect()
}

// TRLC-LINKS: REQ-TC-614
fn single_preheader(preds: &[Vec<Block>], l: &Loop) -> bool {
    let out: Vec<usize> = preds[l.header]
        .iter()
        .map(|b| b.0 as usize)
        .filter(|b| !l.body.contains(b))
        .collect();
    out == [l.pre]
}

// TRLC-LINKS: REQ-TC-614
fn body_calls_clean(f: &Function, body: &BTreeSet<usize>) -> bool {
    body.iter().all(|&b| {
        f.blocks[b].insts.iter().all(|i| match i.op {
            Opcode::Call => i.flags.nomem,
            Opcode::CallInd | Opcode::Intrin => false,
            _ => !i.flags.vol,
        })
    })
}

// TRLC-LINKS: REQ-TC-614
fn single_edge_args(src: &BlockData, dst: usize) -> Option<&[Value]> {
    let mut it = src
        .term
        .targets()
        .into_iter()
        .filter(|t| t.block.0 as usize == dst);
    let first = it.next()?;
    it.next().is_none().then_some(first.args.as_slice())
}

// TRLC-LINKS: REQ-TC-614
fn term_cond(t: &Term) -> Option<Value> {
    match t {
        Term::CondBr(c, ..) | Term::Switch(c, ..) | Term::Ret(Some(c)) => Some(*c),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-614
fn dom_blk(cx: &Cx, v: Value, blk: usize) -> bool {
    cx.def_blk
        .get(&v)
        .is_some_and(|&db| dominates(&cx.idom, Block(db as u32), Block(blk as u32)))
}

// TRLC-LINKS: REQ-TC-614
fn defs_map(f: &Function) -> BTreeMap<Value, &Inst> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| i.result.map(|r| (r, i)))
        .collect()
}

// TRLC-LINKS: REQ-TC-614
fn def_blocks(f: &Function) -> BTreeMap<Value, usize> {
    let mut m = BTreeMap::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        let res = b.insts.iter().filter_map(|i| i.result);
        for v in b.params.iter().copied().chain(res) {
            m.insert(v, bi);
        }
    }
    m
}

// TRLC-LINKS: REQ-TC-614
fn load_inst(r: Value, ty: Type, addr: Value) -> Inst {
    Inst {
        result: Some(r),
        ty: Some(ty),
        op: Opcode::Load,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![addr],
    }
}

// TRLC-LINKS: REQ-TC-614
fn store_inst(addr: Value, val: Value) -> Inst {
    Inst {
        result: None,
        ty: None,
        op: Opcode::Store,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![addr, val],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::Interp;
    use crate::{parse_module, verify_module, Space, Val};

    const SRC: &str = "global @st: dm 4
func @f(ptr.dm noalias 4, i32) -> i32 export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 3
  %5: ptr.dm = ptradd %0, %3
  %6: i32 = load %5
  br bb1(%2, %6)
bb1(%7: i32, %8: i32):
  %9: i1 = cmp.lt %7, %1
  cbr %9, bb2(), bb6()
bb2():
  %10: i32 = and %7, %4
  %11: i1 = cmp.eq %10, %4
  cbr.p50 %11, bb3(), bb4()
bb3():
  %12: i32 = add %8, %3
  br bb5(%12)
bb4():
  br bb5(%8)
bb5(%13: i32):
  %14: i32 = add %7, %3
  br bb1(%14, %13)
bb6():
  store %5, %8
  ret %8
}
";

    // TRLC-LINKS: REQ-TC-614
    #[test]
    fn demotes_cold_only_carried_home() {
        let m0 = parse_module(SRC).unwrap();
        let mut m1 = m0.clone();
        assert!(demote_cold_carried(&mut m1.funcs[0], &Assumed::new()));
        crate::opt::dce(&mut m1.funcs[0]);
        verify_module(&m1).unwrap_or_else(|e| panic!("{e}\n{m1}"));
        // Header bb1 now has only 1 parameter (%7); %8 was demoted back to memory.
        assert_eq!(m1.funcs[0].blocks[1].params.len(), 1, "{m1}");
        let run = |m: &Module, n: i32, init: u32| {
            let mut it = Interp::new(m);
            let base = it.addr_of("st").unwrap();
            it.mem(Space::Dm).write(base + 1, init);
            let r = it.call("f", &[Val::W(base), Val::i32(n)]).unwrap();
            (r, it.mem(Space::Dm).read(base + 1))
        };
        for init in [0u32, 5, 100] {
            for n in [-1, 0, 1, 4, 15] {
                assert_eq!(run(&m0, n, init), run(&m1, n, init), "init={init} n={n}");
            }
        }
    }
}
