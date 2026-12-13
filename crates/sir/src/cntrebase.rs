// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Exact rebasing of event-resettable loop counters (docs/faust.md, GAP2 row E3).
//!
//! A sample loop with canonical 0-based induction variable `i` (`i_next = i + 1`) often
//! maintains per-channel event counters in private memory words:
//!
//! ```text
//! c_old  = load addr
//! c_inc  = add c_old, 1
//! c_next = select (flag != 0), 0, c_inc
//! store addr, c_next
//! ...
//! v      = load addr          ; later read of c_next
//! ```
//!
//! Rebasing stores `base = i - cnt` (mod 2^32) in `addr` instead of `cnt`:
//!
//! * On loop entry (guarded by `ran = 0 < N`, so a 0-trip loop performs no speculative
//!   accesses): `addr <- 0 - load(addr)`.
//! * On each iteration: `addr` is written ONLY when `flag != 0` (inside a `cbr.p50` cold
//!   block: `c_inc = i_step - load(addr); store addr, i_step`). On the hot path (`flag == 0`)
//!   the update is completely eliminated and folded by [`crate::evchain`].
//! * Each later read `load addr` becomes `i_step - load(addr)` (exact mod 2^32).
//! * On loop exit (guarded by `ran`): `addr <- i - load(addr)` restores the exact final
//!   counter value.
//!
//! Because all arithmetic is 32-bit wrapping (`mod 2^32`), the rewrite is bit-identical for
//! all 2^32 initial counter values and all trip counts `N` (including `N <= 0`), requiring no
//! range facts. `SIR_CNTREBASE=0` turns the pass off for A/B measurements.

use crate::freq::{self, ColdOps};
use crate::ir::*;
use crate::loopcopy::{self, Loop};
use crate::opt::{AddrFacts, Assumed};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};

/// Canonical 0-based counted loop shape required for counter rebasing.
struct LoopInfo {
    header: usize,
    pre: usize,
    latch: usize,
    body_entry: usize,
    body: BTreeSet<usize>,
    /// Header induction variable `i`, trip bound `n`, and latch increment `i_inc = add i, 1`.
    iv: Value,
    bound: Value,
    i_inc: Value,
    i_inc_blk: usize,
}

/// One memory-resident resettable counter inside a [`LoopInfo`].
struct Counter {
    addr: Value,
    up_blk: usize,
    c_old: Value,
    c_inc: Value,
    c_next: Value,
    cond: Value,
    /// Whether `c_inc` has any use outside `c_next` (only inside `cond`-guarded cold blocks).
    inc_escaped: bool,
    /// Post-store load results `(block, load_result)` of `addr` inside the loop body.
    reads: Vec<(usize, Value)>,
}

/// Analysis context for one function.
struct Cx<'a> {
    f: &'a Function,
    idom: Vec<Option<Block>>,
    preds: Vec<Vec<Block>>,
    def_blk: BTreeMap<Value, usize>,
    defs: BTreeMap<Value, &'a Inst>,
    uses: BTreeMap<Value, Vec<(usize, usize)>>,
    facts: AddrFacts,
    cold_ops: ColdOps<'a>,
}

/// Combined loop and function analysis context.
struct LoopCx<'a> {
    cx: &'a Cx<'a>,
    info: &'a LoopInfo,
}

/// Identified header condition `(body_entry, iv, bound)` of a counted loop.
struct HeaderCond {
    body_entry: usize,
    iv: Value,
    bound: Value,
}

/// Location of a candidate counter's load and store inside its update block.
struct UpdateSite {
    addr: Value,
    blk: usize,
    load_idx: usize,
    store_idx: usize,
}

/// Matched reset-select chain feeding `c_next`.
struct ResetMatch {
    sel_idx: usize,
    cond: Value,
    flag: Value,
    c_inc: Value,
}

/// One SSA loop-carried (header-parameter) resettable counter inside a [`LoopInfo`].
struct RegCounter {
    p_idx: usize,
    param: Value,
    entry_val: Value,
    /// Loop-disjoint memory home `addr` when `entry_val = load addr`, allowing the header
    /// parameter to be eliminated completely (matching memory-resident counters).
    home: Option<Value>,
    up_blk: usize,
    c_inc: Value,
    c_next: Value,
    cond: Value,
    /// Whether `c_inc` has any use outside `c_next` (only inside `cond`-guarded cold blocks).
    inc_escaped: bool,
}

/// All rebaseable counters (memory-resident and SSA loop-carried) found in one loop.
struct LoopCands {
    mem: Vec<Counter>,
    reg: Vec<RegCounter>,
}

/// Per-block batch of memory and SSA counters sharing `up_blk`.
struct BlockBatch<'a> {
    mem: Vec<&'a Counter>,
    reg: Vec<&'a RegCounter>,
}

/// Arguments for inserting the exit restore block(s).
struct ExitRestore<'a> {
    info: &'a LoopInfo,
    reg: &'a [RegCounter],
    ran: Option<Value>,
}

// TRLC-LINKS: REQ-TC-613
/// Rebases event-resettable memory counters in counted innermost loops; returns whether
/// anything changed.
pub fn rebase_counters(f: &mut Function) -> bool {
    if f.attrs.opt_size || std::env::var("SIR_CNTREBASE").is_ok_and(|v| v == "0") {
        return false;
    }
    let mut changed = false;
    for _ in 0..8 {
        let Some((info, cands)) = find_loop_counters(f) else {
            break;
        };
        apply_loop(f, &info, cands);
        changed = true;
    }
    changed
}

// TRLC-LINKS: REQ-TC-613
/// Finds the first innermost loop with one or more rebaseable resettable counters.
fn find_loop_counters(f: &Function) -> Option<(LoopInfo, LoopCands)> {
    let fq = freq::block_freq(f);
    if fq.iter().all(|&x| x == 1000) {
        return None;
    }
    let cx = Cx {
        f,
        idom: idoms(f),
        preds: f.preds(),
        def_blk: def_blocks(f),
        defs: defs_map(f),
        uses: all_uses(f),
        facts: AddrFacts::new(f),
        cold_ops: ColdOps::new(f, &fq),
    };
    for l in loopcopy::innermost_loops(f) {
        let Some(info) = analyse_loop(&cx, &l) else {
            continue;
        };
        let lcx = LoopCx {
            cx: &cx,
            info: &info,
        };
        let mem = collect_counters(&lcx);
        let used_keys: BTreeSet<_> = mem.iter().map(|c| cx.facts.key_of(c.addr)).collect();
        let reg = collect_reg_counters(&lcx, &used_keys);
        let cands = filter_cands(&cx, LoopCands { mem, reg });
        if !cands.mem.is_empty() || !cands.reg.is_empty() {
            return Some((info, cands));
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-613
/// Verifies that `l` is a single-latch, single-exit, call-free, 0-based `cmp.lt i, N` loop.
fn analyse_loop(cx: &Cx, l: &Loop) -> Option<LoopInfo> {
    let latches = loop_latches(cx.f, l);
    let [latch] = latches[..] else { return None };
    let clean =
        single_preheader(&cx.preds, l) && single_exit(cx.f, l) && body_mem_clean(cx.f, &l.body);
    if !clean {
        return None;
    }
    let hc = header_loop_cond(cx, l)?;
    let (i_inc, i_inc_blk) = check_iv_step(cx, l, (latch, hc.iv))?;
    Some(LoopInfo {
        header: l.header,
        pre: l.pre,
        latch,
        body_entry: hc.body_entry,
        body: l.body.clone(),
        iv: hc.iv,
        bound: hc.bound,
        i_inc,
        i_inc_blk,
    })
}

// TRLC-LINKS: REQ-TC-613
/// Validates `l.header`'s terminator as `cbr (cmp.lt iv, bound), body_entry(), exit`.
fn header_loop_cond(cx: &Cx, l: &Loop) -> Option<HeaderCond> {
    let hb = &cx.f.blocks[l.header];
    if hb.insts.iter().any(|i| i.op.has_side_effects()) {
        return None;
    }
    let Term::CondBr(c_loop, t_body, t_exit) = &hb.term else {
        return None;
    };
    let (body_entry, exit) = (t_body.block.0 as usize, t_exit.block.0 as usize);
    let shape_ok = l.body.contains(&body_entry) && !l.body.contains(&exit);
    if !shape_ok || !t_body.args.is_empty() {
        return None;
    }
    let (iv, bound) = cmp_lt_iv(cx, *c_loop, l.pre)?;
    Some(HeaderCond {
        body_entry,
        iv,
        bound,
    })
}

// TRLC-LINKS: REQ-TC-613
/// Matches `c_loop = cmp.lt iv, bound` where `iv: i32` and `bound` dominates `pre`.
fn cmp_lt_iv(cx: &Cx, c_loop: Value, pre: usize) -> Option<(Value, Value)> {
    let ci = cx.defs.get(&c_loop)?;
    if ci.op != Opcode::Cmp || !matches!(ci.imm, Imm::Cond(Cond::Lt)) {
        return None;
    }
    let (iv, bound) = (ci.args[0], ci.args[1]);
    let iv_ok = cx.f.ty(iv) == Type::I32 && dom_blk(cx, bound, pre);
    iv_ok.then_some((iv, bound))
}

// TRLC-LINKS: REQ-TC-613
/// Verifies `iv` starts at `0` on `l.pre -> l.header` and steps by `add iv, 1` in `l.body`.
fn check_iv_step(cx: &Cx, l: &Loop, (latch, iv): (usize, Value)) -> Option<(Value, usize)> {
    let iv_pos = cx.f.blocks[l.header].params.iter().position(|&p| p == iv)?;
    let entry_val = single_edge_arg(&cx.f.blocks[l.pre], l.header, iv_pos)?;
    if !is_int_const(&cx.defs, entry_val, 0) {
        return None;
    }
    let i_inc = single_edge_arg(&cx.f.blocks[latch], l.header, iv_pos)?;
    let inc_inst = cx.defs.get(&i_inc)?;
    if !is_unit_add(inc_inst, iv, &cx.defs) {
        return None;
    }
    let i_inc_blk = *cx.def_blk.get(&i_inc)?;
    let inv_args = inc_inst
        .args
        .iter()
        .all(|a| *a == iv || dom_blk(cx, *a, l.pre));
    (l.body.contains(&i_inc_blk) && inv_args).then_some((i_inc, i_inc_blk))
}

// TRLC-LINKS: REQ-TC-613
/// Finds all rebaseable memory-resident counters in `lcx.info`.
fn collect_counters(lcx: &LoopCx) -> Vec<Counter> {
    let mut out = Vec::new();
    let mut seen_keys = BTreeSet::new();
    for &b in &lcx.info.body {
        let dom_latch = dominates(&lcx.cx.idom, Block(b as u32), Block(lcx.info.latch as u32));
        if b != lcx.info.header && dom_latch {
            collect_block_counters(lcx, b, (&mut seen_keys, &mut out));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-613
/// Scans stores in block `b` for rebaseable counters.
fn collect_block_counters(
    lcx: &LoopCx,
    b: usize,
    (seen_keys, out): (&mut BTreeSet<(crate::opt::Root, i64)>, &mut Vec<Counter>),
) {
    for (k, i) in lcx.cx.f.blocks[b].insts.iter().enumerate() {
        if i.op != Opcode::Store || i.flags.vol {
            continue;
        }
        if let Some(c) = match_counter(lcx, (b, k), seen_keys) {
            seen_keys.insert(lcx.cx.facts.key_of(c.addr));
            out.push(c);
        }
    }
}

// TRLC-LINKS: REQ-TC-613
/// Checks whether `store addr, c_next` at `(up_blk, store_idx)` is an exact event-resettable
/// counter whose every alias in `lcx.info.body` is a post-store read.
fn match_counter(
    lcx: &LoopCx,
    (up_blk, store_idx): (usize, usize),
    seen_keys: &BTreeSet<(crate::opt::Root, i64)>,
) -> Option<Counter> {
    let st = &lcx.cx.f.blocks[up_blk].insts[store_idx];
    let (addr, c_next) = (st.args[0], st.args[1]);
    if lcx.cx.f.ty(c_next) != Type::I32 || !dom_blk(lcx.cx, addr, lcx.info.pre) {
        return None;
    }
    if seen_keys.contains(&lcx.cx.facts.key_of(addr)) {
        return None;
    }
    let rm = match_reset_select(lcx.cx, (up_blk, store_idx), c_next)?;
    let (inc_idx, c_old) = match_inc(lcx.cx, (up_blk, rm.sel_idx), rm.c_inc)?;
    let load_idx = match_old_load(lcx.cx, (up_blk, inc_idx), (c_old, addr))?;
    let site = UpdateSite {
        addr,
        blk: up_blk,
        load_idx,
        store_idx,
    };
    let reads = check_loop_accesses(lcx, &site)?;
    let inc_escaped = check_inc_uses(lcx.cx, &rm, (c_next, up_blk))?;
    Some(Counter {
        addr,
        up_blk,
        c_old,
        c_inc: rm.c_inc,
        c_next,
        cond: rm.cond,
        inc_escaped,
        reads,
    })
}

// TRLC-LINKS: REQ-TC-613
/// Matches single-use `c_next = select cond, 0, c_inc` in `up_blk` before `store_idx`, where
/// `cond` implies a cold event flag `flag`.
fn match_reset_select(
    cx: &Cx,
    (up_blk, store_idx): (usize, usize),
    c_next: Value,
) -> Option<ResetMatch> {
    if cx.uses.get(&c_next).map(Vec::len) != Some(1) {
        return None;
    }
    let sel_idx = cx.f.blocks[up_blk].insts[..store_idx]
        .iter()
        .position(|i| i.result == Some(c_next))?;
    let si = &cx.f.blocks[up_blk].insts[sel_idx];
    if si.op != Opcode::Select || !is_int_const(&cx.defs, si.args[1], 0) {
        return None;
    }
    let (cond, c_inc) = (si.args[0], si.args[2]);
    let flag = cx.cold_ops.implying(cx.f, cond)?;
    Some(ResetMatch {
        sel_idx,
        cond,
        flag,
        c_inc,
    })
}

// TRLC-LINKS: REQ-TC-613
/// Matches `c_inc = add c_old, 1` in `up_blk` before `sel_idx`.
fn match_inc(cx: &Cx, (up_blk, sel_idx): (usize, usize), c_inc: Value) -> Option<(usize, Value)> {
    let di = *cx.defs.get(&c_inc)?;
    if di.op != Opcode::Add || di.flags.sat || di.ty != Some(Type::I32) {
        return None;
    }
    let c_old = if is_int_const(&cx.defs, di.args[1], 1) {
        di.args[0]
    } else if is_int_const(&cx.defs, di.args[0], 1) {
        di.args[1]
    } else {
        return None;
    };
    let inc_idx = cx.f.blocks[up_blk].insts[..sel_idx]
        .iter()
        .position(|i| i.result == Some(c_inc))?;
    Some((inc_idx, c_old))
}

// TRLC-LINKS: REQ-TC-613
/// Finds `c_old = load addr` (single-use) in `up_blk` before `inc_idx`.
fn match_old_load(
    cx: &Cx,
    (up_blk, inc_idx): (usize, usize),
    (c_old, addr): (Value, Value),
) -> Option<usize> {
    if cx.uses.get(&c_old).map(Vec::len) != Some(1) {
        return None;
    }
    let load_idx = cx.f.blocks[up_blk].insts[..inc_idx]
        .iter()
        .position(|i| i.result == Some(c_old))?;
    let li = &cx.f.blocks[up_blk].insts[load_idx];
    let load_ok = li.op == Opcode::Load && !li.flags.vol;
    let addr_ok = li.ty == Some(Type::I32) && cx.facts.key_of(li.args[0]) == cx.facts.key_of(addr);
    (load_ok && addr_ok).then_some(load_idx)
}

// TRLC-LINKS: REQ-TC-613
/// Verifies every memory access in `lcx.info.body` either is disjoint from `site.addr` or is
/// `load_idx`, `store_idx`, or a post-store `i32` load of `site.addr`; returns those read
/// results.
fn check_loop_accesses(lcx: &LoopCx, site: &UpdateSite) -> Option<Vec<(usize, Value)>> {
    let mut reads = Vec::new();
    for &b in &lcx.info.body {
        check_block_accesses(lcx, site, (b, &mut reads))?;
    }
    Some(reads)
}

// TRLC-LINKS: REQ-TC-613
/// Checks all memory accesses in block `b` against `site`, appending post-store reads.
fn check_block_accesses(
    lcx: &LoopCx,
    site: &UpdateSite,
    (b, reads): (usize, &mut Vec<(usize, Value)>),
) -> Option<()> {
    for (k, i) in lcx.cx.f.blocks[b].insts.iter().enumerate() {
        if let Some(r) = classify_access(lcx.cx, site, (b, k, i))? {
            reads.push((b, r));
        }
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-613
/// Classifies instruction `(b, k, i)` relative to `site`: `Some(Some(r))` for a valid
/// post-store read, `Some(None)` for unrelated/disjoint/self accesses, `None` on conflict.
fn classify_access(
    cx: &Cx,
    site: &UpdateSite,
    (b, k, i): (usize, usize, &Inst),
) -> Option<Option<Value>> {
    let Some((a, ty, is_st)) = mem_access(cx.f, i) else {
        return Some(None);
    };
    if is_self_or_disjoint(cx, site, (b, k, a, ty)) {
        return Some(None);
    }
    let valid_read = !is_st && ty == Type::I32;
    let same_after =
        cx.facts.key_of(a) == cx.facts.key_of(site.addr) && is_after_store(cx, site, (b, k));
    (valid_read && same_after).then_some(Some(i.result?))
}

// TRLC-LINKS: REQ-TC-613
/// Extracts `(addr, ty, is_store)` for a load or store instruction.
fn mem_access(f: &Function, i: &Inst) -> Option<(Value, Type, bool)> {
    match i.op {
        Opcode::Load => Some((i.args[0], i.ty?, false)),
        Opcode::Store => Some((i.args[0], f.ty(i.args[1]), true)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-613
/// Whether access `(b, k, a, ty)` is `site`'s own load/store or provably disjoint from it.
fn is_self_or_disjoint(
    cx: &Cx,
    site: &UpdateSite,
    (b, k, a, ty): (usize, usize, Value, Type),
) -> bool {
    let is_self = (b, k) == (site.blk, site.load_idx) || (b, k) == (site.blk, site.store_idx);
    is_self
        || cx
            .facts
            .disjoint((&Assumed::new(), 0), (site.addr, Type::I32), (a, ty))
}

// TRLC-LINKS: REQ-TC-613
/// Whether `(b, k)` executes strictly after `site.store_idx` in `site.blk`.
fn is_after_store(cx: &Cx, site: &UpdateSite, (b, k): (usize, usize)) -> bool {
    if b == site.blk {
        k > site.store_idx
    } else {
        dominates(&cx.idom, Block(site.blk as u32), Block(b as u32))
    }
}

// TRLC-LINKS: REQ-TC-613
/// Verifies that every use of `rm.c_inc` other than `c_next` lies inside a block guarded by
/// the same event flag `rm.flag`; returns whether any such use exists.
fn check_inc_uses(cx: &Cx, rm: &ResetMatch, (c_next, up_blk): (Value, ValueOrBlk)) -> Option<bool> {
    let us = cx.uses.get(&rm.c_inc)?;
    let mut escaped = false;
    for &(ub, uk) in us {
        if is_sel_use(cx, (ub, uk), (up_blk, c_next)) {
            continue;
        }
        if ub == up_blk || !guarded_by_flag(cx, ub, (rm.cond, rm.flag)) {
            return None;
        }
        escaped = true;
    }
    Some(escaped)
}

/// Alias for block index used in tuples with a [`Value`].
type ValueOrBlk = usize;

// TRLC-LINKS: REQ-TC-613
/// Whether use `(ub, uk)` is the defining instruction of `c_next` inside `up_blk`.
fn is_sel_use(cx: &Cx, (ub, uk): (usize, usize), (up_blk, c_next): (usize, Value)) -> bool {
    let in_blk = ub == up_blk && uk != usize::MAX;
    in_blk && cx.f.blocks[ub].insts[uk].result == Some(c_next)
}

// TRLC-LINKS: REQ-TC-613
/// Whether every path to block `ub` passes through the true edge of a `cbr` whose condition
/// is `cond` or implies `flag` (strictly single-predecessor guard target dominating `ub`).
fn guarded_by_flag(cx: &Cx, ub: usize, (cond, flag): (Value, Value)) -> bool {
    for (bi, b) in cx.f.blocks.iter().enumerate() {
        let Term::CondBr(c, t, _) = &b.term else {
            continue;
        };
        let tb = t.block.0 as usize;
        let dom =
            cx.preds[tb].len() == 1 && dominates(&cx.idom, Block(tb as u32), Block(ub as u32));
        let same = *c == cond || same_ne_flag(cx, *c, flag);
        if dom && same && bi != tb {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-613
/// Whether `c` is `cmp.ne flag, 0`.
fn same_ne_flag(cx: &Cx, c: Value, flag: Value) -> bool {
    let Some(i) = cx.defs.get(&c) else {
        return false;
    };
    let is_ne = i.op == Opcode::Cmp && matches!(i.imm, Imm::Cond(Cond::Ne));
    let lhs_ok = i.args.first() == Some(&flag);
    let rhs_zero = i.args.get(1).is_some_and(|z| is_int_const(&cx.defs, *z, 0));
    is_ne && lhs_ok && rhs_zero
}

// TRLC-LINKS: REQ-TC-613
/// Finds all rebaseable SSA loop-carried (header-parameter) counters in `lcx.info`.
fn collect_reg_counters(
    lcx: &LoopCx,
    used_keys: &BTreeSet<(crate::opt::Root, i64)>,
) -> Vec<RegCounter> {
    let mut seen_keys = used_keys.clone();
    let mut out = Vec::new();
    let params = &lcx.cx.f.blocks[lcx.info.header].params;
    for (p_idx, &param) in params.iter().enumerate() {
        let Some(mut rc) = match_reg_counter(lcx, p_idx, param) else {
            continue;
        };
        dedup_reg_home(&lcx.cx.facts, &mut seen_keys, &mut rc);
        out.push(rc);
    }
    out
}

// TRLC-LINKS: REQ-TC-613
/// Clears `rc.home` if another counter in the same loop already claimed the same address key.
fn dedup_reg_home(
    facts: &AddrFacts,
    seen_keys: &mut BTreeSet<(crate::opt::Root, i64)>,
    rc: &mut RegCounter,
) {
    if let Some(addr) = rc.home {
        if !seen_keys.insert(facts.key_of(addr)) {
            rc.home = None;
        }
    }
}

/// Identified entry/latch/update-block site of an SSA counter candidate.
struct RegSite {
    entry_val: Value,
    c_next: Value,
    up_blk: usize,
}

// TRLC-LINKS: REQ-TC-613
/// Validates header parameter `param` at `p_idx` has a valid loop-dominating update site.
fn match_reg_site(lcx: &LoopCx, p_idx: usize, param: Value) -> Option<RegSite> {
    let cx = lcx.cx;
    if param == lcx.info.iv || cx.f.ty(param) != Type::I32 {
        return None;
    }
    let entry_val = single_edge_arg(&cx.f.blocks[lcx.info.pre], lcx.info.header, p_idx)?;
    let c_next = single_edge_arg(&cx.f.blocks[lcx.info.latch], lcx.info.header, p_idx)?;
    let up_blk = *cx.def_blk.get(&c_next)?;
    let in_body = c_next != param && up_blk != lcx.info.header && lcx.info.body.contains(&up_blk);
    let dom = dominates(&cx.idom, Block(up_blk as u32), Block(lcx.info.latch as u32));
    (in_body && dom).then_some(RegSite {
        entry_val,
        c_next,
        up_blk,
    })
}

// TRLC-LINKS: REQ-TC-613
/// Checks whether header parameter `param` at `p_idx` is an event-resettable `i32` counter.
fn match_reg_counter(lcx: &LoopCx, p_idx: usize, param: Value) -> Option<RegCounter> {
    let cx = lcx.cx;
    let site = match_reg_site(lcx, p_idx, param)?;
    let rm = match_reg_reset_select(cx, site.up_blk, site.c_next)?;
    let (inc_idx, c_old) = match_inc(cx, (site.up_blk, rm.sel_idx), rm.c_inc)?;
    let param_ok = c_old == param && param_only_used_at_inc(lcx, param, (site.up_blk, inc_idx));
    let body_ok = all_uses_in_body(lcx, site.c_next) && all_uses_in_body(lcx, rm.c_inc);
    if !(param_ok && body_ok) {
        return None;
    }
    let inc_escaped = check_inc_uses(cx, &rm, (site.c_next, site.up_blk))?;
    let home = find_disjoint_home(lcx, site.entry_val);
    Some(RegCounter {
        p_idx,
        param,
        entry_val: site.entry_val,
        home,
        up_blk: site.up_blk,
        c_inc: rm.c_inc,
        c_next: site.c_next,
        cond: rm.cond,
        inc_escaped,
    })
}

// TRLC-LINKS: REQ-TC-613
/// Returns `Some(addr)` when `entry_val` is a non-volatile `i32` load from `addr` in
/// `lcx.info.pre` (dominating `pre`), with no conflicting store after it in `pre` and every
/// memory access inside `lcx.info.body` provably disjoint from `(addr, i32)`.
fn find_disjoint_home(lcx: &LoopCx, entry_val: Value) -> Option<Value> {
    let cx = lcx.cx;
    let li = *cx.defs.get(&entry_val)?;
    if li.op != Opcode::Load || li.flags.vol || li.ty != Some(Type::I32) {
        return None;
    }
    let addr = li.args[0];
    let db = *cx.def_blk.get(&entry_val)?;
    if db != lcx.info.pre || !dom_blk(cx, addr, lcx.info.pre) {
        return None;
    }
    let load_pos = cx.f.blocks[db]
        .insts
        .iter()
        .position(|i| i.result == Some(entry_val))?;
    let empty = Assumed::new();
    let pre_clean = cx.f.blocks[db].insts[load_pos + 1..]
        .iter()
        .all(|i| pre_inst_disjoint(cx, (&empty, addr), i));
    let body_clean = lcx
        .info
        .body
        .iter()
        .all(|&b| body_blk_disjoint(cx, (&empty, addr), b));
    (pre_clean && body_clean).then_some(addr)
}

// TRLC-LINKS: REQ-TC-613
/// Whether instruction `i` after the entry load in `pre` cannot alias `(addr, i32)`.
fn pre_inst_disjoint(cx: &Cx, (empty, addr): (&Assumed, Value), i: &Inst) -> bool {
    match i.op {
        Opcode::Store => {
            !i.flags.vol
                && cx.facts.disjoint(
                    (empty, 0),
                    (addr, Type::I32),
                    (i.args[0], cx.f.ty(i.args[1])),
                )
        }
        Opcode::Call => i.flags.nomem,
        o => !o.has_side_effects(),
    }
}

// TRLC-LINKS: REQ-TC-613
/// Whether every memory access in loop block `b` is non-volatile and disjoint from `(addr,
/// i32)`.
fn body_blk_disjoint(cx: &Cx, (empty, addr): (&Assumed, Value), b: usize) -> bool {
    cx.f.blocks[b].insts.iter().all(|i| {
        let Some((a, ty, _)) = mem_access(cx.f, i) else {
            return true;
        };
        !i.flags.vol && cx.facts.disjoint((empty, 0), (addr, Type::I32), (a, ty))
    })
}

// TRLC-LINKS: REQ-TC-613
/// Matches `c_next = select cond, 0, c_inc` in `up_blk` where `cond` implies a cold flag.
fn match_reg_reset_select(cx: &Cx, up_blk: usize, c_next: Value) -> Option<ResetMatch> {
    let sel_idx = cx.f.blocks[up_blk]
        .insts
        .iter()
        .position(|i| i.result == Some(c_next))?;
    let si = &cx.f.blocks[up_blk].insts[sel_idx];
    if si.op != Opcode::Select || !is_int_const(&cx.defs, si.args[1], 0) {
        return None;
    }
    let (cond, c_inc) = (si.args[0], si.args[2]);
    let flag = cx.cold_ops.implying(cx.f, cond)?;
    Some(ResetMatch {
        sel_idx,
        cond,
        flag,
        c_inc,
    })
}

// TRLC-LINKS: REQ-TC-613
/// Whether every in-body use of `param` is the counter increment at `(up_blk, inc_idx)`.
fn param_only_used_at_inc(lcx: &LoopCx, param: Value, (up_blk, inc_idx): (usize, usize)) -> bool {
    let Some(us) = lcx.cx.uses.get(&param) else {
        return false;
    };
    us.iter()
        .filter(|(ub, _)| lcx.info.body.contains(ub))
        .all(|&u| u == (up_blk, inc_idx))
}

// TRLC-LINKS: REQ-TC-613
/// Drops any counter whose condition is defined at or after its update block's post-read
/// split point (preventing SSA dominance violations when two counters share a block).
fn filter_cands(cx: &Cx, mut cands: LoopCands) -> LoopCands {
    let mut split_by_blk: BTreeMap<usize, usize> = BTreeMap::new();
    for c in &cands.mem {
        let p = first_post_read_pos(&cx.f.blocks[c.up_blk].insts, c.up_blk, &[c]);
        split_by_blk
            .entry(c.up_blk)
            .and_modify(|s| *s = (*s).min(p))
            .or_insert(p);
    }
    for rc in &cands.reg {
        let rm: BTreeSet<Value> = [rc.c_inc, rc.c_next].into_iter().collect();
        let p = first_reg_read_pos(&cx.f.blocks[rc.up_blk].insts, &[rc], &rm);
        split_by_blk
            .entry(rc.up_blk)
            .and_modify(|s| *s = (*s).min(p))
            .or_insert(p);
    }
    let cond_ok = |up_blk: usize, cond: Value| {
        let split = *split_by_blk.get(&up_blk).unwrap_or(&usize::MAX);
        if split == usize::MAX {
            return true;
        }
        cx.f.blocks[up_blk]
            .insts
            .iter()
            .position(|i| i.result == Some(cond))
            .is_none_or(|k| k < split)
    };
    cands.mem.retain(|c| cond_ok(c.up_blk, c.cond));
    cands.reg.retain(|rc| cond_ok(rc.up_blk, rc.cond));
    cands
}

// TRLC-LINKS: REQ-TC-613
/// Whether every use of `v` lies inside `lcx.info.body`.
fn all_uses_in_body(lcx: &LoopCx, v: Value) -> bool {
    lcx.cx
        .uses
        .get(&v)
        .is_none_or(|us| us.iter().all(|(ub, _)| lcx.info.body.contains(ub)))
}

// TRLC-LINKS: REQ-TC-613
/// Applies counter rebasing to all memory and SSA counters in `cands` for loop `info`.
fn apply_loop(f: &mut Function, info: &LoopInfo, cands: LoopCands) {
    let i_step = hoist_iv_step(f, info);
    let mem_addrs = collect_mem_addrs(&cands);
    init_reg_pre(f, info, &cands.reg);
    let ran = (!mem_addrs.is_empty()).then(|| insert_pre_init(f, info, &mem_addrs));
    let exit = ExitRestore {
        info,
        reg: &cands.reg,
        ran,
    };
    insert_exit_restore(f, &exit, &mem_addrs);
    rewrite_reads(f, &cands.mem, i_step);
    rewrite_updates(f, (info, i_step), &cands);
    strip_homed_params(f, info, &cands.reg);
}

// TRLC-LINKS: REQ-TC-613
/// All memory addresses needing `ran`-guarded pre-init and exit-restore (`mem` counters plus
/// home-backed `reg` counters).
fn collect_mem_addrs(cands: &LoopCands) -> Vec<Value> {
    let mut addrs: Vec<Value> = cands.mem.iter().map(|c| c.addr).collect();
    addrs.extend(cands.reg.iter().filter_map(|rc| rc.home));
    addrs
}

// TRLC-LINKS: REQ-TC-613
/// Rebases pure-SSA counter entry arguments on `info.pre -> info.header` to `0 - entry_val`.
fn init_reg_pre(f: &mut Function, info: &LoopInfo, reg: &[RegCounter]) {
    let ssa: Vec<&RegCounter> = reg.iter().filter(|rc| rc.home.is_none()).collect();
    if ssa.is_empty() {
        return;
    }
    let zero = f.new_value(Type::I32);
    f.blocks[info.pre].insts.push(i32_const(zero, 0));
    let mut updates = Vec::with_capacity(ssa.len());
    for rc in ssa {
        let base_init = f.new_value(Type::I32);
        f.blocks[info.pre]
            .insts
            .push(sub_i32(base_init, zero, rc.entry_val));
        updates.push((rc.p_idx, base_init));
    }
    set_edge_args(&mut f.blocks[info.pre], info.header, &updates);
}

// TRLC-LINKS: REQ-TC-613
/// Moves `info.i_inc = add iv, 1` to the start of `info.body_entry` so it dominates all
/// body blocks without adding any extra increment.
fn hoist_iv_step(f: &mut Function, info: &LoopInfo) -> Value {
    let src = info.i_inc_blk;
    if let Some(pos) = f.blocks[src]
        .insts
        .iter()
        .position(|i| i.result == Some(info.i_inc))
    {
        let inst = f.blocks[src].insts.remove(pos);
        f.blocks[info.body_entry].insts.insert(0, inst);
    }
    info.i_inc
}

// TRLC-LINKS: REQ-TC-613
/// Splits `info.pre` with `ran = cmp.lt 0, bound` so `pre_init` writes `0 - load(addr)` into
/// each counter address only when the loop executes at least once.
fn insert_pre_init(f: &mut Function, info: &LoopInfo, addrs: &[Value]) -> Value {
    let orig_term = std::mem::replace(&mut f.blocks[info.pre].term, Term::Unreachable);
    let orig_prob = f.blocks[info.pre].prob.take();
    let zero = f.new_value(Type::I32);
    let ran = f.new_value(Type::I1);
    f.blocks[info.pre].insts.push(i32_const(zero, 0));
    f.blocks[info.pre].insts.push(Inst {
        result: Some(ran),
        ty: Some(Type::I1),
        op: Opcode::Cmp,
        flags: Flags::default(),
        imm: Imm::Cond(Cond::Lt),
        args: vec![zero, info.bound],
    });
    let pre_init = f.add_block().0 as usize;
    let pre_join = f.add_block().0 as usize;
    f.blocks[info.pre].term = Term::CondBr(ran, plain_tgt(pre_init), plain_tgt(pre_join));
    for &addr in addrs {
        let old = f.new_value(Type::I32);
        let base = f.new_value(Type::I32);
        f.blocks[pre_init].insts.push(load_i32(old, addr));
        f.blocks[pre_init].insts.push(sub_i32(base, zero, old));
        f.blocks[pre_init].insts.push(store_i32(addr, base));
    }
    f.blocks[pre_init].term = Term::Br(plain_tgt(pre_join));
    f.blocks[pre_join].term = orig_term;
    f.blocks[pre_join].prob = orig_prob;
    ran
}

// TRLC-LINKS: REQ-TC-613
/// Inserts exit restoration on `exit.info.header`'s exit edge: restores pure-SSA counters
/// `iv - param`, restores memory/home-backed counters under `exit.ran`, and reloads
/// home-backed counters for outside-loop uses.
fn insert_exit_restore(f: &mut Function, exit: &ExitRestore, mem_addrs: &[Value]) {
    let Term::CondBr(c_loop, t_body, mut t_exit) = f.blocks[exit.info.header].term.clone() else {
        return;
    };
    let exit_chk = f.add_block().0 as usize;
    f.blocks[exit.info.header].term = Term::CondBr(c_loop, t_body, plain_tgt(exit_chk));
    restore_ssa_exits(f, (exit, exit_chk), &mut t_exit);
    let Some(ran) = exit.ran else {
        f.blocks[exit_chk].term = Term::Br(t_exit);
        return;
    };
    let exit_do = f.add_block().0 as usize;
    let has_homed = exit.reg.iter().any(|rc| rc.home.is_some());
    if has_homed {
        let exit_done = f.add_block().0 as usize;
        f.blocks[exit_chk].term = Term::CondBr(ran, plain_tgt(exit_do), plain_tgt(exit_done));
        emit_mem_exit_restores(
            f,
            (exit.info.iv, exit_do),
            (mem_addrs, plain_tgt(exit_done)),
        );
        reload_homed_exits(f, (exit, exit_chk, exit_do, exit_done), &mut t_exit);
        f.blocks[exit_done].term = Term::Br(t_exit);
    } else {
        f.blocks[exit_chk].term = Term::CondBr(ran, plain_tgt(exit_do), t_exit.clone());
        emit_mem_exit_restores(f, (exit.info.iv, exit_do), (mem_addrs, t_exit));
    }
}

// TRLC-LINKS: REQ-TC-613
/// Emits `cnt = iv - rc.param` in `exit_chk` for pure-SSA counters and substitutes
/// outside-loop uses of `rc.param`.
fn restore_ssa_exits(
    f: &mut Function,
    (exit, exit_chk): (&ExitRestore, usize),
    t_exit: &mut Target,
) {
    let mut subst = BTreeMap::new();
    for rc in exit.reg.iter().filter(|rc| rc.home.is_none()) {
        let cnt = f.new_value(Type::I32);
        f.blocks[exit_chk]
            .insts
            .push(sub_i32(cnt, exit.info.iv, rc.param));
        subst.insert(rc.param, cnt);
    }
    apply_exit_subst(f, (&exit.info.body, &[exit_chk]), (t_exit, &subst));
}

// TRLC-LINKS: REQ-TC-613
/// Reloads each home-backed counter from its restored memory home in `exit_done` and
/// substitutes outside-loop uses of `rc.param`.
fn reload_homed_exits(
    f: &mut Function,
    (exit, exit_chk, exit_do, exit_done): (&ExitRestore, usize, usize, usize),
    t_exit: &mut Target,
) {
    let mut subst = BTreeMap::new();
    for rc in exit.reg {
        let Some(addr) = rc.home else {
            continue;
        };
        let val = f.new_value(Type::I32);
        f.blocks[exit_done].insts.push(load_i32(val, addr));
        subst.insert(rc.param, val);
    }
    let skip = [exit_chk, exit_do, exit_done];
    apply_exit_subst(f, (&exit.info.body, &skip), (t_exit, &subst));
}

// TRLC-LINKS: REQ-TC-613
/// Applies exit parameter substitutions to `t_exit.args` and all blocks outside `body` and
/// `skip`.
fn apply_exit_subst(
    f: &mut Function,
    (body, skip): (&BTreeSet<usize>, &[usize]),
    (t_exit, subst): (&mut Target, &BTreeMap<Value, Value>),
) {
    if subst.is_empty() {
        return;
    }
    subst_target_args(t_exit, subst);
    subst_outside_blocks(f, (body, skip), subst);
}

// TRLC-LINKS: REQ-TC-613
/// Rewrites arguments on target `t_exit` according to `subst`.
fn subst_target_args(t_exit: &mut Target, subst: &BTreeMap<Value, Value>) {
    for a in &mut t_exit.args {
        if let Some(&v) = subst.get(a) {
            *a = v;
        }
    }
}

// TRLC-LINKS: REQ-TC-613
/// Substitutes values in every block outside `body` and `skip`.
fn subst_outside_blocks(
    f: &mut Function,
    (body, skip): (&BTreeSet<usize>, &[usize]),
    subst: &BTreeMap<Value, Value>,
) {
    for (bi, b) in f.blocks.iter_mut().enumerate() {
        if !skip.contains(&bi) && !body.contains(&bi) {
            loopcopy::subst_in(b, subst);
        }
    }
}

// TRLC-LINKS: REQ-TC-613
/// Emits `store addr, iv - load(addr)` for each memory counter address in `exit_do`.
fn emit_mem_exit_restores(
    f: &mut Function,
    (iv, exit_do): (Value, usize),
    (mem_addrs, next): (&[Value], Target),
) {
    for &addr in mem_addrs {
        let bval = f.new_value(Type::I32);
        let cnt = f.new_value(Type::I32);
        f.blocks[exit_do].insts.push(load_i32(bval, addr));
        f.blocks[exit_do].insts.push(sub_i32(cnt, iv, bval));
        f.blocks[exit_do].insts.push(store_i32(addr, cnt));
    }
    f.blocks[exit_do].term = Term::Br(next);
}

// TRLC-LINKS: REQ-TC-613
/// Rewrites every post-store `r = load addr` inside the loop body to `b = load addr; r = sub
/// i_step, b`.
fn rewrite_reads(f: &mut Function, cands: &[Counter], i_step: Value) {
    let mut by_blk: BTreeMap<usize, BTreeMap<Value, Value>> = BTreeMap::new();
    for c in cands {
        for &(b, r) in &c.reads {
            by_blk.entry(b).or_default().insert(r, c.addr);
        }
    }
    for (b, map) in by_blk {
        rewrite_block_reads(f, (b, i_step), &map);
    }
}

// TRLC-LINKS: REQ-TC-613
/// Rewrites post-store counter loads in a single block `b`.
fn rewrite_block_reads(
    f: &mut Function,
    (b, i_step): (usize, Value),
    map: &BTreeMap<Value, Value>,
) {
    let old = std::mem::take(&mut f.blocks[b].insts);
    let mut out = Vec::with_capacity(old.len() + map.len());
    for inst in old {
        if let Some((r, addr)) = inst.result.and_then(|r| map.get(&r).map(|&a| (r, a))) {
            let bval = f.new_value(Type::I32);
            out.push(load_i32(bval, addr));
            out.push(sub_i32(r, i_step, bval));
        } else {
            out.push(inst);
        }
    }
    f.blocks[b].insts = out;
}

// TRLC-LINKS: REQ-TC-613
/// Removes each counter's per-sample update from `up_blk`, emits `cbr.p50 cond` cold reset
/// blocks, and rewrites latch back-edges and post-update reads of SSA counters.
fn rewrite_updates(f: &mut Function, (info, i_step): (&LoopInfo, Value), cands: &LoopCands) {
    let mut by_blk: BTreeMap<usize, BlockBatch> = BTreeMap::new();
    for c in &cands.mem {
        by_blk
            .entry(c.up_blk)
            .or_insert_with(|| BlockBatch {
                mem: Vec::new(),
                reg: Vec::new(),
            })
            .mem
            .push(c);
    }
    for rc in &cands.reg {
        by_blk
            .entry(rc.up_blk)
            .or_insert_with(|| BlockBatch {
                mem: Vec::new(),
                reg: Vec::new(),
            })
            .reg
            .push(rc);
    }
    let mut tail_blk: BTreeMap<usize, usize> = BTreeMap::new();
    let mut reg_bases: Vec<(&RegCounter, Option<Value>)> = Vec::new();
    for (up_blk, batch) in by_blk {
        let (end_blk, bases) = rewrite_block_updates(f, (up_blk, i_step), &batch);
        tail_blk.insert(up_blk, end_blk);
        reg_bases.extend(bases);
    }
    let latch_blk = *tail_blk.get(&info.latch).unwrap_or(&info.latch);
    finish_reg_rewrites(f, (info.header, latch_blk, i_step), &reg_bases);
}

// TRLC-LINKS: REQ-TC-613
/// Strips old updates in `up_blk`, chains cold reset blocks for `batch`, and appends
/// post-read instructions after the resets; returns `(final_block, reg_base_pairs)`.
fn rewrite_block_updates<'a>(
    f: &mut Function,
    (up_blk, i_step): (usize, Value),
    batch: &BlockBatch<'a>,
) -> (usize, Vec<(&'a RegCounter, Option<Value>)>) {
    let old = std::mem::take(&mut f.blocks[up_blk].insts);
    let (head, tail) = partition_update_insts(old, up_blk, batch);
    f.blocks[up_blk].insts = head;
    let orig_term = std::mem::replace(&mut f.blocks[up_blk].term, Term::Unreachable);
    let orig_prob = f.blocks[up_blk].prob.take();
    let mut cur_blk = up_blk;
    for &c in &batch.mem {
        cur_blk = emit_cold_reset(
            f,
            (cur_blk, i_step),
            (c.addr, c.cond, c.c_inc, c.inc_escaped),
        );
    }
    let mut reg_bases = Vec::with_capacity(batch.reg.len());
    for &rc in &batch.reg {
        if let Some(addr) = rc.home {
            cur_blk = emit_cold_reset(
                f,
                (cur_blk, i_step),
                (addr, rc.cond, rc.c_inc, rc.inc_escaped),
            );
            reg_bases.push((rc, None));
        } else {
            let (next_blk, base_next) = emit_reg_cold_reset(f, (cur_blk, i_step), rc);
            cur_blk = next_blk;
            reg_bases.push((rc, Some(base_next)));
        }
    }
    f.blocks[cur_blk].insts.extend(tail);
    f.blocks[cur_blk].term = orig_term;
    f.blocks[cur_blk].prob = orig_prob;
    (cur_blk, reg_bases)
}

// TRLC-LINKS: REQ-TC-613
/// Drops removed counter update instructions and splits remaining instructions into `(head,
/// tail)` at the earliest post-store memory read or post-select SSA counter read in `up_blk`.
fn partition_update_insts(
    old: Vec<Inst>,
    up_blk: usize,
    batch: &BlockBatch,
) -> (Vec<Inst>, Vec<Inst>) {
    let mut remove_vals: BTreeSet<Value> = batch
        .mem
        .iter()
        .flat_map(|c| [c.c_old, c.c_inc, c.c_next])
        .collect();
    for rc in &batch.reg {
        remove_vals.insert(rc.c_inc);
        remove_vals.insert(rc.c_next);
    }
    let remove_stores: BTreeSet<Value> = batch.mem.iter().map(|c| c.c_next).collect();
    let split_at = first_post_read_pos(&old, up_blk, &batch.mem).min(first_reg_read_pos(
        &old,
        &batch.reg,
        &remove_vals,
    ));
    let (mut head, mut tail) = (Vec::with_capacity(old.len()), Vec::new());
    for (k, inst) in old.into_iter().enumerate() {
        let drop_val = inst.result.is_some_and(|r| remove_vals.contains(&r));
        let drop_st = inst.op == Opcode::Store && remove_stores.contains(&inst.args[1]);
        if drop_val || drop_st {
            continue;
        }
        if k >= split_at {
            tail.push(inst);
        } else {
            head.push(inst);
        }
    }
    (head, tail)
}

// TRLC-LINKS: REQ-TC-613
/// Earliest remaining instruction index in `old` reading any SSA counter's `c_next`.
fn first_reg_read_pos(old: &[Inst], reg: &[&RegCounter], removed: &BTreeSet<Value>) -> usize {
    if reg.is_empty() {
        return usize::MAX;
    }
    let c_nexts: BTreeSet<Value> = reg.iter().map(|rc| rc.c_next).collect();
    old.iter()
        .enumerate()
        .find(|(_, i)| {
            !i.result.is_some_and(|r| removed.contains(&r))
                && i.args.iter().any(|a| c_nexts.contains(a))
        })
        .map_or(usize::MAX, |(k, _)| k)
}

// TRLC-LINKS: REQ-TC-613
/// Instruction index in `old` before the earliest rewritten post-store read in `up_blk`.
fn first_post_read_pos(old: &[Inst], up_blk: usize, list: &[&Counter]) -> usize {
    let up_reads: BTreeSet<Value> = list
        .iter()
        .flat_map(|c| {
            c.reads
                .iter()
                .filter(|(b, _)| *b == up_blk)
                .map(|(_, r)| *r)
        })
        .collect();
    if up_reads.is_empty() {
        return usize::MAX;
    }
    old.iter()
        .position(|i| i.result.is_some_and(|r| up_reads.contains(&r)))
        .unwrap_or(old.len())
        .saturating_sub(1)
}

// TRLC-LINKS: REQ-TC-613
/// Appends `cbr.p50 cond, reset, cont` to `cur_blk`, computing `c_inc` (if escaped) and
/// storing `i_step` into `addr` in `reset`, and returns `cont`.
fn emit_cold_reset(
    f: &mut Function,
    (cur_blk, i_step): (usize, Value),
    (addr, cond, c_inc, inc_escaped): (Value, Value, Value, bool),
) -> usize {
    let reset = f.add_block().0 as usize;
    let cont = f.add_block().0 as usize;
    let (reset_args, skip_args) = if inc_escaped {
        wire_escaped_inc(f, (cur_blk, reset, cont), (addr, c_inc, i_step))
    } else {
        (Vec::new(), Vec::new())
    };
    f.blocks[reset].insts.push(store_i32(addr, i_step));
    f.blocks[reset].term = Term::Br(Target {
        block: Block(cont as u32),
        args: reset_args,
    });
    f.blocks[cur_blk].prob = Some(50);
    f.blocks[cur_blk].term = Term::CondBr(
        cond,
        plain_tgt(reset),
        Target {
            block: Block(cont as u32),
            args: skip_args,
        },
    );
    cont
}

// TRLC-LINKS: REQ-TC-613
/// Computes `c_inc = i_step - load(addr)` inside `reset` and threads it to `cont`.
fn wire_escaped_inc(
    f: &mut Function,
    (cur_blk, reset, cont): (usize, usize, usize),
    (addr, c_inc, i_step): (Value, Value, Value),
) -> (Vec<Value>, Vec<Value>) {
    let old_b = f.new_value(Type::I32);
    let c_inc_new = f.new_value(Type::I32);
    f.blocks[reset].insts.push(load_i32(old_b, addr));
    f.blocks[reset]
        .insts
        .push(sub_i32(c_inc_new, i_step, old_b));
    let zero = f.new_value(Type::I32);
    f.blocks[cur_blk].insts.push(i32_const(zero, 0));
    let p = f.add_param(Block(cont as u32), Type::I32);
    let subst: BTreeMap<Value, Value> = [(c_inc, p)].into_iter().collect();
    for b in &mut f.blocks {
        loopcopy::subst_in(b, &subst);
    }
    (vec![c_inc_new], vec![zero])
}

// TRLC-LINKS: REQ-TC-613
/// Appends `cbr.p50 rc.cond, reset, cont` for an SSA counter, threading `base_next` (and
/// `c_inc` when escaped) through `cont`; returns `(cont, base_next)`.
fn emit_reg_cold_reset(
    f: &mut Function,
    (cur_blk, i_step): (usize, Value),
    rc: &RegCounter,
) -> (usize, Value) {
    let reset = f.add_block().0 as usize;
    let cont = f.add_block().0 as usize;
    let base_next = f.add_param(Block(cont as u32), Type::I32);
    let mut reset_args = vec![i_step];
    let mut skip_args = vec![rc.param];
    if rc.inc_escaped {
        let c_inc_new = f.new_value(Type::I32);
        f.blocks[reset]
            .insts
            .push(sub_i32(c_inc_new, i_step, rc.param));
        let zero = f.new_value(Type::I32);
        f.blocks[cur_blk].insts.push(i32_const(zero, 0));
        let p_inc = f.add_param(Block(cont as u32), Type::I32);
        let subst: BTreeMap<Value, Value> = [(rc.c_inc, p_inc)].into_iter().collect();
        for b in &mut f.blocks {
            loopcopy::subst_in(b, &subst);
        }
        reset_args.push(c_inc_new);
        skip_args.push(zero);
    }
    f.blocks[reset].term = Term::Br(Target {
        block: Block(cont as u32),
        args: reset_args,
    });
    f.blocks[cur_blk].prob = Some(50);
    f.blocks[cur_blk].term = Term::CondBr(
        rc.cond,
        plain_tgt(reset),
        Target {
            block: Block(cont as u32),
            args: skip_args,
        },
    );
    (cont, base_next)
}

// TRLC-LINKS: REQ-TC-613
/// Rewires pure-SSA counter latch back-edges to `base_next` and materialises `i_step - base`
/// (from `base_next` or `load home`) at remaining in-loop reads of `rc.c_next`.
fn finish_reg_rewrites(
    f: &mut Function,
    (header, latch_blk, i_step): (usize, usize, Value),
    reg_bases: &[(&RegCounter, Option<Value>)],
) {
    let latch_updates: Vec<(usize, Value)> = reg_bases
        .iter()
        .filter_map(|(rc, b)| b.map(|v| (rc.p_idx, v)))
        .collect();
    if !latch_updates.is_empty() {
        set_edge_args(&mut f.blocks[latch_blk], header, &latch_updates);
    }
    // Clear home-backed slots on latch -> header before rewriting other uses of `rc.c_next`,
    // so `rewrite_homed_reads` does not materialise a dead read for the stripped back-edge.
    let homed_slots: Vec<(usize, Value)> = reg_bases
        .iter()
        .filter(|(rc, _)| rc.home.is_some())
        .map(|(rc, _)| (rc.p_idx, rc.param))
        .collect();
    if !homed_slots.is_empty() {
        set_edge_args(&mut f.blocks[latch_blk], header, &homed_slots);
    }
    for &(rc, base_next) in reg_bases {
        match (rc.home, base_next) {
            (Some(addr), None) => rewrite_homed_reads(f, (rc.c_next, addr, i_step)),
            (None, Some(b)) => rewrite_reg_reads(f, (rc.c_next, b, i_step)),
            _ => {}
        }
    }
}

// TRLC-LINKS: REQ-TC-613
/// Replaces every remaining use of `c_next` in each block with `b = load addr; v = sub
/// i_step, b` placed immediately before its first use in that block.
fn rewrite_homed_reads(f: &mut Function, (c_next, addr, i_step): (Value, Value, Value)) {
    for bi in 0..f.blocks.len() {
        let Some(pos) = first_val_use(&f.blocks[bi], c_next) else {
            continue;
        };
        let bval = f.new_value(Type::I32);
        let v = f.new_value(Type::I32);
        let subst: BTreeMap<Value, Value> = [(c_next, v)].into_iter().collect();
        loopcopy::subst_in(&mut f.blocks[bi], &subst);
        f.blocks[bi].insts.insert(pos, sub_i32(v, i_step, bval));
        f.blocks[bi].insts.insert(pos, load_i32(bval, addr));
    }
}

// TRLC-LINKS: REQ-TC-613
/// Removes header parameters (and matching incoming edge arguments) of home-backed counters.
fn strip_homed_params(f: &mut Function, info: &LoopInfo, reg: &[RegCounter]) {
    let mut idxs: Vec<usize> = reg
        .iter()
        .filter(|rc| rc.home.is_some())
        .map(|rc| rc.p_idx)
        .collect();
    idxs.sort_unstable();
    idxs.reverse();
    let header_blk = Block(info.header as u32);
    for idx in idxs {
        remove_header_param(f, header_blk, idx);
    }
}

// TRLC-LINKS: REQ-TC-613
/// Removes parameter `idx` from `header_blk` and from every incoming edge targeting it.
fn remove_header_param(f: &mut Function, header_blk: Block, idx: usize) {
    f.blocks[header_blk.0 as usize].params.remove(idx);
    for b in &mut f.blocks {
        remove_target_arg(b, header_blk, idx);
    }
}

// TRLC-LINKS: REQ-TC-613
/// Removes argument `idx` from any outgoing edge of `b` targeting `dst`.
fn remove_target_arg(b: &mut BlockData, dst: Block, idx: usize) {
    for t in b.term.targets_mut() {
        if t.block == dst {
            t.args.remove(idx);
        }
    }
}

// TRLC-LINKS: REQ-TC-613
/// Replaces every remaining use of `c_next` in each block with a local `sub i_step,
/// base_next` placed immediately before its first use in that block.
fn rewrite_reg_reads(f: &mut Function, (c_next, base_next, i_step): (Value, Value, Value)) {
    for bi in 0..f.blocks.len() {
        let Some(pos) = first_val_use(&f.blocks[bi], c_next) else {
            continue;
        };
        let v = f.new_value(Type::I32);
        let subst: BTreeMap<Value, Value> = [(c_next, v)].into_iter().collect();
        loopcopy::subst_in(&mut f.blocks[bi], &subst);
        f.blocks[bi]
            .insts
            .insert(pos, sub_i32(v, i_step, base_next));
    }
}

// TRLC-LINKS: REQ-TC-613
/// First instruction index in `b` using `v`, or `Some(b.insts.len())` if only `b.term` uses
/// `v`, or `None` if `b` does not use `v`.
fn first_val_use(b: &BlockData, v: Value) -> Option<usize> {
    if let Some(pos) = b.insts.iter().position(|i| i.args.contains(&v)) {
        return Some(pos);
    }
    b.term.uses().contains(&v).then_some(b.insts.len())
}

// TRLC-LINKS: REQ-TC-613
/// Sets target argument slots `updates` on the unique outgoing edge from `src` to `dst`.
fn set_edge_args(src: &mut BlockData, dst: usize, updates: &[(usize, Value)]) {
    for t in src.term.targets_mut() {
        if t.block.0 as usize == dst {
            apply_slot_updates(t, updates);
        }
    }
}

// TRLC-LINKS: REQ-TC-613
/// Writes `(idx, val)` pairs into `t.args`.
fn apply_slot_updates(t: &mut Target, updates: &[(usize, Value)]) {
    for &(idx, val) in updates {
        t.args[idx] = val;
    }
}

// TRLC-LINKS: REQ-TC-613
/// Whether `l.header`'s exit edge is the only edge leaving `l.body`.
fn single_exit(f: &Function, l: &Loop) -> bool {
    l.body.iter().all(|&b| {
        b == l.header
            || f.blocks[b]
                .term
                .targets()
                .iter()
                .all(|t| l.body.contains(&(t.block.0 as usize)))
    })
}

// TRLC-LINKS: REQ-TC-613
fn loop_latches(f: &Function, l: &Loop) -> Vec<usize> {
    let h = Block(l.header as u32);
    l.body
        .iter()
        .copied()
        .filter(|b| f.blocks[*b].term.targets().iter().any(|t| t.block == h))
        .collect()
}

// TRLC-LINKS: REQ-TC-613
fn single_preheader(preds: &[Vec<Block>], l: &Loop) -> bool {
    let out: Vec<usize> = preds[l.header]
        .iter()
        .map(|b| b.0 as usize)
        .filter(|b| !l.body.contains(b))
        .collect();
    out == [l.pre]
}

// TRLC-LINKS: REQ-TC-613
fn body_mem_clean(f: &Function, body: &BTreeSet<usize>) -> bool {
    body.iter().all(|&b| {
        f.blocks[b].insts.iter().all(|i| {
            !i.flags.vol
                && !matches!(
                    i.op,
                    Opcode::Call | Opcode::CallInd | Opcode::Intrin | Opcode::Stack
                )
        })
    })
}

// TRLC-LINKS: REQ-TC-613
fn single_edge_arg(src: &BlockData, dst: usize, pos: usize) -> Option<Value> {
    let mut it = src
        .term
        .targets()
        .into_iter()
        .filter(|t| t.block.0 as usize == dst);
    let first = it.next()?;
    if it.next().is_some() {
        return None;
    }
    first.args.get(pos).copied()
}

// TRLC-LINKS: REQ-TC-613
fn is_int_const(defs: &BTreeMap<Value, &Inst>, v: Value, n: i64) -> bool {
    defs.get(&v)
        .is_some_and(|i| i.op == Opcode::Const && matches!(i.imm, Imm::Int(k) if k == n))
}

// TRLC-LINKS: REQ-TC-613
fn is_unit_add(i: &Inst, iv: Value, defs: &BTreeMap<Value, &Inst>) -> bool {
    let add_ok = i.op == Opcode::Add && !i.flags.sat;
    if !add_ok || i.ty != Some(Type::I32) {
        return false;
    }
    let lhs_iv = i.args[0] == iv && is_int_const(defs, i.args[1], 1);
    let rhs_iv = i.args[1] == iv && is_int_const(defs, i.args[0], 1);
    lhs_iv || rhs_iv
}

// TRLC-LINKS: REQ-TC-613
fn dom_blk(cx: &Cx, v: Value, blk: usize) -> bool {
    cx.def_blk
        .get(&v)
        .is_some_and(|&db| dominates(&cx.idom, Block(db as u32), Block(blk as u32)))
}

// TRLC-LINKS: REQ-TC-613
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

// TRLC-LINKS: REQ-TC-613
fn defs_map(f: &Function) -> BTreeMap<Value, &Inst> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| i.result.map(|r| (r, i)))
        .collect()
}

// TRLC-LINKS: REQ-TC-613
fn all_uses(f: &Function) -> BTreeMap<Value, Vec<(usize, usize)>> {
    let mut m: BTreeMap<Value, Vec<(usize, usize)>> = BTreeMap::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        record_block_uses(bi, b, &mut m);
    }
    m
}

// TRLC-LINKS: REQ-TC-613
fn record_block_uses(bi: usize, b: &BlockData, m: &mut BTreeMap<Value, Vec<(usize, usize)>>) {
    for (k, i) in b.insts.iter().enumerate() {
        for a in &i.args {
            m.entry(*a).or_default().push((bi, k));
        }
    }
    for u in b.term.uses() {
        m.entry(u).or_default().push((bi, usize::MAX));
    }
}

// TRLC-LINKS: REQ-TC-613
fn plain_tgt(b: usize) -> Target {
    Target {
        block: Block(b as u32),
        args: Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-613
fn i32_const(r: Value, n: i64) -> Inst {
    Inst {
        result: Some(r),
        ty: Some(Type::I32),
        op: Opcode::Const,
        flags: Flags::default(),
        imm: Imm::Int(n),
        args: Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-613
fn load_i32(r: Value, addr: Value) -> Inst {
    Inst {
        result: Some(r),
        ty: Some(Type::I32),
        op: Opcode::Load,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![addr],
    }
}

// TRLC-LINKS: REQ-TC-613
fn sub_i32(r: Value, a: Value, b: Value) -> Inst {
    Inst {
        result: Some(r),
        ty: Some(Type::I32),
        op: Opcode::Sub,
        flags: Flags::default(),
        imm: Imm::None,
        args: vec![a, b],
    }
}

// TRLC-LINKS: REQ-TC-613
fn store_i32(addr: Value, val: Value) -> Inst {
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
  br bb1(%2, %2)
bb1(%6: i32, %7: i32):
  %8: i1 = cmp.lt %6, %1
  cbr %8, bb2(), bb6()
bb2():
  %9: i32 = and %6, %4
  %10: i1 = cmp.eq %9, %4
  %11: i32 = conv %10
  %12: i32 = load %5
  %13: i32 = add %12, %3
  %14: i1 = cmp.ne %11, %2
  %15: i32 = select %14, %2, %13
  store %5, %15
  cbr.p50 %14, bb3(), bb4()
bb3():
  %16: i32 = add %7, %13
  br bb5(%16)
bb4():
  br bb5(%7)
bb5(%17: i32):
  %18: i32 = load %5
  %19: i32 = add %17, %18
  %20: i32 = add %6, %3
  br bb1(%20, %19)
bb6():
  ret %7
}
";

    // TRLC-LINKS: REQ-TC-613
    #[test]
    fn rebases_resettable_counter_exact_including_wrap_and_zero_trips() {
        let m0 = parse_module(SRC).unwrap();
        let mut m1 = m0.clone();
        assert!(rebase_counters(&mut m1.funcs[0]));
        crate::opt::dce(&mut m1.funcs[0]);
        verify_module(&m1).unwrap_or_else(|e| panic!("{e}\n{m1}"));
        let run = |m: &Module, n: i32, init: u32| {
            let mut it = Interp::new(m);
            let base = it.addr_of("st").unwrap();
            it.mem(Space::Dm).write(base + 1, init);
            let r = it.call("f", &[Val::W(base), Val::i32(n)]).unwrap();
            (r, it.mem(Space::Dm).read(base + 1))
        };
        for init in [
            0u32,
            1,
            7,
            0x7FFF_FFFE,
            0x7FFF_FFFF,
            0x8000_0000,
            0xFFFF_FFFE,
            0xFFFF_FFFF,
        ] {
            for n in [-2, 0, 1, 3, 4, 10] {
                assert_eq!(run(&m0, n, init), run(&m1, n, init), "init={init:#x} n={n}");
            }
        }
    }

    const REG_SRC: &str = "func @f(i32, i32) -> i32 export {
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 3
  br bb1(%2, %2, %0)
bb1(%5: i32, %6: i32, %7: i32):
  %8: i1 = cmp.lt %5, %1
  cbr %8, bb2(), bb6()
bb2():
  %9: i32 = and %5, %4
  %10: i1 = cmp.eq %9, %4
  %11: i32 = conv %10
  %12: i1 = cmp.ne %11, %2
  %13: i32 = add %7, %3
  %14: i32 = select %12, %2, %13
  cbr.p50 %12, bb3(), bb4()
bb3():
  %15: i32 = add %6, %13
  br bb5(%15)
bb4():
  br bb5(%6)
bb5(%16: i32):
  %17: i32 = add %16, %14
  %18: i32 = add %5, %3
  br bb1(%18, %17, %14)
bb6():
  %19: i32 = add %6, %7
  ret %19
}
";

    // TRLC-LINKS: REQ-TC-613
    #[test]
    fn rebases_ssa_carried_counter_exact_including_wrap_and_zero_trips() {
        let m0 = parse_module(REG_SRC).unwrap();
        let mut m1 = m0.clone();
        assert!(rebase_counters(&mut m1.funcs[0]));
        crate::opt::dce(&mut m1.funcs[0]);
        verify_module(&m1).unwrap_or_else(|e| panic!("{e}\n{m1}"));
        let run = |m: &Module, init: u32, n: i32| {
            let mut it = Interp::new(m);
            it.call("f", &[Val::W(init), Val::i32(n)]).unwrap()
        };
        for init in [
            0u32,
            1,
            7,
            0x7FFF_FFFE,
            0x7FFF_FFFF,
            0x8000_0000,
            0xFFFF_FFFE,
            0xFFFF_FFFF,
        ] {
            for n in [-2, 0, 1, 3, 4, 10] {
                assert_eq!(run(&m0, init, n), run(&m1, init, n), "init={init:#x} n={n}");
            }
        }
    }

    const HOMED_REG_SRC: &str = "global @st: dm 4
func @f(ptr.dm noalias 4, i32) -> i32 export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 3
  %5: ptr.dm = ptradd %0, %3
  %6: i32 = load %5
  br bb1(%2, %2, %6)
bb1(%7: i32, %8: i32, %9: i32):
  %10: i1 = cmp.lt %7, %1
  cbr %10, bb2(), bb6()
bb2():
  %11: i32 = and %7, %4
  %12: i1 = cmp.eq %11, %4
  %13: i32 = conv %12
  %14: i1 = cmp.ne %13, %2
  %15: i32 = add %9, %3
  %16: i32 = select %14, %2, %15
  cbr.p50 %14, bb3(), bb4()
bb3():
  %17: i32 = add %8, %15
  br bb5(%17)
bb4():
  br bb5(%8)
bb5(%18: i32):
  %19: i32 = add %18, %16
  %20: i32 = add %7, %3
  br bb1(%20, %19, %16)
bb6():
  store %5, %9
  ret %8
}
";

    // TRLC-LINKS: REQ-TC-613
    #[test]
    fn rebases_homed_ssa_counter_and_strips_header_param() {
        let m0 = parse_module(HOMED_REG_SRC).unwrap();
        let mut m1 = m0.clone();
        assert!(rebase_counters(&mut m1.funcs[0]));
        crate::opt::dce(&mut m1.funcs[0]);
        verify_module(&m1).unwrap_or_else(|e| panic!("{e}\n{m1}"));
        assert_eq!(m1.funcs[0].blocks[1].params.len(), 2, "{}", m1);
        let run = |m: &Module, n: i32, init: u32| {
            let mut it = Interp::new(m);
            let base = it.addr_of("st").unwrap();
            it.mem(Space::Dm).write(base + 1, init);
            let r = it.call("f", &[Val::W(base), Val::i32(n)]).unwrap();
            (r, it.mem(Space::Dm).read(base + 1))
        };
        for init in [
            0u32,
            1,
            7,
            0x7FFF_FFFE,
            0x7FFF_FFFF,
            0x8000_0000,
            0xFFFF_FFFE,
            0xFFFF_FFFF,
        ] {
            for n in [-2, 0, 1, 3, 4, 10] {
                assert_eq!(run(&m0, n, init), run(&m1, n, init), "init={init:#x} n={n}");
            }
        }
    }
}
