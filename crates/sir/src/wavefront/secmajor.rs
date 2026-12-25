// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-MEMOPT
//! Matcher for section-major filter cascades (`for s { for i { ... } }`, with or without a
//! peeled first section as in `bq_cascade_run`). Handles straight chains left by inlining
//! (`pre -> callee_entry -> hi`, `callee_exit -> post -> hs`, docs/sharc-plus.md) before `merge_blocks` runs.

use crate::interchange::{
    chain, fail, graph, overlaps, pure, section_groups, Acc, Cx, Graph, Group, Lin,
};
use crate::ir::*;
use crate::verify::dominates;
use std::collections::{BTreeMap, BTreeSet};

use super::{Cascade, SecModel, StateSlot};

/// One matched sample loop `for i = i0..n` carrying state parameters across samples.
struct SampleLoop {
    h: usize,
    e: usize,
    body: Vec<usize>,
    ip: usize,
    idx_ty: Type,
    i0: Value,
    n: Value,
    init: Vec<Value>,
    latch: Vec<Value>,
    st_idx: Vec<usize>,
    st_loads: Vec<(usize, Value, Type)>,
    st_stores: Vec<Value>,
    in_val: Value,
    in_addr: Value,
    out_val: Value,
    out_addr: Value,
    inv_loads: Vec<(usize, usize, Value, Value, Type)>,
}

/// An outer section loop `for s = s0..nsec` wrapping a [`SampleLoop`].
struct OuterSec {
    hs: usize,
    es: usize,
    pre_chain: Vec<usize>,
    post_chain: Vec<usize>,
    exit: usize,
    sec_ty: Type,
    s0: i64,
    nsec: Value,
    src_p: Option<(usize, Value, Value)>,
    est_args: Vec<Value>,
    inner: SampleLoop,
    ivs: BTreeMap<Value, Lin>,
}

// TRLC-LINKS: REQ-TC-570
/// Finds a section-major cascade in `f` (skipping headers in `tried`).
pub(crate) fn find_section_major(f: &Function, tried: &BTreeSet<usize>) -> Option<Cascade> {
    let (preds, idom) = graph(f);
    let g = (preds.as_slice(), idom.as_slice());
    (1..f.blocks.len())
        .filter(|h| !tried.contains(h))
        .find_map(|h| match_outer(f, g, h))
}

// TRLC-LINKS: REQ-TC-570
fn plus_one_any(cx: &Cx, v: Value, w: Value) -> bool {
    let Some(a) = cx.inst(v).filter(|x| x.op == Opcode::Add) else {
        return false;
    };
    let ok = |x: Value, y: Value| x == w && cx.consts.get(&y) == Some(&1);
    ok(a.args[0], a.args[1]) || ok(a.args[1], a.args[0])
}

// TRLC-LINKS: REQ-TC-570
fn loop_edges<'f>(
    f: &'f Function,
    (preds, idom): Graph,
    h: usize,
) -> Option<(usize, usize, &'f Target)> {
    if preds[h].len() != 2 {
        return None;
    }
    let is_lat = |p: &Block| dominates(idom, Block(h as u32), *p);
    let (lat, ent): (Vec<Block>, Vec<Block>) = preds[h].iter().partition(|p| is_lat(p));
    let ([latch], [e]) = (lat.as_slice(), ent.as_slice()) else {
        return None;
    };
    let e = e.0 as usize;
    let Term::Br(et) = &f.blocks[e].term else {
        return None;
    };
    (et.block.0 as usize == h).then_some((latch.0 as usize, e, et))
}

// TRLC-LINKS: REQ-TC-570
fn header_cmp(f: &Function, hb: &BlockData) -> Option<(usize, Type, Value, usize, usize)> {
    let ([ci], Term::CondBr(c, tb, tx)) = (hb.insts.as_slice(), &hb.term) else {
        return None;
    };
    let ok_cmp = ci.op == Opcode::Cmp && ci.imm == Imm::Cond(Cond::Lt);
    if !ok_cmp || ci.result != Some(*c) {
        return None;
    }
    if !tb.args.is_empty() || !tx.args.is_empty() {
        return None;
    }
    let idx = hb.params.iter().position(|p| *p == ci.args[0])?;
    let ty = f.ty(hb.params[idx]);
    let int_ty = matches!(ty, Type::I32 | Type::U32);
    int_ty.then_some((
        idx,
        ty,
        ci.args[1],
        tb.block.0 as usize,
        tx.block.0 as usize,
    ))
}

// TRLC-LINKS: REQ-TC-570
fn walk_to_header(f: &Function, preds: &[Vec<Block>], start: usize) -> Option<(Vec<usize>, usize)> {
    let mut v = Vec::new();
    let mut b = start;
    for _ in 0..8 {
        let t = single_pred_br(f, preds, (b, &v))?;
        v.push(b);
        let next = t.block.0 as usize;
        if preds[next].len() == 2 {
            return Some((v, next));
        }
        if !t.args.is_empty() {
            return None;
        }
        b = next;
    }
    None
}

// TRLC-LINKS: REQ-TC-570
fn single_pred_br<'f>(
    f: &'f Function,
    preds: &[Vec<Block>],
    (b, seen): (usize, &[usize]),
) -> Option<&'f Target> {
    let blk = &f.blocks[b];
    if seen.contains(&b) || !blk.params.is_empty() || preds[b].len() != 1 {
        return None;
    }
    let Term::Br(t) = &blk.term else {
        return None;
    };
    Some(t)
}

// TRLC-LINKS: REQ-TC-570
fn walk_back_from_exit(
    f: &Function,
    preds: &[Vec<Block>],
    end: usize,
) -> Option<(usize, Vec<usize>)> {
    let mut rev = Vec::new();
    let mut b = end;
    for _ in 0..8 {
        let blk = &f.blocks[b];
        if rev.contains(&b) || !blk.params.is_empty() || preds[b].len() != 1 {
            return None;
        }
        rev.push(b);
        let p = preds[b][0].0 as usize;
        if preds[p].len() == 2 {
            rev.reverse();
            return Some((p, rev));
        }
        b = p;
    }
    None
}

// TRLC-LINKS: REQ-TC-570
fn is_int32(t: Type) -> bool {
    matches!(t, Type::I32 | Type::U32)
}

// TRLC-LINKS: REQ-TC-570
fn lin_conv(
    cx: &Cx,
    (v, depth): (Value, u32),
    leaf: &mut dyn FnMut(Value) -> Option<Lin>,
) -> Option<Lin> {
    if depth > 16 {
        return None;
    }
    if let Some(&c) = cx.consts.get(&v) {
        return Some(Lin::int(c));
    }
    let Some(x) = cx.inst(v) else {
        return leaf(v);
    };
    if x.op == Opcode::Conv && is_int32(cx.f.ty(v)) && is_int32(cx.f.ty(x.args[0])) {
        return lin_conv(cx, (x.args[0], depth + 1), leaf);
    }
    let Some(sign) = lin_op_sign(x.op, is_int32(cx.f.ty(v))) else {
        return leaf(v);
    };
    let a = lin_conv(cx, (x.args[0], depth + 1), leaf)?;
    let b = lin_conv(cx, (x.args[1], depth + 1), leaf)?;
    let r = if sign == 0 {
        scaled_int(x.op, a, b)?
    } else {
        a.add(b, sign)?
    };
    r.small().then_some(r)
}

// TRLC-LINKS: REQ-TC-570
fn lin_op_sign(op: Opcode, int_op: bool) -> Option<i64> {
    match op {
        Opcode::PtrAdd => Some(1),
        Opcode::Add if int_op => Some(1),
        Opcode::Sub if int_op => Some(-1),
        Opcode::Mul | Opcode::Shl if int_op => Some(0),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-570
fn scaled_int(op: Opcode, a: Lin, b: Lin) -> Option<Lin> {
    let (p, c) = match (a.base, a.t, b.base, b.t) {
        (None, 0, None, _) if op == Opcode::Mul => (b, a.off),
        (None, _, None, 0) if op == Opcode::Mul => (a, b.off),
        (None, _, None, 0) if (0..=10).contains(&b.off) => (a, 1i64 << b.off),
        _ => return None,
    };
    Some(Lin {
        base: None,
        t: p.t.checked_mul(c)?,
        off: p.off.checked_mul(c)?,
    })
}

// TRLC-LINKS: REQ-TC-570
fn sample_stream(cx: &Cx, v: Value, (i, body_set): (Value, &BTreeSet<usize>)) -> Option<Lin> {
    let mut leaf = |w: Value| {
        if w == i {
            return Some(Lin {
                base: None,
                t: 1,
                off: 0,
            });
        }
        let inv_ptr = matches!(cx.f.ty(w), Type::Ptr(_)) && !in_blocks(cx, w, body_set);
        inv_ptr.then_some(Lin {
            base: Some(w),
            t: 0,
            off: 0,
        })
    };
    let r = lin_conv(cx, (v, 0), &mut leaf)?;
    (r.t == 1 && r.base.is_some()).then_some(r)
}

// TRLC-LINKS: REQ-TC-570
fn in_blocks(cx: &Cx, v: Value, set: &BTreeSet<usize>) -> bool {
    if let Some((b, _)) = cx.def.get(&v) {
        return set.contains(b);
    }
    set.iter().any(|b| cx.f.blocks[*b].params.contains(&v))
}

// TRLC-LINKS: REQ-TC-570
fn match_sample_loop(
    f: &Function,
    (g, cx): (Graph, &Cx),
    (h, exit_chain): (usize, &[usize]),
) -> Option<SampleLoop> {
    let (latch, e, et) = loop_edges(f, g, h)?;
    let hb = &f.blocks[h];
    let (ip, idx_ty, n, body0, exit) = header_cmp(f, hb)?;
    if body0 == h || exit == h || exit_chain.first().copied() != Some(exit) {
        return None;
    }
    let body = chain((f, g.0), body0, h)?;
    if *body.last()? != latch {
        return None;
    }
    let Term::Br(lt) = &f.blocks[latch].term else {
        return None;
    };
    let i_var = hb.params[ip];
    if !plus_one_any(cx, lt.args[ip], i_var) {
        return None;
    }
    let st_idx: Vec<usize> = (0..hb.params.len()).filter(|&k| k != ip).collect();
    let st_loads = find_state_loads(f, e, (&et.args, &st_idx))?;
    let st_stores = find_state_stores(f, exit_chain, (&hb.params, &st_idx))?;
    let scan = scan_sample_body(cx, (h, &body), i_var)?;
    Some(SampleLoop {
        h,
        e,
        body,
        ip,
        idx_ty,
        i0: et.args[ip],
        n,
        init: et.args.clone(),
        latch: lt.args.clone(),
        st_idx,
        st_loads,
        st_stores,
        in_val: scan.in_val,
        in_addr: scan.in_addr,
        out_val: scan.out_val,
        out_addr: scan.out_addr,
        inv_loads: scan.inv_loads,
    })
}

// TRLC-LINKS: REQ-TC-570
fn find_state_loads(
    f: &Function,
    e: usize,
    (init, st_idx): (&[Value], &[usize]),
) -> Option<Vec<(usize, Value, Type)>> {
    let insts = &f.blocks[e].insts;
    let last_eff = insts
        .iter()
        .rposition(|x| x.op.has_side_effects() || x.flags.vol);
    st_idx
        .iter()
        .map(|&j| state_load_at(f, insts, (init[j], last_eff)))
        .collect()
}

// TRLC-LINKS: REQ-TC-570
fn state_load_at(
    f: &Function,
    insts: &[Inst],
    (v, last_eff): (Value, Option<usize>),
) -> Option<(usize, Value, Type)> {
    let ty = f.ty(v);
    if ty.words() != 1 || matches!(ty, Type::Ptr(_) | Type::Acc | Type::Circ(_)) {
        return None;
    }
    let pos = insts.iter().position(|x| x.result == Some(v))?;
    if last_eff.is_some_and(|s| s > pos) {
        return None;
    }
    let x = &insts[pos];
    let ok = x.op == Opcode::Load && !x.flags.vol && x.ty == Some(ty);
    ok.then(|| (pos, x.args[0], ty))
}

// TRLC-LINKS: REQ-TC-570
fn find_state_stores(
    f: &Function,
    exit_chain: &[usize],
    (params, st_idx): (&[Value], &[usize]),
) -> Option<Vec<Value>> {
    let mut stores: BTreeMap<Value, Value> = BTreeMap::new();
    for x in exit_chain.iter().flat_map(|&b| f.blocks[b].insts.iter()) {
        record_exit_inst(x, &mut stores)?;
    }
    if stores.len() != st_idx.len() {
        return None;
    }
    st_idx
        .iter()
        .map(|&j| stores.get(&params[j]).copied())
        .collect()
}

// TRLC-LINKS: REQ-TC-570
fn record_exit_inst(x: &Inst, stores: &mut BTreeMap<Value, Value>) -> Option<()> {
    if x.op == Opcode::Store && !x.flags.vol {
        return stores.insert(x.args[1], x.args[0]).is_none().then_some(());
    }
    pure(x).then_some(())
}

/// Scanned memory accesses of a sample loop body.
struct BodyScan {
    in_val: Value,
    in_addr: Value,
    out_val: Value,
    out_addr: Value,
    inv_loads: Vec<(usize, usize, Value, Value, Type)>,
}

/// Mutable accumulator for scanning a sample loop body.
#[derive(Default)]
struct ScanAcc {
    stream_load: Option<(Value, Value)>,
    stream_store: Option<(Value, Value)>,
    inv_loads: Vec<(usize, usize, Value, Value, Type)>,
}

// TRLC-LINKS: REQ-TC-570
fn scan_sample_body(cx: &Cx, (h, body): (usize, &[usize]), i_var: Value) -> Option<BodyScan> {
    let bset: BTreeSet<usize> = std::iter::once(h).chain(body.iter().copied()).collect();
    let mut acc = ScanAcc::default();
    let items = body.iter().flat_map(|&b| {
        cx.f.blocks[b]
            .insts
            .iter()
            .enumerate()
            .map(move |(k, x)| (b, k, x))
    });
    for (b, k, x) in items {
        scan_body_inst(cx, (i_var, &bset), (b, k, x, &mut acc))?;
    }
    let (in_val, in_addr) = acc.stream_load?;
    let (out_val, out_addr) = acc.stream_store?;
    let ty_ok = cx.f.ty(in_val) == cx.f.ty(out_val) && cx.f.ty(in_val).words() == 1;
    ty_ok.then_some(BodyScan {
        in_val,
        in_addr,
        out_val,
        out_addr,
        inv_loads: acc.inv_loads,
    })
}

// TRLC-LINKS: REQ-TC-570
fn scan_body_inst(
    cx: &Cx,
    (i_var, bset): (Value, &BTreeSet<usize>),
    (b, k, x, acc): (usize, usize, &Inst, &mut ScanAcc),
) -> Option<()> {
    match x.op {
        Opcode::Load if !x.flags.vol => scan_body_load(cx, (i_var, bset), (b, k, x, acc)),
        Opcode::Store if !x.flags.vol => scan_body_store(cx, (i_var, bset), (x, acc)),
        _ => pure(x).then_some(()),
    }
}

// TRLC-LINKS: REQ-TC-570
fn scan_body_load(
    cx: &Cx,
    (i_var, bset): (Value, &BTreeSet<usize>),
    (b, k, x, acc): (usize, usize, &Inst, &mut ScanAcc),
) -> Option<()> {
    let (r, ty) = (x.result?, x.ty?);
    if ty.words() != 1 {
        return None;
    }
    if sample_stream(cx, x.args[0], (i_var, bset)).is_some() {
        // The section's input comes from the buffer, as it was before the section's store.
        if acc.stream_store.is_some() {
            return None;
        }
        return acc
            .stream_load
            .replace((r, x.args[0]))
            .is_none()
            .then_some(());
    }
    let inv = !in_blocks(cx, x.args[0], bset) || lin_indep_of_i(cx, x.args[0], (i_var, bset));
    inv.then(|| acc.inv_loads.push((b, k, r, x.args[0], ty)))
}

// TRLC-LINKS: REQ-TC-570
fn scan_body_store(
    cx: &Cx,
    (i_var, bset): (Value, &BTreeSet<usize>),
    (x, acc): (&Inst, &mut ScanAcc),
) -> Option<()> {
    if acc.stream_store.is_some() || sample_stream(cx, x.args[0], (i_var, bset)).is_none() {
        return None;
    }
    acc.stream_store = Some((x.args[1], x.args[0]));
    Some(())
}

// TRLC-LINKS: REQ-TC-570
fn lin_indep_of_i(cx: &Cx, v: Value, (i_var, bset): (Value, &BTreeSet<usize>)) -> bool {
    let mut leaf = |w: Value| {
        if w == i_var || in_blocks(cx, w, bset) {
            return None;
        }
        matches!(cx.f.ty(w), Type::Ptr(_)).then_some(Lin {
            base: Some(w),
            t: 0,
            off: 0,
        })
    };
    lin_conv(cx, (v, 0), &mut leaf).is_some()
}

// TRLC-LINKS: REQ-TC-570
fn match_outer(f: &Function, g: Graph, hs: usize) -> Option<Cascade> {
    let cx = Cx::new(f, BTreeSet::new());
    let os = outer_sec(f, (g, &cx), hs)?;
    let inner_set: BTreeSet<usize> = std::iter::once(os.inner.h)
        .chain(os.inner.body.iter().copied())
        .collect();
    let i_var = f.blocks[os.inner.h].params[os.inner.ip];
    let in_lin = sample_stream(&cx, os.inner.in_addr, (i_var, &inner_set))?;
    let out_lin = sample_stream(&cx, os.inner.out_addr, (i_var, &inner_set))?;
    if os.s0 == 1 && os.src_p.is_none() && in_lin == out_lin {
        return match_peeled(f, (g, &cx), (&os, out_lin));
    }
    match_unpeeled(f, &cx, (&os, in_lin, out_lin))
}

// TRLC-LINKS: REQ-TC-570
fn outer_sec(f: &Function, (g, cx): (Graph, &Cx), hs: usize) -> Option<OuterSec> {
    let (post, es, est) = loop_edges(f, g, hs)?;
    let hb = &f.blocks[hs];
    let (sp, sec_ty, nsec, pre0, exit) = header_cmp(f, hb)?;
    if pre0 == hs || exit == hs || !f.blocks[exit].params.is_empty() {
        return None;
    }
    let (pre_chain, post_chain, hi) = outer_chains(f, g.0, (hs, pre0, post))?;
    let inner = match_sample_loop(f, (g, cx), (hi, &post_chain))?;
    if inner.e != *pre_chain.last()? {
        return None;
    }
    let Term::Br(lst) = &f.blocks[post].term else {
        return None;
    };
    let s0 = *cx.consts.get(&est.args[sp])?;
    if !plus_one_any(cx, lst.args[sp], hb.params[sp]) {
        return None;
    }
    let (src_p, ivs) = outer_params(cx, hb, (&est.args, &lst.args, sp, s0))?;
    Some(OuterSec {
        hs,
        es,
        pre_chain,
        post_chain,
        exit,
        sec_ty,
        s0,
        nsec,
        src_p,
        est_args: est.args.clone(),
        inner,
        ivs,
    })
}

// TRLC-LINKS: REQ-TC-570
fn outer_chains(
    f: &Function,
    preds: &[Vec<Block>],
    (hs, pre0, post): (usize, usize, usize),
) -> Option<(Vec<usize>, Vec<usize>, usize)> {
    let (pre_chain, hi) = walk_to_header(f, preds, pre0)?;
    let (_, _, _, _, inner_exit0) = header_cmp(f, &f.blocks[hi])?;
    let post_chain = chain((f, preds), inner_exit0, hs)?;
    if *post_chain.last()? != post {
        return None;
    }
    let pre_pure = pre_chain[..pre_chain.len() - 1]
        .iter()
        .all(|&b| f.blocks[b].insts.iter().all(pure));
    pre_pure.then_some((pre_chain, post_chain, hi))
}

type SrcParam = (usize, Value, Value);
type OuterParamMap = BTreeMap<Value, Lin>;

// TRLC-LINKS: REQ-TC-570
fn outer_params(
    cx: &Cx,
    hb: &BlockData,
    (init, latch, sp, s0): (&[Value], &[Value], usize, i64),
) -> Option<(Option<SrcParam>, OuterParamMap)> {
    let mut ivs = BTreeMap::new();
    ivs.insert(
        hb.params[sp],
        Lin {
            base: None,
            t: 1,
            off: s0,
        },
    );
    let mut src_p = None;
    for (j, &p) in hb.params.iter().enumerate() {
        if j != sp {
            classify_outer_param(cx, (j, p, init[j], latch[j]), (&mut ivs, &mut src_p))?;
        }
    }
    Some((src_p, ivs))
}

// TRLC-LINKS: REQ-TC-570
fn classify_outer_param(
    cx: &Cx,
    (j, p, init_j, latch_j): (usize, Value, Value, Value),
    (ivs, src_p): (&mut OuterParamMap, &mut Option<SrcParam>),
) -> Option<()> {
    if !matches!(cx.f.ty(p), Type::Ptr(_)) {
        return None;
    }
    let step = cx
        .inst(latch_j)
        .filter(|a| a.op == Opcode::PtrAdd && a.args[0] == p)
        .and_then(|a| cx.consts.get(&a.args[1]));
    if let Some(&st) = step {
        ivs.insert(
            p,
            Lin {
                base: Some(init_j),
                t: st,
                off: 0,
            },
        );
        return Some(());
    }
    src_p.replace((j, init_j, latch_j)).is_none().then_some(())
}

// TRLC-LINKS: REQ-TC-570
fn sec_lin(cx: &Cx, (os, nest): (&OuterSec, &BTreeSet<usize>), addr: Value) -> Option<Lin> {
    let mut leaf = |w: Value| {
        if let Some(&l) = os.ivs.get(&w) {
            return Some(l);
        }
        let inv = matches!(cx.f.ty(w), Type::Ptr(_)) && !in_blocks(cx, w, nest);
        inv.then_some(Lin {
            base: Some(w),
            t: 0,
            off: 0,
        })
    };
    let r = lin_conv(cx, (addr, 0), &mut leaf)?;
    r.base.map(|_| r)
}

// TRLC-LINKS: REQ-TC-570
fn peel_lin(cx: &Cx, nest: &BTreeSet<usize>, addr: Value) -> Option<Lin> {
    let mut leaf = |w: Value| {
        let inv = matches!(cx.f.ty(w), Type::Ptr(_)) && !in_blocks(cx, w, nest);
        inv.then_some(Lin {
            base: Some(w),
            t: 0,
            off: 0,
        })
    };
    let r = lin_conv(cx, (addr, 0), &mut leaf)?;
    (r.base.is_some() && r.t == 0).then_some(r)
}

// TRLC-LINKS: REQ-TC-570
fn nest_escapes(f: &Function, nest: &BTreeSet<usize>) -> bool {
    let defs: BTreeSet<Value> = nest
        .iter()
        .flat_map(|b| {
            let blk = &f.blocks[*b];
            blk.params
                .iter()
                .copied()
                .chain(blk.insts.iter().filter_map(|x| x.result))
        })
        .collect();
    f.blocks.iter().enumerate().any(|(bi, b)| {
        !nest.contains(&bi)
            && b.insts
                .iter()
                .flat_map(|x| x.args.iter().copied())
                .chain(b.term.uses())
                .any(|v| defs.contains(&v))
    })
}

/// Normalized dataflow slice of a sample loop body (pure compute + invariant loads).
struct BodySlice {
    insts: Vec<Inst>,
    load_slot: BTreeMap<usize, (usize, i64)>,
}

// TRLC-LINKS: REQ-TC-570
fn extract_slice(
    cx: &Cx,
    (sl, nest): (&SampleLoop, &BTreeSet<usize>),
    inv_slots: &BTreeMap<Value, (usize, i64)>,
) -> Option<BodySlice> {
    let order = trace_slice_order(cx, (sl, nest), inv_slots)?;
    let mut insts = Vec::with_capacity(order.len());
    let mut load_slot = BTreeMap::new();
    for (idx, (b, k)) in order.into_iter().enumerate() {
        let inst = cx.f.blocks[b].insts[k].clone();
        if let Some(&slot) = inst.result.and_then(|r| inv_slots.get(&r)) {
            load_slot.insert(idx, slot);
        }
        insts.push(inst);
    }
    Some(BodySlice { insts, load_slot })
}

// TRLC-LINKS: REQ-TC-570
fn trace_slice_order(
    cx: &Cx,
    (sl, nest): (&SampleLoop, &BTreeSet<usize>),
    inv_slots: &BTreeMap<Value, (usize, i64)>,
) -> Option<Vec<(usize, usize)>> {
    let hb = &cx.f.blocks[sl.h];
    let mut stack: Vec<Value> = vec![sl.out_val];
    stack.extend(sl.st_idx.iter().map(|&j| sl.latch[j]));
    let fixed: BTreeSet<Value> = std::iter::once(sl.in_val)
        .chain(sl.st_idx.iter().map(|&j| hb.params[j]))
        .collect();
    let (mut order, mut seen) = (Vec::new(), BTreeSet::new());
    while let Some(v) = stack.pop() {
        if fixed.contains(&v) || !in_blocks(cx, v, nest) || !seen.insert(v) {
            continue;
        }
        let &(b, k) = cx.def.get(&v).filter(|(b, _)| sl.body.contains(b))?;
        step_slice_node(
            &cx.f.blocks[b].insts[k],
            (v, b, k),
            (inv_slots, &mut order, &mut stack),
        )?;
    }
    let pos = |(b, k): (usize, usize)| (sl.body.iter().position(|x| *x == b).unwrap(), k);
    order.sort_by_key(|&x| pos(x));
    Some(order)
}

type InvSlotMap = BTreeMap<Value, (usize, i64)>;

// TRLC-LINKS: REQ-TC-570
fn step_slice_node(
    inst: &Inst,
    (v, b, k): (Value, usize, usize),
    (inv_slots, order, stack): (&InvSlotMap, &mut Vec<(usize, usize)>, &mut Vec<Value>),
) -> Option<()> {
    if inv_slots.contains_key(&v) {
        order.push((b, k));
        return Some(());
    }
    if !pure(inst) {
        return None;
    }
    order.push((b, k));
    stack.extend(inst.args.iter().copied());
    Some(())
}

// TRLC-LINKS: REQ-TC-570
fn slices_equal(
    cx: &Cx,
    (s0, sl0): (&BodySlice, &SampleLoop),
    (s1, sl1): (&BodySlice, &SampleLoop),
) -> bool {
    if s0.insts.len() != s1.insts.len() || sl0.st_idx.len() != sl1.st_idx.len() {
        return false;
    }
    let mut map = init_slice_map(cx.f, sl0, sl1);
    for (idx, (i0, i1)) in s0.insts.iter().zip(&s1.insts).enumerate() {
        let slots = (s0.load_slot.get(&idx), s1.load_slot.get(&idx));
        if !inst_pair_matches(cx, (i0, i1, slots.0, slots.1), &mut map) {
            return false;
        }
    }
    let eq = |a: Value, b: Value| same_slice_val(cx, &map, (a, b));
    eq(sl0.out_val, sl1.out_val)
        && sl0
            .st_idx
            .iter()
            .zip(&sl1.st_idx)
            .all(|(&j0, &j1)| eq(sl0.latch[j0], sl1.latch[j1]))
}

// TRLC-LINKS: REQ-TC-570
fn init_slice_map(f: &Function, sl0: &SampleLoop, sl1: &SampleLoop) -> BTreeMap<Value, Value> {
    let mut map = BTreeMap::new();
    map.insert(sl0.in_val, sl1.in_val);
    let (h0, h1) = (&f.blocks[sl0.h], &f.blocks[sl1.h]);
    for (&j0, &j1) in sl0.st_idx.iter().zip(&sl1.st_idx) {
        map.insert(h0.params[j0], h1.params[j1]);
    }
    map
}

// TRLC-LINKS: REQ-TC-570
fn same_slice_val(cx: &Cx, map: &BTreeMap<Value, Value>, (a, b): (Value, Value)) -> bool {
    if map.get(&a).copied() == Some(b) || a == b {
        return true;
    }
    cx.consts.contains_key(&a) && cx.consts.get(&a) == cx.consts.get(&b)
}

// TRLC-LINKS: REQ-TC-570
fn inst_head_eq(i0: &Inst, i1: &Inst) -> bool {
    (i0.op, i0.ty, i0.flags) == (i1.op, i1.ty, i1.flags) && i0.imm == i1.imm
}

/// Pair of instructions and their optional invariant-load slots.
type InstSlotPair<'a> = (
    &'a Inst,
    &'a Inst,
    Option<&'a (usize, i64)>,
    Option<&'a (usize, i64)>,
);

// TRLC-LINKS: REQ-TC-570
fn inst_pair_matches(cx: &Cx, pair: InstSlotPair, map: &mut BTreeMap<Value, Value>) -> bool {
    let (i0, i1, slot0, slot1) = pair;
    if !inst_head_eq(i0, i1) || slot0 != slot1 {
        return false;
    }
    if slot0.is_none() && !args_match(cx, map, (&i0.args, &i1.args)) {
        return false;
    }
    if let (Some(r0), Some(r1)) = (i0.result, i1.result) {
        map.insert(r0, r1);
    }
    true
}

// TRLC-LINKS: REQ-TC-570
fn args_match(cx: &Cx, map: &BTreeMap<Value, Value>, (a0, a1): (&[Value], &[Value])) -> bool {
    a0.len() == a1.len()
        && a0
            .iter()
            .zip(a1)
            .all(|(&x, &y)| same_slice_val(cx, map, (x, y)))
}

/// Extracted groups, state slots, and invariant-load slots for a section-major cascade.
type SecSlots = (Vec<Group>, Vec<StateSlot>, BTreeMap<Value, (usize, i64)>);

// TRLC-LINKS: REQ-TC-570
fn build_model(
    cx: &Cx,
    (os, nest): (&OuterSec, &BTreeSet<usize>),
    base_shift: i64,
) -> Option<SecSlots> {
    let mut accs = Vec::new();
    let st_lins = collect_state_lins(cx, (os, nest), (base_shift, &mut accs))?;
    let inv_lins = collect_inv_lins(cx, (os, nest), (base_shift, &mut accs))?;
    let groups = section_groups(&accs)?;
    if groups.is_empty() || groups.iter().any(overlaps) {
        return None;
    }
    let slot_of = |l: Lin| {
        let gi = groups.iter().position(|g| Some(g.base) == l.base).unwrap();
        (gi, l.off)
    };
    let states: Vec<StateSlot> = st_lins
        .into_iter()
        .map(|(l, ty)| {
            let (gi, off) = slot_of(l);
            StateSlot { gi, off, ty }
        })
        .collect();
    let inv_slots: BTreeMap<_, _> = inv_lins.into_iter().map(|(r, l)| (r, slot_of(l))).collect();
    // The state is stored after every tile: the sample loop must not read it from memory.
    let is_state = |&(gi, off): &(usize, i64)| {
        states
            .iter()
            .any(|s| s.gi == gi && (s.off..s.off + s.ty.words() as i64).contains(&off))
    };
    if inv_slots.values().any(is_state) {
        return fail("secmajor state read in the sample loop");
    }
    Some((groups, states, inv_slots))
}

// TRLC-LINKS: REQ-TC-570
fn collect_state_lins(
    cx: &Cx,
    (os, nest): (&OuterSec, &BTreeSet<usize>),
    (shift, accs): (i64, &mut Vec<(usize, usize, Acc)>),
) -> Option<Vec<(Lin, Type)>> {
    let mut out = Vec::new();
    let pairs = os
        .inner
        .st_loads
        .iter()
        .zip(&os.inner.st_stores)
        .enumerate();
    for (idx, (&(_, la, ty), &sa)) in pairs {
        let mut ll = sec_lin(cx, (os, nest), la)?;
        let mut sl = sec_lin(cx, (os, nest), sa)?;
        ll.off -= ll.t * shift;
        sl.off -= sl.t * shift;
        if ll != sl {
            return fail("secmajor state load/store mismatch");
        }
        let words = ty.words() as i64;
        accs.push((
            0,
            idx,
            Acc {
                lin: ll,
                words,
                store: true,
            },
        ));
        out.push((ll, ty));
    }
    Some(out)
}

// TRLC-LINKS: REQ-TC-570
fn collect_inv_lins(
    cx: &Cx,
    (os, nest): (&OuterSec, &BTreeSet<usize>),
    (shift, accs): (i64, &mut Vec<(usize, usize, Acc)>),
) -> Option<Vec<(Value, Lin)>> {
    let mut out = Vec::new();
    for &(b, k, r, addr, ty) in &os.inner.inv_loads {
        let mut l = sec_lin(cx, (os, nest), addr)?;
        l.off -= l.t * shift;
        let words = ty.words() as i64;
        accs.push((
            b,
            k,
            Acc {
                lin: l,
                words,
                store: false,
            },
        ));
        out.push((r, l));
    }
    Some(out)
}

// TRLC-LINKS: REQ-TC-570
fn match_peeled(
    f: &Function,
    (g, cx): (Graph, &Cx),
    (os, out_lin): (&OuterSec, Lin),
) -> Option<Cascade> {
    let (h0, exit0_chain) = walk_back_from_exit(f, g.0, os.es)?;
    let sl0 = match_sample_loop(f, (g, cx), (h0, &exit0_chain))?;
    if !peel_bounds_ok(cx, os, &sl0) {
        return None;
    }
    let nest = peeled_nest(os, &sl0, &exit0_chain);
    if nest_escapes(f, &nest) || in_blocks(cx, os.nsec, &nest) || in_blocks(cx, sl0.n, &nest) {
        return None;
    }
    let in0_lin = peel_in_stream(f, cx, (&sl0, out_lin))?;
    let (groups, states, inv1) = build_model(cx, (os, &nest), 1)?;
    let inv0 = peel_slots(cx, (&sl0, &nest), (&groups, &states))?;
    let slice0 = extract_slice(cx, (&sl0, &nest), &inv0)?;
    let slice1 = extract_slice(cx, (&os.inner, &nest), &inv1)?;
    if !slices_equal(cx, (&slice0, &sl0), (&slice1, &os.inner)) || slice1.insts.len() > 40 {
        return None;
    }
    let moved_loads = collect_moved_loads(f, &sl0, &nest);
    let slow_target = Target {
        block: Block(sl0.h as u32),
        args: sl0.init.clone(),
    };
    Some(make_cascade(
        f,
        (os, sl0.e, slow_target, moved_loads),
        (0, in0_lin, out_lin, groups, states, slice1),
    ))
}

// TRLC-LINKS: REQ-TC-570
fn peel_bounds_ok(cx: &Cx, os: &OuterSec, sl0: &SampleLoop) -> bool {
    let same = sl0.idx_ty == os.inner.idx_ty && sl0.n == os.inner.n;
    let zero0 = cx.consts.get(&sl0.i0).copied() == Some(0);
    let zero1 = cx.consts.get(&os.inner.i0).copied() == Some(0);
    same && zero0 && zero1
}

// TRLC-LINKS: REQ-TC-570
fn peel_in_stream(f: &Function, cx: &Cx, (sl0, out_lin): (&SampleLoop, Lin)) -> Option<Lin> {
    let s0_set: BTreeSet<usize> = std::iter::once(sl0.h)
        .chain(sl0.body.iter().copied())
        .collect();
    let i0_var = f.blocks[sl0.h].params[sl0.ip];
    let in0_lin = sample_stream(cx, sl0.in_addr, (i0_var, &s0_set))?;
    let out0_lin = sample_stream(cx, sl0.out_addr, (i0_var, &s0_set))?;
    (out0_lin == out_lin).then_some(in0_lin)
}

// TRLC-LINKS: REQ-TC-570
fn peeled_nest(os: &OuterSec, sl0: &SampleLoop, exit0_chain: &[usize]) -> BTreeSet<usize> {
    [sl0.h, os.hs, os.inner.h]
        .into_iter()
        .chain(exit0_chain.iter().copied())
        .chain(sl0.body.iter().copied())
        .chain(os.pre_chain.iter().copied())
        .chain(os.post_chain.iter().copied())
        .chain(os.inner.body.iter().copied())
        .collect()
}

// TRLC-LINKS: REQ-TC-570
fn peel_slots(
    cx: &Cx,
    (sl0, nest): (&SampleLoop, &BTreeSet<usize>),
    (groups, states): (&[Group], &[StateSlot]),
) -> Option<BTreeMap<Value, (usize, i64)>> {
    if sl0.st_loads.len() != states.len() {
        return None;
    }
    let slot_of = |addr: Value| -> Option<(usize, i64)> {
        let l = peel_lin(cx, nest, addr)?;
        let gi = groups.iter().position(|g| Some(g.base) == l.base)?;
        Some((gi, l.off))
    };
    let ok = sl0
        .st_loads
        .iter()
        .zip(&sl0.st_stores)
        .zip(states.iter())
        .all(|((&(_, la, ty), &sa), st)| {
            let want = Some((st.gi, st.off));
            ty == st.ty && slot_of(la) == want && slot_of(sa) == want
        });
    if !ok {
        return None;
    }
    sl0.inv_loads
        .iter()
        .map(|&(_, _, r, addr, _)| Some((r, slot_of(addr)?)))
        .collect()
}

// TRLC-LINKS: REQ-TC-570
fn collect_moved_loads(f: &Function, sl0: &SampleLoop, nest: &BTreeSet<usize>) -> Vec<usize> {
    let mut pos: Vec<usize> = sl0
        .st_loads
        .iter()
        .filter(|&&(idx, _, _)| load_only_for_entry(f, (sl0, nest), idx))
        .map(|&(idx, _, _)| idx)
        .collect();
    pos.sort_unstable();
    pos.dedup();
    pos
}

// TRLC-LINKS: REQ-TC-570
fn load_only_for_entry(
    f: &Function,
    (sl0, nest): (&SampleLoop, &BTreeSet<usize>),
    idx: usize,
) -> bool {
    let Some(r) = f.blocks[sl0.e].insts[idx].result else {
        return false;
    };
    if !nest.contains(&sl0.h) {
        return false;
    }
    !f.blocks.iter().enumerate().any(|(bi, b)| {
        b.insts.iter().any(|x| x.args.contains(&r)) || (bi != sl0.e && b.term.uses().contains(&r))
    })
}

// TRLC-LINKS: REQ-TC-570
fn match_unpeeled(
    f: &Function,
    cx: &Cx,
    (os, in_lin, out_lin): (&OuterSec, Lin, Lin),
) -> Option<Cascade> {
    if cx.consts.get(&os.inner.i0).copied() != Some(0) {
        return None;
    }
    let nest: BTreeSet<usize> = [os.hs, os.inner.h]
        .into_iter()
        .chain(os.pre_chain.iter().copied())
        .chain(os.post_chain.iter().copied())
        .chain(os.inner.body.iter().copied())
        .collect();
    if nest_escapes(f, &nest) || in_blocks(cx, os.nsec, &nest) || in_blocks(cx, os.inner.n, &nest) {
        return None;
    }
    let inp = unpeeled_input(f, os, (in_lin, out_lin))?;
    let (groups, states, inv) = build_model(cx, (os, &nest), 0)?;
    let slice = extract_slice(cx, (&os.inner, &nest), &inv)?;
    if slice.insts.len() > 40 {
        return None;
    }
    let slow_target = Target {
        block: Block(os.hs as u32),
        args: os.est_args.clone(),
    };
    Some(make_cascade(
        f,
        (os, os.es, slow_target, Vec::new()),
        (os.s0, inp, out_lin, groups, states, slice),
    ))
}

// TRLC-LINKS: REQ-TC-570
fn unpeeled_input(f: &Function, os: &OuterSec, (in_lin, out_lin): (Lin, Lin)) -> Option<Lin> {
    let Some((src_j, src0, src_lat)) = os.src_p else {
        return (in_lin == out_lin).then_some(in_lin);
    };
    let ok = in_lin.base == Some(f.blocks[os.hs].params[src_j])
        && Some(src_lat) == out_lin.base
        && in_lin.off == out_lin.off;
    ok.then_some(Lin {
        base: Some(src0),
        t: 1,
        off: in_lin.off,
    })
}

/// Model payload for [`make_cascade`].
type CascadeModel = (i64, Lin, Lin, Vec<Group>, Vec<StateSlot>, BodySlice);

// TRLC-LINKS: REQ-TC-570
fn make_cascade(
    f: &Function,
    (os, entry, slow_target, moved_loads): (&OuterSec, usize, Target, Vec<usize>),
    (k0, inp, out, groups, states, slice): CascadeModel,
) -> Cascade {
    let hb = &f.blocks[os.inner.h];
    let st_params = os.inner.st_idx.iter().map(|&j| hb.params[j]).collect();
    let st_next = os.inner.st_idx.iter().map(|&j| os.inner.latch[j]).collect();
    Cascade {
        entry,
        slow_target,
        moved_loads,
        exit: os.exit,
        idx_ty: os.inner.idx_ty,
        sec_ty: os.sec_ty,
        i0: os.inner.i0,
        n: os.inner.n,
        k0,
        kk: os.nsec,
        inp,
        out,
        pre_copies: Vec::new(),
        reloaded: Vec::new(),
        sec: SecModel {
            groups,
            states,
            st_params,
            st_next,
            x_param: os.inner.in_val,
            x_ty: f.ty(os.inner.in_val),
            out_val: os.inner.out_val,
            body: slice.insts,
            load_slot: slice.load_slot,
            store_slot: BTreeMap::new(),
        },
        tracked_hdr: os.hs,
    }
}
