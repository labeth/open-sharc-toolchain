// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-MEMOPT
//! SIMD wavefront pairing of filter cascades for SHARC+ (`-mcpu=adsp-2156x`, docs/sharc-plus.md, PGR 3-40..3-42): turns a matched
//! cascade (either sample-major from [`crate::interchange`] or section-major from
//! [`secmajor`]) into tiled two-section wavefront passes over a private stack buffer so the
//! backend's lane pairer (`slp`) runs consecutive sections side by side in PEx and PEy, one
//! sample apart, bit-identically.

mod secmajor;

use crate::interchange::{
    access_slots, body_copy, group_span, mapped, pair_tests, pre_copies, pure, store, Bound, Cx,
    Facts, Gen, Group, Lin, Nest, Next, Plan, Span,
};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// Tile length in samples (matches the DSP block size).
const TILE: i64 = 32;
/// Maximum section pairs per chunk before wrapping the scratch buffer (`2 * MAX_PAIRS` sections).
const MAX_PAIRS: i64 = 4;
/// Scratch buffer words on the stack: `2 * TILE + 2 * MAX_PAIRS + 2`.
const BUF_WORDS: i64 = 2 * TILE + 2 * MAX_PAIRS + 2;
/// Maximum normalized section body instructions eligible for wavefront pairing.
const MAX_BODY: usize = 40;

/// One section state word loaded before the sample loop and stored after it.
#[derive(Clone, Copy)]
pub(crate) struct StateSlot {
    pub(crate) gi: usize,
    pub(crate) off: i64,
    pub(crate) ty: Type,
}

/// Normalized section body shared by sample-major and section-major cascades.
pub(crate) struct SecModel {
    pub(crate) groups: Vec<Group>,
    pub(crate) states: Vec<StateSlot>,
    pub(crate) st_params: Vec<Value>,
    pub(crate) st_next: Vec<Value>,
    pub(crate) x_param: Value,
    pub(crate) x_ty: Type,
    pub(crate) out_val: Value,
    pub(crate) body: Vec<Inst>,
    pub(crate) load_slot: BTreeMap<usize, (usize, i64)>,
    pub(crate) store_slot: BTreeMap<usize, (usize, i64)>,
}

/// A matched cascade ready for guarded wavefront lowering.
pub(crate) struct Cascade {
    pub(crate) entry: usize,
    pub(crate) slow_target: Target,
    pub(crate) moved_loads: Vec<usize>,
    pub(crate) exit: usize,
    pub(crate) idx_ty: Type,
    pub(crate) sec_ty: Type,
    pub(crate) i0: Value,
    pub(crate) n: Value,
    pub(crate) k0: i64,
    pub(crate) kk: Value,
    pub(crate) inp: Lin,
    pub(crate) out: Lin,
    pub(crate) pre_copies: Vec<Inst>,
    pub(crate) reloaded: Vec<(Value, i64, i64)>,
    pub(crate) sec: SecModel,
    pub(crate) tracked_hdr: usize,
}

/// Bound source for [`Cascade`]: either a value or a word loaded after `pre_copies`.
#[derive(Clone, Copy)]
enum BoundSrc {
    Val(Value),
    Load(Value, Type),
}

// TRLC-LINKS: REQ-TC-570
/// Whether wavefront cascade pairing is active: SHARC+ targets with SIMD enabled.
pub(crate) fn enabled(f: &Function) -> bool {
    crate::dpplus::model() == crate::dpplus::DoubleModel::SharcPlus && f.attrs.simd()
}

// TRLC-LINKS: REQ-TC-570
/// Attempts wavefront lowering of a sample-major cascade matched by [`crate::interchange`].
pub(crate) fn from_sample_major(
    f: &mut Function,
    cx: &Cx,
    (n, p, facts): (&Nest, &Plan, &mut Facts),
) -> bool {
    let Some((c, bsrc)) = sample_major_cascade(cx, (n, p)) else {
        return false;
    };
    emit_wavefront(f, cx, (c, bsrc, facts));
    true
}

// TRLC-LINKS: REQ-TC-570
/// Matches and lowers up to 4 section-major cascades in `f` (e.g. `bq_cascade_run`).
pub(crate) fn interchange_section_major(f: &mut Function, facts: &mut Facts) {
    let mut tried = BTreeSet::new();
    for _ in 0..4 {
        let Some(c) = secmajor::find_section_major(f, &tried) else {
            break;
        };
        tried.insert(c.tracked_hdr);
        let fc = f.clone();
        let cx = Cx::new(&fc, BTreeSet::new());
        let bsrc = BoundSrc::Val(c.kk);
        emit_wavefront(f, &cx, (c, bsrc, facts));
    }
}

// TRLC-LINKS: REQ-TC-570, REQ-TC-1161
/// Builds a [`Cascade`] from a sample-major [`Nest`] and [`Plan`] if eligible for wavefront.
fn sample_major_cascade(cx: &Cx, (n, p): (&Nest, &Plan)) -> Option<(Cascade, BoundSrc)> {
    if !p.groups.iter().any(|g| g.store) {
        return None;
    }
    // A constant section count below two never passes the pairing's run-time test: the
    // plain interchange serves it instead (REQ-TC-1161).
    if let Bound::Val(v) = n.bound {
        if cx.consts.get(&v).is_some_and(|k| k - n.k0 < 2) {
            return None;
        }
    }
    let x_param = p.kb.params[n.xp];
    let x_ty = cx.f.ty(x_param);
    if !matches!(x_ty, Type::F32 | Type::I32 | Type::U32) {
        return None;
    }
    let sec = sample_major_sec(cx, (n, p), (x_param, x_ty))?;
    let (bsrc, kk) = match n.bound {
        Bound::Val(v) => (BoundSrc::Val(v), v),
        Bound::Load(a, t) => (BoundSrc::Load(a, t), a),
    };
    let c = Cascade {
        entry: n.e,
        slow_target: Target {
            block: Block(n.ho as u32),
            args: vec![n.i0],
        },
        moved_loads: Vec::new(),
        exit: n.exit,
        idx_ty: Type::I32,
        sec_ty: Type::I32,
        i0: n.i0,
        n: n.n,
        k0: n.k0,
        kk,
        inp: n.inp,
        out: n.out,
        pre_copies: pre_copies(cx, n),
        reloaded: p.words.clone(),
        sec,
        tracked_hdr: n.ho,
    };
    Some((c, bsrc))
}

/// Context for validating kept instructions of a sample-major section body.
struct SmCheck<'a> {
    cx: &'a Cx<'a>,
    x_param: Value,
    pre_vals: BTreeSet<Value>,
    kb_nonx: BTreeSet<Value>,
    seen: BTreeSet<Value>,
}

impl SmCheck<'_> {
    // TRLC-LINKS: REQ-TC-570
    fn arg_ok(&self, a: Value) -> bool {
        if self.kb_nonx.contains(&a) {
            return false;
        }
        if a == self.x_param || self.pre_vals.contains(&a) {
            return true;
        }
        self.seen.contains(&a) || self.cx.outside(a)
    }
}

// TRLC-LINKS: REQ-TC-570
/// Extracts the normalized [`SecModel`] from a sample-major section body.
pub(crate) fn sample_major_sec(
    cx: &Cx,
    (n, p): (&Nest, &Plan),
    (x_param, x_ty): (Value, Type),
) -> Option<SecModel> {
    let body_all = body_copy(cx.f, n);
    let acc_at = access_slots(p);
    let out_val = p.latch[n.xp];
    let keep = slice_sample_major(&body_all, &acc_at, (x_param, out_val))?;
    if keep.len() > MAX_BODY {
        return None;
    }
    let mut chk = SmCheck {
        cx,
        x_param,
        pre_vals: pre_copies(cx, n).iter().filter_map(|x| x.result).collect(),
        kb_nonx: nonx_params(&p.kb, n.xp),
        seen: BTreeSet::new(),
    };
    let (body, load_slot, store_slot) = build_sm_body(&mut chk, &keep, &acc_at)?;
    Some(SecModel {
        groups: p.groups.clone(),
        states: Vec::new(),
        st_params: Vec::new(),
        st_next: Vec::new(),
        x_param,
        x_ty,
        out_val,
        body,
        load_slot,
        store_slot,
    })
}

// TRLC-LINKS: REQ-TC-570
fn nonx_params(kb: &BlockData, xp: usize) -> BTreeSet<Value> {
    kb.params
        .iter()
        .enumerate()
        .filter(|&(j, _)| j != xp)
        .map(|(_, &v)| v)
        .collect()
}

/// Validated sample-major body instructions and their load/store slot maps.
type SmBody = (
    Vec<Inst>,
    BTreeMap<usize, (usize, i64)>,
    BTreeMap<usize, (usize, i64)>,
);

// TRLC-LINKS: REQ-TC-570
fn build_sm_body(
    chk: &mut SmCheck,
    keep: &[(usize, usize, Inst)],
    acc_at: &BTreeMap<(usize, usize), (usize, i64)>,
) -> Option<SmBody> {
    let (mut body, mut load_slot, mut store_slot) = (Vec::new(), BTreeMap::new(), BTreeMap::new());
    for (idx, &(b, j, ref inst)) in keep.iter().enumerate() {
        let slot = acc_at.get(&(b, j)).copied();
        record_sm_slot(idx, (inst.op, slot), (&mut load_slot, &mut store_slot));
        let args = if slot.is_some() {
            &inst.args[1..]
        } else {
            &inst.args[..]
        };
        if !args.iter().all(|&a| chk.arg_ok(a)) {
            return None;
        }
        chk.seen.extend(inst.result);
        body.push(inst.clone());
    }
    Some((body, load_slot, store_slot))
}

type SlotMap = BTreeMap<usize, (usize, i64)>;

// TRLC-LINKS: REQ-TC-570
fn record_sm_slot(
    idx: usize,
    (op, slot): (Opcode, Option<(usize, i64)>),
    (loads, stores): (&mut SlotMap, &mut SlotMap),
) {
    let Some(sl) = slot else {
        return;
    };
    if op == Opcode::Load {
        loads.insert(idx, sl);
    } else {
        stores.insert(idx, sl);
    }
}

// TRLC-LINKS: REQ-TC-570
/// Selects the stores and the pure/load instructions feeding them and `out_val`.
fn slice_sample_major(
    body_all: &[(usize, usize, Inst)],
    acc_at: &BTreeMap<(usize, usize), (usize, i64)>,
    (x_param, out_val): (Value, Value),
) -> Option<Vec<(usize, usize, Inst)>> {
    let def: BTreeMap<Value, usize> = body_all
        .iter()
        .enumerate()
        .filter_map(|(i, (_, _, x))| Some((x.result?, i)))
        .collect();
    let (mut need, mut stack) = seed_sm_stores(body_all, acc_at, out_val)?;
    while let Some(v) = stack.pop() {
        let Some(&i) = (v != x_param).then(|| def.get(&v)).flatten() else {
            continue;
        };
        if need.insert(i) {
            push_sm_deps(&body_all[i], acc_at, &mut stack)?;
        }
    }
    Some(need.into_iter().map(|i| body_all[i].clone()).collect())
}

// TRLC-LINKS: REQ-TC-570
fn seed_sm_stores(
    body_all: &[(usize, usize, Inst)],
    acc_at: &BTreeMap<(usize, usize), (usize, i64)>,
    out_val: Value,
) -> Option<(BTreeSet<usize>, Vec<Value>)> {
    let mut need = BTreeSet::new();
    let mut stack = vec![out_val];
    for (i, (b, j, inst)) in body_all.iter().enumerate() {
        if inst.op != Opcode::Store {
            continue;
        }
        if !acc_at.contains_key(&(*b, *j)) {
            return None;
        }
        need.insert(i);
        stack.push(inst.args[1]);
    }
    Some((need, stack))
}

// TRLC-LINKS: REQ-TC-570
fn push_sm_deps(
    (b, j, inst): &(usize, usize, Inst),
    acc_at: &BTreeMap<(usize, usize), (usize, i64)>,
    stack: &mut Vec<Value>,
) -> Option<()> {
    if inst.op == Opcode::Load {
        return acc_at.contains_key(&(*b, *j)).then_some(());
    }
    if !pure(inst) {
        return None;
    }
    stack.extend(inst.args.iter().copied());
    Some(())
}

/// Built guard blocks and values passed into the wavefront nest.
struct WfGuard {
    entry: Vec<Inst>,
    first_cond: Value,
    chks: Vec<(Vec<Inst>, Value, Next, Next)>,
    vmap: BTreeMap<Value, Value>,
    nn_i32: Value,
    tt_i32: Value,
    in0: Value,
    out0: Value,
}

// TRLC-LINKS: REQ-TC-570
fn iconst(g: &mut Gen, ty: Type, val: i64) -> Value {
    g.op((ty, Opcode::Const, Imm::Int(val)), vec![])
}

// TRLC-LINKS: REQ-TC-570
fn to_i32(g: &mut Gen, v: Value) -> Value {
    if g.f.ty(v) == Type::I32 {
        v
    } else {
        g.op((Type::I32, Opcode::Conv, Imm::None), vec![v])
    }
}

// TRLC-LINKS: REQ-TC-570
/// Builds the run-time legality guard: `2 <= N < 2^20`, `2 <= T < 2^20`, and pairwise
/// disjointness of section groups, streams, and reloaded words (`in == out` allowed).
fn build_wf_guard(g: &mut Gen, cx: &Cx, (c, bsrc): (&Cascade, BoundSrc)) -> WfGuard {
    let mut chks = Vec::new();
    let lt_n = g.cmp(Cond::Lt, c.n, c.i0);
    let entry = g.take();
    let nn = guard_sample_count(g, c, &mut chks);
    let mut vmap = BTreeMap::new();
    for x in &c.pre_copies {
        copy_mapped(g, x, &mut vmap);
    }
    let (tt, ok_t) = guard_section_count(g, (c, bsrc), (&vmap, &mut chks));
    let (nn_i32, tt_i32, i0_i32) = (to_i32(g, nn), to_i32(g, tt), to_i32(g, c.i0));
    let one = g.int(1);
    let n1 = g.op((Type::I32, Opcode::Sub, Imm::None), vec![nn_i32, one]);
    let t1 = g.op((Type::I32, Opcode::Sub, Imm::None), vec![tt_i32, one]);
    let (in0, out0, pairs) = wf_span_pairs(g, (cx, c), (&vmap, i0_i32, n1, t1));
    chks.push((g.take(), ok_t, Next::Chk(5), Next::Slow));
    pair_tests(g, &pairs, &mut chks);
    WfGuard {
        entry,
        first_cond: lt_n,
        chks,
        vmap,
        nn_i32,
        tt_i32,
        in0,
        out0,
    }
}

// TRLC-LINKS: REQ-TC-570
fn guard_sample_count(
    g: &mut Gen,
    c: &Cascade,
    chks: &mut Vec<(Vec<Inst>, Value, Next, Next)>,
) -> Value {
    let nn = g.op((c.idx_ty, Opcode::Sub, Imm::None), vec![c.n, c.i0]);
    let two_i = iconst(g, c.idx_ty, 2);
    let few_n = g.cmp(Cond::Lt, nn, two_i);
    chks.push((g.take(), few_n, Next::Slow, Next::Chk(1)));
    let lim_i = iconst(g, c.idx_ty, 1 << 20);
    let ok_n = g.cmp(Cond::Lt, nn, lim_i);
    chks.push((g.take(), ok_n, Next::Chk(2), Next::Slow));
    nn
}

type GuardCheck = (Vec<Inst>, Value, Next, Next);
type SpanEntry = (Value, Span);
type AddrMap = BTreeMap<(usize, i64), Value>;

// TRLC-LINKS: REQ-TC-570
fn guard_section_count(
    g: &mut Gen,
    (c, bsrc): (&Cascade, BoundSrc),
    (vmap, chks): (&BTreeMap<Value, Value>, &mut Vec<GuardCheck>),
) -> (Value, Value) {
    let kk = match bsrc {
        BoundSrc::Val(v) => mapped(v, vmap),
        BoundSrc::Load(a, t) => g.op((t, Opcode::Load, Imm::None), vec![mapped(a, vmap)]),
    };
    let k0v = iconst(g, c.sec_ty, c.k0);
    let lt_k = g.cmp(Cond::Lt, kk, k0v);
    chks.push((g.take(), lt_k, Next::Slow, Next::Chk(3)));
    let tt = g.op((c.sec_ty, Opcode::Sub, Imm::None), vec![kk, k0v]);
    let two_s = iconst(g, c.sec_ty, 2);
    let few_t = g.cmp(Cond::Lt, tt, two_s);
    chks.push((g.take(), few_t, Next::Slow, Next::Chk(4)));
    let lim_s = iconst(g, c.sec_ty, 1 << 20);
    let ok_t = g.cmp(Cond::Lt, tt, lim_s);
    (tt, ok_t)
}

// TRLC-LINKS: REQ-TC-570
pub(crate) fn copy_mapped(g: &mut Gen, x: &Inst, vmap: &mut BTreeMap<Value, Value>) {
    let mut y = x.clone();
    for a in &mut y.args {
        *a = mapped(*a, vmap);
    }
    let r = x.result.unwrap();
    let nr = g.f.new_value(g.f.ty(r));
    y.result = Some(nr);
    vmap.insert(r, nr);
    g.out.push(y);
}

// TRLC-LINKS: REQ-TC-570
/// Computes stream base pointers and the span pairs that require a run-time disjointness test.
fn wf_span_pairs(
    g: &mut Gen,
    (cx, c): (&Cx, &Cascade),
    (vmap, i0_i32, n1, t1): (&BTreeMap<Value, Value>, Value, Value, Value),
) -> (Value, Value, Vec<(Span, Span, bool)>) {
    let spans: Vec<(Value, Span)> = c
        .sec
        .groups
        .iter()
        .map(|gr| (gr.base, group_span(g, gr, (vmap, t1))))
        .collect();
    let (in0, in_sp) = stream_span(g, c.inp, (i0_i32, n1, false));
    let (out0, out_sp) = stream_span(g, c.out, (i0_i32, n1, true));
    let wspans: Vec<(Value, Span)> = c
        .reloaded
        .iter()
        .map(|&(b, lo, hi)| {
            let (lc, hc) = (g.int(lo), g.int(hi));
            (b, (g.ptradd(b, lc), g.ptradd(b, hc), false))
        })
        .collect();
    let inp = (c.inp.base.unwrap(), in_sp);
    let out = (c.out.base.unwrap(), out_sp);
    let mut pairs = collect_pairs(cx.f, (&spans, &wspans), (inp, out));
    if crate::opt::inject::on("interchange_no_alias_test") {
        pairs.clear();
    }
    (in0, out0, pairs)
}

// TRLC-LINKS: REQ-TC-570
pub(crate) fn collect_pairs(
    f: &Function,
    (spans, wspans): (&[SpanEntry], &[SpanEntry]),
    (inp, out): (SpanEntry, SpanEntry),
) -> Vec<(Span, Span, bool)> {
    let obj = crate::opt::object_of(f);
    let mut pairs = Vec::new();
    let mut need = |a: (Value, Span), b: (Value, Span), eq_ok: bool| {
        if (a.1 .2 || b.1 .2) && !crate::opt::distinct_objects(&obj, a.0, b.0) {
            pairs.push((a.1, b.1, eq_ok));
        }
    };
    for (x, &a) in spans.iter().enumerate() {
        for &b in &spans[x + 1..] {
            need(a, b, false);
        }
        need(out, a, false);
        need(inp, a, false);
        wspans.iter().for_each(|&w| need(w, a, false));
    }
    wspans.iter().for_each(|&w| need(out, w, false));
    need(inp, out, true);
    pairs
}

// TRLC-LINKS: REQ-TC-570
pub(crate) fn stream_span(
    g: &mut Gen,
    l: Lin,
    (i0, n1, stored): (Value, Value, bool),
) -> (Value, Span) {
    let b = l.base.unwrap();
    let c = g.int(l.off);
    let off = g.op((Type::I32, Opcode::Add, Imm::None), vec![i0, c]);
    let lo = g.ptradd(b, off);
    let hi = g.ptradd(lo, n1);
    (lo, (lo, hi, stored))
}

// TRLC-LINKS: REQ-TC-570
pub(crate) fn sec_addrs(
    g: &mut Gen,
    sec: &SecModel,
    gp: &[Value],
) -> BTreeMap<(usize, i64), Value> {
    let mut out = BTreeMap::new();
    let slots = sec
        .load_slot
        .values()
        .chain(sec.store_slot.values())
        .copied()
        .chain(sec.states.iter().map(|s| (s.gi, s.off)));
    for (gi, off) in slots {
        if out.contains_key(&(gi, off)) {
            continue;
        }
        let c = g.int(off);
        out.insert((gi, off), g.ptradd(gp[gi], c));
    }
    out
}

// TRLC-LINKS: REQ-TC-570
fn load_states(g: &mut Gen, sec: &SecModel, addrs: &BTreeMap<(usize, i64), Value>) -> Vec<Value> {
    sec.states
        .iter()
        .map(|s| g.op((s.ty, Opcode::Load, Imm::None), vec![addrs[&(s.gi, s.off)]]))
        .collect()
}

// TRLC-LINKS: REQ-TC-570
fn store_states(
    g: &mut Gen,
    sec: &SecModel,
    (addrs, vals): (&BTreeMap<(usize, i64), Value>, &[Value]),
) {
    for (s, &v) in sec.states.iter().zip(vals) {
        store(&mut g.out, addrs[&(s.gi, s.off)], v);
    }
}

// TRLC-LINKS: REQ-TC-570
/// Emits one copy of `sec.body` for input `x_val` and state values `st_vals`.
pub(crate) fn emit_sec_body(
    g: &mut Gen,
    (sec, base_map, addrs): (&SecModel, &BTreeMap<Value, Value>, &AddrMap),
    (x_val, st_vals): (Value, &[Value]),
) -> (Value, Vec<Value>) {
    let mut bm = base_map.clone();
    bm.insert(sec.x_param, x_val);
    for (&p, &v) in sec.st_params.iter().zip(st_vals) {
        bm.insert(p, v);
    }
    for (idx, inst) in sec.body.iter().enumerate() {
        emit_sec_inst(g, (sec, addrs, idx, inst), &mut bm);
    }
    let out_v = mapped(sec.out_val, &bm);
    let next_st = sec.st_next.iter().map(|&v| mapped(v, &bm)).collect();
    (out_v, next_st)
}

// TRLC-LINKS: REQ-TC-570
fn emit_sec_inst(
    g: &mut Gen,
    (sec, addrs, idx, inst): (&SecModel, &BTreeMap<(usize, i64), Value>, usize, &Inst),
    bm: &mut BTreeMap<Value, Value>,
) {
    let mut y = inst.clone();
    for a in &mut y.args {
        *a = mapped(*a, bm);
    }
    if let Some(slot) = sec.load_slot.get(&idx).or_else(|| sec.store_slot.get(&idx)) {
        y.args[0] = addrs[slot];
    }
    if let Some(r) = inst.result {
        let nr = g.f.new_value(g.f.ty(r));
        bm.insert(r, nr);
        y.result = Some(nr);
    }
    g.out.push(y);
}

// TRLC-LINKS: REQ-TC-570
pub(crate) fn step_gp(g: &mut Gen, (groups, gp): (&[Group], &[Value]), steps: i64) -> Vec<Value> {
    groups
        .iter()
        .zip(gp)
        .map(|(gr, &p)| {
            if gr.step == 0 {
                p
            } else {
                let c = g.int(gr.step * steps);
                g.ptradd(p, c)
            }
        })
        .collect()
}

/// All block indices allocated for the wavefront nest.
struct WfBlocks {
    c0: usize,
    np: usize,
    chunk_h: usize,
    chunk_b: usize,
    tile_h: usize,
    tile_b: usize,
    cin_h: usize,
    cin_b: usize,
    cin_x: usize,
    pair_h: usize,
    pair_b: usize,
    wf_h: usize,
    wf_b: usize,
    wf_x: usize,
    pair_x: usize,
    odd_pre: usize,
    odd_h: usize,
    odd_b: usize,
    odd_x: usize,
    cout_pre: usize,
    cout_h: usize,
    cout_b: usize,
    tile_l: usize,
    chunk_l: usize,
    exit_stub: usize,
    slow: usize,
}

impl WfBlocks {
    // TRLC-LINKS: REQ-TC-570
    fn alloc(c0: usize, n_chks: usize) -> WfBlocks {
        let np = c0 + n_chks;
        WfBlocks {
            c0,
            np,
            chunk_h: np + 1,
            chunk_b: np + 2,
            tile_h: np + 3,
            tile_b: np + 4,
            cin_h: np + 5,
            cin_b: np + 6,
            cin_x: np + 7,
            pair_h: np + 8,
            pair_b: np + 9,
            wf_h: np + 10,
            wf_b: np + 11,
            wf_x: np + 12,
            pair_x: np + 13,
            odd_pre: np + 14,
            odd_h: np + 15,
            odd_b: np + 16,
            odd_x: np + 17,
            cout_pre: np + 18,
            cout_h: np + 19,
            cout_b: np + 20,
            tile_l: np + 21,
            chunk_l: np + 22,
            exit_stub: np + 23,
            slow: np + 24,
        }
    }
}

/// Shared values threaded across the wavefront nest builders.
struct WfVals {
    zero: Value,
    one: Value,
    two: Value,
    rem_s: Value,
    gp_c: Vec<Value>,
    chunk_sec: Value,
    pairs: Value,
    has_odd: Value,
    off: Value,
    m: Value,
    m1: Value,
    gp0: Vec<Value>,
    base: Value,
    p_idx: Value,
}

/// Pointers from `wf_h` and `odd_h` needed for `Facts::assume`.
struct WfPtrs {
    gp1: Vec<Value>,
    rp: Value,
    wp: Value,
    op_odd: Value,
    yp_odd: Value,
}

// TRLC-LINKS: REQ-TC-570
pub(crate) fn tgt(b: usize, args: Vec<Value>) -> Target {
    Target {
        block: Block(b as u32),
        args,
    }
}

// TRLC-LINKS: REQ-TC-570
pub(crate) fn push_blk(f: &mut Function, (params, insts): (Vec<Value>, Vec<Inst>), term: Term) {
    f.blocks.push(BlockData {
        params,
        insts,
        term,
        loop_count: None,
        prob: None,
        wcet_guard: None,
        private: Vec::new(),
    });
}

// TRLC-LINKS: REQ-TC-570
fn alloc_buf(f: &mut Function) -> Value {
    let r = f.new_value(Type::Ptr(Space::Dm));
    f.blocks[0].insts.insert(
        0,
        Inst {
            result: Some(r),
            ty: Some(Type::Ptr(Space::Dm)),
            op: Opcode::Stack,
            flags: Flags::default(),
            imm: Imm::Int(BUF_WORDS),
            args: vec![],
        },
    );
    r
}

// TRLC-LINKS: REQ-TC-570
fn take_moved_loads(f: &mut Function, c: &Cascade) -> Vec<Inst> {
    let moved: Vec<Inst> = c
        .moved_loads
        .iter()
        .map(|&idx| f.blocks[c.entry].insts[idx].clone())
        .collect();
    for &idx in c.moved_loads.iter().rev() {
        f.blocks[c.entry].insts.remove(idx);
    }
    moved
}

// TRLC-LINKS: REQ-TC-570
/// Emits the complete guarded wavefront nest for `c`, updates `facts`, and marks the guard.
fn emit_wavefront(f: &mut Function, cx: &Cx, (c, bsrc, facts): (Cascade, BoundSrc, &mut Facts)) {
    let moved = take_moved_loads(f, &c);
    let buf = alloc_buf(f);
    let mut g = Gen { f, out: Vec::new() };
    let mut gd = build_wf_guard(&mut g, cx, (&c, bsrc));
    let blks = WfBlocks::alloc(g.f.blocks.len(), gd.chks.len());
    place_guard_blocks(&mut g, &c, (&mut gd, &blks));
    let vals = emit_outer_and_copyin(&mut g, &c, (&gd, &blks, buf));
    let wf_ptrs = emit_pair_and_tail(&mut g, &c, (&gd, &blks, &vals));
    emit_epilogue_blocks(&mut g, (&c, &gd), (&blks, &vals, moved));
    record_facts(facts, &c, (&blks, &vals, &wf_ptrs));
    let tests: Vec<usize> = std::iter::once(c.entry).chain(blks.c0..blks.np).collect();
    crate::guard::mark(g.f, (&tests, blks.slow), crate::guard::GuardKind::Disjoint);
}

// TRLC-LINKS: REQ-TC-570
fn place_guard_blocks(g: &mut Gen, c: &Cascade, (gd, blks): (&mut WfGuard, &WfBlocks)) {
    g.f.blocks[c.entry]
        .insts
        .extend(std::mem::take(&mut gd.entry));
    g.f.blocks[c.entry].term =
        Term::CondBr(gd.first_cond, tgt(blks.slow, vec![]), tgt(blks.c0, vec![]));
    g.f.blocks[c.entry].prob = None;
    let blk = |nx: Next| match nx {
        Next::Chk(k) => blks.c0 + k,
        Next::Fast => blks.np,
        Next::Slow => blks.slow,
    };
    for (insts, cond, t, x) in std::mem::take(&mut gd.chks) {
        push_blk(
            g.f,
            (vec![], insts),
            Term::CondBr(cond, tgt(blk(t), vec![]), tgt(blk(x), vec![])),
        );
    }
}

/// Chunk-level values handed to tile and copy-in emitters.
struct ChunkVals {
    zero: Value,
    one: Value,
    two: Value,
    rem_s: Value,
    src_c: Value,
    gp_c: Vec<Value>,
    chunk_sec: Value,
    pairs: Value,
    has_odd: Value,
}

// TRLC-LINKS: REQ-TC-570
/// Emits `np`, `chunk_h`, `chunk_b`, `tile_h`, `tile_b`, `cin_h`, `cin_b`, `cin_x`.
fn emit_outer_and_copyin(
    g: &mut Gen,
    c: &Cascade,
    (gd, blks, buf): (&WfGuard, &WfBlocks, Value),
) -> WfVals {
    let cv = emit_chunk_blocks(g, c, (gd, blks));
    let (off, m, xp0, bp0) = emit_tile_blocks(g, (&cv, gd), (blks, buf));
    let m1 = emit_copyin_blocks(g, (c, &cv), (blks, buf, m, xp0, bp0));
    let p_idx = g.f.new_value(Type::I32);
    let base = g.f.new_value(Type::Ptr(Space::Dm));
    let gp0: Vec<Value> = c
        .sec
        .groups
        .iter()
        .map(|gr| g.f.new_value(g.f.ty(gr.base)))
        .collect();
    WfVals {
        zero: cv.zero,
        one: cv.one,
        two: cv.two,
        rem_s: cv.rem_s,
        gp_c: cv.gp_c,
        chunk_sec: cv.chunk_sec,
        pairs: cv.pairs,
        has_odd: cv.has_odd,
        off,
        m,
        m1,
        gp0,
        base,
        p_idx,
    }
}

// TRLC-LINKS: REQ-TC-570
fn emit_chunk_blocks(g: &mut Gen, c: &Cascade, (gd, blks): (&WfGuard, &WfBlocks)) -> ChunkVals {
    let (zero, one, two) = (g.int(0), g.int(1), g.int(2));
    let mut ch_init = vec![gd.tt_i32, gd.in0];
    ch_init.extend(c.sec.groups.iter().map(|gr| mapped(gr.base, &gd.vmap)));
    let np_i = g.take();
    push_blk(g.f, (vec![], np_i), Term::Br(tgt(blks.chunk_h, ch_init)));
    let rem_s = g.f.new_value(Type::I32);
    let src_c = g.f.new_value(g.f.ty(gd.in0));
    let gp_c: Vec<Value> = c
        .sec
        .groups
        .iter()
        .map(|gr| g.f.new_value(g.f.ty(gr.base)))
        .collect();
    let ch_cond = g.cmp(Cond::Lt, zero, rem_s);
    let ch_i = g.take();
    let mut ch_params = vec![rem_s, src_c];
    ch_params.extend(&gp_c);
    push_blk(
        g.f,
        (ch_params, ch_i),
        Term::CondBr(
            ch_cond,
            tgt(blks.chunk_b, vec![]),
            tgt(blks.exit_stub, vec![]),
        ),
    );
    let cmax = g.int(2 * MAX_PAIRS);
    let gt8 = g.cmp(Cond::Gt, rem_s, cmax);
    let chunk_sec = g.op(
        (Type::I32, Opcode::Select, Imm::None),
        vec![gt8, cmax, rem_s],
    );
    let pairs = g.op((Type::I32, Opcode::Shr, Imm::None), vec![chunk_sec, one]);
    let has_odd = g.op((Type::I32, Opcode::And, Imm::None), vec![chunk_sec, one]);
    let cb_i = g.take();
    push_blk(g.f, (vec![], cb_i), Term::Br(tgt(blks.tile_h, vec![zero])));
    ChunkVals {
        zero,
        one,
        two,
        rem_s,
        src_c,
        gp_c,
        chunk_sec,
        pairs,
        has_odd,
    }
}

// TRLC-LINKS: REQ-TC-570
fn emit_tile_blocks(
    g: &mut Gen,
    (cv, gd): (&ChunkVals, &WfGuard),
    (blks, buf): (&WfBlocks, Value),
) -> (Value, Value, Value, Value) {
    let off = g.f.new_value(Type::I32);
    let th_cond = g.cmp(Cond::Lt, off, gd.nn_i32);
    let th_i = g.take();
    push_blk(
        g.f,
        (vec![off], th_i),
        Term::CondBr(th_cond, tgt(blks.tile_b, vec![]), tgt(blks.chunk_l, vec![])),
    );
    let rem_n = g.op((Type::I32, Opcode::Sub, Imm::None), vec![gd.nn_i32, off]);
    let ctile = g.int(TILE);
    let gtt = g.cmp(Cond::Gt, rem_n, ctile);
    let m = g.op(
        (Type::I32, Opcode::Select, Imm::None),
        vec![gtt, ctile, rem_n],
    );
    let xp0 = g.ptradd(cv.src_c, off);
    let bp0 = g.ptradd(buf, cv.one);
    let tb_i = g.take();
    push_blk(
        g.f,
        (vec![], tb_i),
        Term::Br(tgt(blks.cin_h, vec![cv.zero, xp0, bp0])),
    );
    (off, m, xp0, bp0)
}

// TRLC-LINKS: REQ-TC-570
fn emit_copyin_blocks(
    g: &mut Gen,
    (c, cv): (&Cascade, &ChunkVals),
    (blks, buf, m, xp0, bp0): (&WfBlocks, Value, Value, Value, Value),
) -> Value {
    let ci = g.f.new_value(Type::I32);
    let xp = g.f.new_value(g.f.ty(xp0));
    let bp = g.f.new_value(g.f.ty(bp0));
    let cin_c = g.cmp(Cond::Lt, ci, m);
    let cinh_i = g.take();
    push_blk(
        g.f,
        (vec![ci, xp, bp], cinh_i),
        Term::CondBr(cin_c, tgt(blks.cin_b, vec![]), tgt(blks.cin_x, vec![])),
    );
    let xv = g.op((c.sec.x_ty, Opcode::Load, Imm::None), vec![xp]);
    store(&mut g.out, bp, xv);
    let ci2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![ci, cv.one]);
    let xp2 = g.ptradd(xp, cv.one);
    let bp2 = g.ptradd(bp, cv.two);
    let cinb_i = g.take();
    push_blk(
        g.f,
        (vec![], cinb_i),
        Term::Br(tgt(blks.cin_h, vec![ci2, xp2, bp2])),
    );
    let m1 = g.op((Type::I32, Opcode::Sub, Imm::None), vec![m, cv.one]);
    let cinx_i = g.take();
    let mut p_init = vec![cv.zero, buf];
    p_init.extend(&cv.gp_c);
    push_blk(g.f, (vec![], cinx_i), Term::Br(tgt(blks.pair_h, p_init)));
    m1
}

/// Addresses and group pointers built in `pair_b` for one section pair.
struct PairCtx {
    gp1: Vec<Value>,
    addr0: BTreeMap<(usize, i64), Value>,
    addr1: BTreeMap<(usize, i64), Value>,
}

// TRLC-LINKS: REQ-TC-570
/// Emits `pair_h`, `pair_b`, `wf_h`, `wf_b`, `wf_x`, `pair_x`, `odd_*`, `cout_*`.
fn emit_pair_and_tail(
    g: &mut Gen,
    c: &Cascade,
    (gd, blks, v): (&WfGuard, &WfBlocks, &WfVals),
) -> WfPtrs {
    let pctx = emit_pair_head(g, c, (gd, blks, v));
    let (rp, wp) = emit_wf_inner(g, c, (gd, blks, v, &pctx));
    let (op_odd, yp_odd) = emit_odd_and_copyout(g, c, (gd, blks, v));
    WfPtrs {
        gp1: pctx.gp1,
        rp,
        wp,
        op_odd,
        yp_odd,
    }
}

// TRLC-LINKS: REQ-TC-570
fn emit_pair_head(
    g: &mut Gen,
    c: &Cascade,
    (gd, blks, v): (&WfGuard, &WfBlocks, &WfVals),
) -> PairCtx {
    let p_cond = g.cmp(Cond::Lt, v.p_idx, v.pairs);
    let ph_i = g.take();
    let mut ph_params = vec![v.p_idx, v.base];
    ph_params.extend(&v.gp0);
    push_blk(
        g.f,
        (ph_params, ph_i),
        Term::CondBr(p_cond, tgt(blks.pair_b, vec![]), tgt(blks.pair_x, vec![])),
    );
    let gp1 = step_gp(g, (&c.sec.groups, &v.gp0), 1);
    let addr0 = sec_addrs(g, &c.sec, &v.gp0);
    let addr1 = sec_addrs(g, &c.sec, &gp1);
    let st0_init = load_states(g, &c.sec, &addr0);
    let st1_init = load_states(g, &c.sec, &addr1);
    let a_in0 = g.ptradd(v.base, v.one);
    let in0 = g.op((c.sec.x_ty, Opcode::Load, Imm::None), vec![a_in0]);
    let (t0, st0_peel) = emit_sec_body(g, (&c.sec, &gd.vmap, &addr0), (in0, &st0_init));
    let rp0 = g.ptradd(v.base, v.two);
    store(&mut g.out, rp0, t0);
    let three = g.int(3);
    let wp0 = g.ptradd(v.base, three);
    let pb_i = g.take();
    let mut wf_init = vec![v.zero, rp0, wp0];
    wf_init.extend(&st0_peel);
    wf_init.extend(&st1_init);
    push_blk(g.f, (vec![], pb_i), Term::Br(tgt(blks.wf_h, wf_init)));
    PairCtx { gp1, addr0, addr1 }
}

// TRLC-LINKS: REQ-TC-570
fn emit_wf_inner(
    g: &mut Gen,
    c: &Cascade,
    (gd, blks, v, pctx): (&WfGuard, &WfBlocks, &WfVals, &PairCtx),
) -> (Value, Value) {
    let wi = g.f.new_value(Type::I32);
    let rp = g.f.new_value(Type::Ptr(Space::Dm));
    let wp = g.f.new_value(Type::Ptr(Space::Dm));
    let st0: Vec<Value> = c.sec.states.iter().map(|s| g.f.new_value(s.ty)).collect();
    let st1: Vec<Value> = c.sec.states.iter().map(|s| g.f.new_value(s.ty)).collect();
    let wfh_c = g.cmp(Cond::Lt, wi, v.m1);
    let wfh_i = g.take();
    let mut wf_params = vec![wi, rp, wp];
    wf_params.extend(&st0);
    wf_params.extend(&st1);
    push_blk(
        g.f,
        (wf_params, wfh_i),
        Term::CondBr(wfh_c, tgt(blks.wf_b, vec![]), tgt(blks.wf_x, vec![])),
    );
    emit_wf_body(g, (c, gd, v), (blks, pctx, wi, rp, wp, &st0, &st1));
    emit_wf_exit(g, (c, gd, v), (blks, pctx, rp, wp, &st0, &st1));
    (rp, wp)
}

/// Loop variables of `wf_h` handed to body/exit emitters.
type WfBodyArgs<'a> = (
    &'a WfBlocks,
    &'a PairCtx,
    Value,
    Value,
    Value,
    &'a [Value],
    &'a [Value],
);
type WfExitArgs<'a> = (
    &'a WfBlocks,
    &'a PairCtx,
    Value,
    Value,
    &'a [Value],
    &'a [Value],
);

// TRLC-LINKS: REQ-TC-570
fn emit_wf_body(g: &mut Gen, (c, gd, v): (&Cascade, &WfGuard, &WfVals), a: WfBodyArgs) {
    let (blks, pctx, wi, rp, wp, st0, st1) = a;
    let x1 = g.op((c.sec.x_ty, Opcode::Load, Imm::None), vec![rp]);
    let rp_1 = g.ptradd(rp, v.one);
    let x0 = g.op((c.sec.x_ty, Opcode::Load, Imm::None), vec![rp_1]);
    let (o1, st1_n) = emit_sec_body(g, (&c.sec, &gd.vmap, &pctx.addr1), (x1, st1));
    let (o0, st0_n) = emit_sec_body(g, (&c.sec, &gd.vmap, &pctx.addr0), (x0, st0));
    store(&mut g.out, wp, o1);
    let wp_1 = g.ptradd(wp, v.one);
    store(&mut g.out, wp_1, o0);
    let wi2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![wi, v.one]);
    let rp2 = g.ptradd(rp, v.two);
    let wp2 = g.ptradd(wp, v.two);
    let wfb_i = g.take();
    let mut wf_next = vec![wi2, rp2, wp2];
    wf_next.extend(st0_n);
    wf_next.extend(st1_n);
    push_blk(g.f, (vec![], wfb_i), Term::Br(tgt(blks.wf_h, wf_next)));
}

// TRLC-LINKS: REQ-TC-570
fn emit_wf_exit(g: &mut Gen, (c, gd, v): (&Cascade, &WfGuard, &WfVals), a: WfExitArgs) {
    let (blks, pctx, rp, wp, st0, st1) = a;
    let tl = g.op((c.sec.x_ty, Opcode::Load, Imm::None), vec![rp]);
    let (ol, st1_end) = emit_sec_body(g, (&c.sec, &gd.vmap, &pctx.addr1), (tl, st1));
    store(&mut g.out, wp, ol);
    store_states(g, &c.sec, (&pctx.addr0, st0));
    store_states(g, &c.sec, (&pctx.addr1, &st1_end));
    let p2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![v.p_idx, v.one]);
    let base2 = g.ptradd(v.base, v.two);
    let gp_next = step_gp(g, (&c.sec.groups, &v.gp0), 2);
    let wfx_i = g.take();
    let mut p_next = vec![p2, base2];
    p_next.extend(gp_next);
    push_blk(g.f, (vec![], wfx_i), Term::Br(tgt(blks.pair_h, p_next)));
}

// TRLC-LINKS: REQ-TC-570
fn emit_odd_and_copyout(
    g: &mut Gen,
    c: &Cascade,
    (gd, blks, v): (&WfGuard, &WfBlocks, &WfVals),
) -> (Value, Value) {
    let op0_v = g.ptradd(v.base, v.one);
    let yp0_v = g.ptradd(gd.out0, v.off);
    let is_odd = g.cmp(Cond::Ne, v.has_odd, v.zero);
    let px_i = g.take();
    push_blk(
        g.f,
        (vec![], px_i),
        Term::CondBr(
            is_odd,
            tgt(blks.odd_pre, vec![]),
            tgt(blks.cout_pre, vec![]),
        ),
    );
    let (op, yp) = emit_odd_loop(g, (c, gd, v), (blks, op0_v, yp0_v));
    emit_copyout_loop(g, (c, gd, v), (blks, op0_v, yp0_v));
    (op, yp)
}

// TRLC-LINKS: REQ-TC-570
fn emit_odd_loop(
    g: &mut Gen,
    (c, gd, v): (&Cascade, &WfGuard, &WfVals),
    (blks, op0_v, yp0_v): (&WfBlocks, Value, Value),
) -> (Value, Value) {
    let addr_odd = sec_addrs(g, &c.sec, &v.gp0);
    let st_odd_init = load_states(g, &c.sec, &addr_odd);
    let op_i = g.take();
    let mut odd_init = vec![v.zero, op0_v, yp0_v];
    odd_init.extend(st_odd_init);
    push_blk(g.f, (vec![], op_i), Term::Br(tgt(blks.odd_h, odd_init)));
    let oi = g.f.new_value(Type::I32);
    let op = g.f.new_value(Type::Ptr(Space::Dm));
    let yp = g.f.new_value(g.f.ty(gd.out0));
    let st_odd: Vec<Value> = c.sec.states.iter().map(|s| g.f.new_value(s.ty)).collect();
    let oh_c = g.cmp(Cond::Lt, oi, v.m);
    let oh_i = g.take();
    let mut oh_params = vec![oi, op, yp];
    oh_params.extend(&st_odd);
    push_blk(
        g.f,
        (oh_params, oh_i),
        Term::CondBr(oh_c, tgt(blks.odd_b, vec![]), tgt(blks.odd_x, vec![])),
    );
    let ov_in = g.op((c.sec.x_ty, Opcode::Load, Imm::None), vec![op]);
    let (ov_out, st_odd_n) = emit_sec_body(g, (&c.sec, &gd.vmap, &addr_odd), (ov_in, &st_odd));
    store(&mut g.out, yp, ov_out);
    let oi2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![oi, v.one]);
    let op2 = g.ptradd(op, v.two);
    let yp2 = g.ptradd(yp, v.one);
    let ob_i = g.take();
    let mut odd_next = vec![oi2, op2, yp2];
    odd_next.extend(st_odd_n);
    push_blk(g.f, (vec![], ob_i), Term::Br(tgt(blks.odd_h, odd_next)));
    store_states(g, &c.sec, (&addr_odd, &st_odd));
    let ox_i = g.take();
    push_blk(g.f, (vec![], ox_i), Term::Br(tgt(blks.tile_l, vec![])));
    (op, yp)
}

// TRLC-LINKS: REQ-TC-570
fn emit_copyout_loop(
    g: &mut Gen,
    (c, gd, v): (&Cascade, &WfGuard, &WfVals),
    (blks, op0_v, yp0_v): (&WfBlocks, Value, Value),
) {
    push_blk(
        g.f,
        (vec![], vec![]),
        Term::Br(tgt(blks.cout_h, vec![v.zero, op0_v, yp0_v])),
    );
    let co = g.f.new_value(Type::I32);
    let cop = g.f.new_value(Type::Ptr(Space::Dm));
    let cyp = g.f.new_value(g.f.ty(gd.out0));
    let co_c = g.cmp(Cond::Lt, co, v.m);
    let coh_i = g.take();
    push_blk(
        g.f,
        (vec![co, cop, cyp], coh_i),
        Term::CondBr(co_c, tgt(blks.cout_b, vec![]), tgt(blks.tile_l, vec![])),
    );
    let cv = g.op((c.sec.x_ty, Opcode::Load, Imm::None), vec![cop]);
    store(&mut g.out, cyp, cv);
    let co2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![co, v.one]);
    let cop2 = g.ptradd(cop, v.two);
    let cyp2 = g.ptradd(cyp, v.one);
    let cob_i = g.take();
    push_blk(
        g.f,
        (vec![], cob_i),
        Term::Br(tgt(blks.cout_h, vec![co2, cop2, cyp2])),
    );
}

// TRLC-LINKS: REQ-TC-570
fn emit_epilogue_blocks(
    g: &mut Gen,
    (c, gd): (&Cascade, &WfGuard),
    (blks, v, moved): (&WfBlocks, &WfVals, Vec<Inst>),
) {
    let off2 = g.op((Type::I32, Opcode::Add, Imm::None), vec![v.off, v.m]);
    let tl_i = g.take();
    push_blk(g.f, (vec![], tl_i), Term::Br(tgt(blks.tile_h, vec![off2])));
    let rem2 = g.op(
        (Type::I32, Opcode::Sub, Imm::None),
        vec![v.rem_s, v.chunk_sec],
    );
    let gp_cn = step_gp(g, (&c.sec.groups, &v.gp_c), 2 * MAX_PAIRS);
    let cl_i = g.take();
    let mut ch_next = vec![rem2, gd.out0];
    ch_next.extend(gp_cn);
    push_blk(g.f, (vec![], cl_i), Term::Br(tgt(blks.chunk_h, ch_next)));
    push_blk(g.f, (vec![], vec![]), Term::Br(tgt(c.exit, vec![])));
    push_blk(g.f, (vec![], moved), Term::Br(c.slow_target.clone()));
}

// TRLC-LINKS: REQ-TC-570
/// Records all generated loop headers and proved disjointness assumptions for promotion.
fn record_facts(facts: &mut Facts, c: &Cascade, (blks, v, wp): (&WfBlocks, &WfVals, &WfPtrs)) {
    facts.headers.extend([
        blks.chunk_h,
        blks.tile_h,
        blks.cin_h,
        blks.pair_h,
        blks.wf_h,
        blks.odd_h,
        blks.cout_h,
    ]);
    let groups = &c.sec.groups;
    for x in 0..groups.len() {
        assume_buf_group(facts, (&groups[x], blks, v, wp), x);
        assume_pair_groups(facts, (groups, blks, v, wp), x);
    }
}

// TRLC-LINKS: REQ-TC-570
fn assume_buf_group(
    facts: &mut Facts,
    (group, blks, v, wp): (&Group, &WfBlocks, &WfVals, &WfPtrs),
    x: usize,
) {
    for g0 in [v.gp0[x], wp.gp1[x]].map(|b| group.words(b)) {
        facts.assume.push((blks.wf_h, g0, wp.rp));
        facts.assume.push((blks.wf_h, g0, wp.wp));
    }
    let odd = group.words(v.gp0[x]);
    facts.assume.push((blks.odd_h, odd, wp.op_odd));
    facts.assume.push((blks.odd_h, odd, wp.yp_odd));
}

// TRLC-LINKS: REQ-TC-570
fn assume_pair_groups(
    facts: &mut Facts,
    (groups, blks, v, wp): (&[Group], &WfBlocks, &WfVals, &WfPtrs),
    x: usize,
) {
    for (y, gy_gr) in groups.iter().enumerate() {
        if x == y || !(groups[x].store || gy_gr.store) {
            continue;
        }
        let pairs = [
            (v.gp0[x], v.gp0[y]),
            (v.gp0[x], wp.gp1[y]),
            (wp.gp1[x], v.gp0[y]),
            (wp.gp1[x], wp.gp1[y]),
        ];
        let words = |b| groups[x].words(b);
        facts
            .assume
            .extend(pairs.into_iter().map(|(a, b)| (blks.wf_h, words(a), b)));
        facts.assume.push((blks.odd_h, words(v.gp0[x]), v.gp0[y]));
    }
}
