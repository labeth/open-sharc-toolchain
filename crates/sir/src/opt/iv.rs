// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Loop strength reduction of indexed addresses (`strength_reduce`), linear-combination
//! analysis (`linear`), and merging of pointer induction variables (`merge_pointer_ivs`, docs/architecture.md).

use super::util::{
    apply_subst, collect_natural_body, const_of, def_of, defined_in_body, loop_latches, plain_inst,
    subst_block, Emitter,
};
use crate::ir::*;
use crate::verify::idoms;
use std::collections::{BTreeMap, BTreeSet};

mod runtime;
use runtime::{reduce_runtime_stride, share_runtime_index};

/// Single-latch natural loop with plain `br` entry and latch edges.
struct SimpleLoop {
    h: usize,
    latch: usize,
    entries: Vec<usize>,
    body: BTreeSet<usize>,
}

/// What the back edge adds to a counter: a constant, or a value from outside the loop.
#[derive(Clone, Copy)]
enum Step {
    By(i64),
    Of(Value),
}

/// Matched `ptradd base, linear(p)` candidate for [`strength_reduce`].
struct SrCand {
    b: usize,
    ii: usize,
    k: usize,
    pty: Type,
    step: Step,
    pa: Inst,
    sign: i64,
    inv: Option<Value>,
    inv_minus: bool,
    conv: bool,
    /// The constant factor of the whole index (`(i + inv) * scale`), 1 without one.
    scale: i64,
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Loop strength reduction of addresses: inside a loop with an induction parameter `i`
/// (`i' = i +/- c` on the single back edge), `ptradd base, e` with `e` = `i`, `i + inv`,
/// `inv + i`, `inv - i` or `-(i32)i` (base and inv defined outside the loop) becomes a new pointer
/// parameter stepped by the back edge, so the backend can use post-modify addressing. Such a
/// sum times a constant (`(i + inv) * c`, the index of an element of `c` words) too.
pub fn strength_reduce(f: &mut Function) {
    let mut guard = 0;
    while strength_reduce_one(f) && guard < 64 {
        guard += 1;
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Whether `v` is a conversion (or bitcast) of the counter `p` to i32.
fn counter_cast(f: &Function, v: Value, p: Value) -> bool {
    let conv = def_of(f, v).map(|(b, k)| &f.blocks[b].insts[k]);
    f.ty(v) == Type::I32
        && conv.is_some_and(|i| {
            !i.flags.sat && matches!(i.op, Opcode::Conv | Opcode::Bitcast) && i.args[0] == p
        })
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Strength-reduces one eligible address computation in `f`, returning whether any changed.
fn strength_reduce_one(f: &mut Function) -> bool {
    let idom = idoms(f);
    let preds = f.preds();
    for h in 1..f.blocks.len() {
        let Some(lp) = find_simple_loop(f, (&idom, &preds), h) else {
            continue;
        };
        if let Some(cand) = find_sr_in_loop(f, &lp) {
            rewrite_sr_cand(f, &lp, &cand);
            return true;
        }
        if reduce_runtime_stride(f, &lp) || share_runtime_index(f, &lp) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Recognises a single-latch loop at header `h` whose latch and entry edges are plain `br h(...)`.
fn find_simple_loop(
    f: &Function,
    (idom, preds): (&[Option<Block>], &[Vec<Block>]),
    h: usize,
) -> Option<SimpleLoop> {
    let latches = loop_latches(idom, preds, h);
    if latches.len() != 1 {
        return None;
    }
    let latch = latches[0];
    let entries: Vec<usize> = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|&p| p != latch)
        .collect();
    if entries.is_empty() || !br_targets(f, latch, h) {
        return None;
    }
    if !entries.iter().all(|&e| br_targets(f, e, h)) {
        return None;
    }
    let body = collect_natural_body(preds, h, &[latch]);
    Some(SimpleLoop {
        h,
        latch,
        entries,
        body,
    })
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Returns whether block `b` ends in an unconditional `br` to header `h`.
fn br_targets(f: &Function, b: usize, h: usize) -> bool {
    matches!(&f.blocks[b].term, Term::Br(t) if t.block.0 as usize == h)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Extracts the constant step `c` when `la` is `p + c`, `c + p`, or `p - (-c)`.
fn counter_step(f: &Function, p: Value, la: Value) -> Option<i64> {
    let (b, idx) = def_of(f, la)?;
    let i = &f.blocks[b].insts[idx];
    if i.flags.sat {
        return None;
    }
    let raw = match i.op {
        Opcode::Add if i.args[0] == p => const_of(f, i.args[1]),
        Opcode::Add if i.args[1] == p => const_of(f, i.args[0]),
        Opcode::Sub if i.args[0] == p => const_of(f, i.args[1]).map(|c| -c),
        _ => None,
    }?;
    Some(raw as i32 as i64)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// The [`Step`] from the counter `p` to `la`.
fn step_of(f: &Function, lp: &SimpleLoop, (p, la): (Value, Value)) -> Option<Step> {
    if let Some(c) = counter_step(f, p, la) {
        return Some(Step::By(c));
    }
    let (b, k) = def_of(f, la)?;
    let i = &f.blocks[b].insts[k];
    let m = match i.args[..] {
        [a, m] | [m, a] if a == p => m,
        _ => return None,
    };
    let sum = i.op == Opcode::Add && !i.flags.sat;
    (sum && !defined_in_body(f, &lp.body, m)).then_some(Step::Of(m))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Matches `p * c`, `c * p`, or `p << c` (non-saturating, `0 < |c| < 2^20`), returning `c`.
fn scaled_counter(f: &Function, p: Value, v: Value) -> Option<i64> {
    let (db, di) = def_of(f, v)?;
    let i = &f.blocks[db].insts[di];
    match i.op {
        Opcode::Mul if !i.flags.sat => scaled_mul(f, i, p),
        Opcode::Shl if i.args[0] == p => const_of(f, i.args[1])
            .filter(|k| (0..20).contains(k))
            .map(|k| 1i64 << k),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Extracts the constant factor `c` from `p * c` or `c * p` when `0 < |c| < 2^20`.
fn scaled_mul(f: &Function, i: &Inst, p: Value) -> Option<i64> {
    let other = if i.args[0] == p {
        i.args[1]
    } else if i.args[1] == p {
        i.args[0]
    } else {
        return None;
    };
    const_of(f, other)
        .map(|c| c as i32 as i64)
        .filter(|&c| c != 0 && c.abs() < 1 << 20)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Matches `idx` as `sign * p + inv` (with `inv_minus` when subtracted from `inv` or negated).
fn linear_index(
    f: &Function,
    (body, p): (&BTreeSet<usize>, Value),
    idx: Value,
) -> Option<(i64, Option<Value>, bool)> {
    if idx == p {
        return Some((1, None, false));
    }
    let (db, di) = def_of(f, idx)?;
    let i = &f.blocks[db].insts[di];
    if let Some(hit) = linear_add_sub(f, (body, p), i) {
        return Some(hit);
    }
    scaled_counter(f, p, idx).map(|c| (c, None, false))
}

/// A sum of the counter and an invariant ([`linear_add_sub`]): the sign of the counter, the
/// invariant, and whether the counter is subtracted from it.
type Sum = (i64, Option<Value>, bool);

// TRLC-LINKS: REQ-TC-053, REQ-TC-216, REQ-TC-1560
/// Matches `idx` as `(sign * p + inv) * c`, `c * (...)` or `(...) << k`: a sum with the
/// counter scaled as a whole, the index of an element of several words (`x[j + i]` of a
/// two-word type). Returns the sum's form ([`linear_add_sub`]) and `c` (`0 < |c| < 2^20`).
fn scaled_sum(
    f: &Function,
    (body, p): (&BTreeSet<usize>, Value),
    idx: Value,
) -> Option<(Sum, i64)> {
    let (db, di) = def_of(f, idx)?;
    let i = &f.blocks[db].insts[di];
    if i.flags.sat {
        return None;
    }
    let small = |c: &i64| *c != 0 && c.abs() < 1 << 20;
    let (sum, c) = match i.op {
        Opcode::Mul => match (const_of(f, i.args[0]), const_of(f, i.args[1])) {
            (_, Some(c)) => (i.args[0], c as i32 as i64),
            (Some(c), _) => (i.args[1], c as i32 as i64),
            _ => return None,
        },
        Opcode::Shl => {
            let k = const_of(f, i.args[1]).filter(|k| (0..20).contains(k))?;
            (i.args[0], 1i64 << k)
        }
        _ => return None,
    };
    let (sb, si) = def_of(f, sum)?;
    let hit = linear_add_sub(f, (body, p), &f.blocks[sb].insts[si])?;
    Some((hit, c)).filter(|(_, c)| small(c))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Matches `add`/`sub`/`neg` forms of `linear_index`.
fn linear_add_sub(
    f: &Function,
    (body, p): (&BTreeSet<usize>, Value),
    i: &Inst,
) -> Option<(i64, Option<Value>, bool)> {
    if i.flags.sat {
        return None;
    }
    match i.op {
        Opcode::Add => linear_add(f, (body, p), i),
        Opcode::Sub if i.args[1] == p && !defined_in_body(f, body, i.args[0]) => {
            Some((-1, Some(i.args[0]), true))
        }
        Opcode::Neg if i.args[0] == p => Some((-1, None, true)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Matches `p + inv`, `inv + p`, `c*p + inv`, or `inv + c*p` where `inv` is loop-invariant.
fn linear_add(
    f: &Function,
    (body, p): (&BTreeSet<usize>, Value),
    i: &Inst,
) -> Option<(i64, Option<Value>, bool)> {
    let (a, b) = (i.args[0], i.args[1]);
    if a == p && !defined_in_body(f, body, b) {
        return Some((1, Some(b), false));
    }
    if b == p && !defined_in_body(f, body, a) {
        return Some((1, Some(a), false));
    }
    if let Some(c) = scaled_counter(f, p, a).filter(|_| !defined_in_body(f, body, b)) {
        return Some((c, Some(b), false));
    }
    scaled_counter(f, p, b)
        .filter(|_| !defined_in_body(f, body, a))
        .map(|c| (c, Some(a), false))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Matches `idx` directly or through an unsigned-to-`i32` modular conversion/negation.
fn match_ptradd_index(
    f: &Function,
    (body, p, pty): (&BTreeSet<usize>, Value, Type),
    idx: Value,
) -> Option<(i64, Option<Value>, bool, bool)> {
    if let Some((sign, inv, inv_minus)) = linear_index(f, (body, p), idx) {
        return Some((sign, inv, inv_minus, false));
    }
    if pty == Type::I32 {
        return None;
    }
    let (db, di) = def_of(f, idx)?;
    let i = &f.blocks[db].insts[di];
    if matches!(i.op, Opcode::Conv | Opcode::Bitcast) && f.ty(i.args[0]) == pty {
        let (sign, inv, inv_minus) = linear_index(f, (body, p), i.args[0])?;
        return Some((sign, inv, inv_minus, true));
    }
    let (c, minus) = scaled_cast(f, p, (idx, i))?;
    Some((c, None, minus, true))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// The factor of `idx`, the instruction `i` on the converted counter `p`, and whether it is a
/// negation. Struct indexing converts the unsigned subscript before scaling by the row size.
/// Modular multiplication preserves the same low 32 bits whether the conversion is before or
/// after the multiply.
fn scaled_cast(f: &Function, p: Value, (idx, i): (Value, &Inst)) -> Option<(i64, bool)> {
    if !matches!(i.op, Opcode::Neg | Opcode::Mul | Opcode::Shl) || i.flags.sat {
        return None;
    }
    let cast = *i.args.iter().find(|&&a| counter_cast(f, a, p))?;
    if i.op == Opcode::Neg {
        return Some((-1, true));
    }
    scaled_counter(f, cast, idx).map(|c| (c, false))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Searches `lp` for the first strength-reducible `ptradd` across all integer header counters.
fn find_sr_in_loop(f: &Function, lp: &SimpleLoop) -> Option<SrCand> {
    let mut blocks: Vec<usize> = lp.body.iter().copied().collect();
    blocks.sort();
    for (k, &p) in f.blocks[lp.h].params.iter().enumerate() {
        if let Some(cand) = find_sr_for_param(f, lp, (&blocks, k, p)) {
            return Some(cand);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Searches `blocks` for a `ptradd` linear in header counter `(k, p)`.
fn find_sr_for_param(
    f: &Function,
    lp: &SimpleLoop,
    (blocks, k, p): (&[usize], usize, Value),
) -> Option<SrCand> {
    let pty = f.ty(p);
    if !matches!(pty, Type::I32 | Type::U32) {
        return None;
    }
    let Term::Br(t) = &f.blocks[lp.latch].term else {
        unreachable!();
    };
    let step = step_of(f, lp, (p, t.args[k]))?;
    for &b in blocks {
        if let Some(cand) = find_sr_in_block(f, lp, (b, k, p, pty, step)) {
            return Some(cand);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-1560
/// Whether `v` is the address of a 40-bit load or store of `f`, or becomes one in at most
/// `depth` steps, each a further `ptradd` (a member of a structure) or the block parameter
/// it is passed to (the pointer of an inner loop that was reduced before). A 40-bit
/// access has no addressing by a data-register index.
fn addresses_f40(f: &Function, v: Value, depth: usize) -> bool {
    let insts = f.blocks.iter().flat_map(|b| &b.insts);
    let direct = |i: &Inst| match i.op {
        Opcode::Load => i.args[0] == v && i.ty == Some(Type::F40),
        Opcode::Store => i.args[0] == v && f.ty(i.args[1]) == Type::F40,
        _ => false,
    };
    if insts.clone().any(direct) {
        return true;
    }
    if depth == 0 {
        return false;
    }
    let next = |r: Value| addresses_f40(f, r, depth - 1);
    let member = |i: &Inst| i.op == Opcode::PtrAdd && i.args[0] == v && i.result.is_some_and(next);
    let passed = |t: &Target| {
        let params = &f.blocks[t.block.0 as usize].params;
        let at = |(k, a): (usize, &Value)| *a == v && params.get(k).is_some_and(|p| next(*p));
        t.args.iter().enumerate().any(at)
    };
    let targets = f.blocks.iter().flat_map(|b| b.term.targets());
    insts.clone().any(member) || targets.into_iter().any(passed)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216, REQ-TC-1560
/// Scans block `b` for a matching `ptradd base, linear(p)` instruction, or the `ptradd` of
/// a 40-bit access or a fixed row offset whose index is a scaled sum.
fn find_sr_in_block(
    f: &Function,
    lp: &SimpleLoop,
    (b, k, p, pty, step): (usize, usize, Value, Type, Step),
) -> Option<SrCand> {
    for (ii, pa) in f.blocks[b].insts.iter().enumerate() {
        if pa.op != Opcode::PtrAdd || defined_in_body(f, &lp.body, pa.args[0]) {
            continue;
        }
        let plain = match_ptradd_index(f, (&lp.body, p, pty), pa.args[1]).map(|m| (m, 1));
        let scaled = || {
            let ((sign, inv, inv_minus), c) = scaled_sum(f, (&lp.body, p), pa.args[1])?;
            // For rows (i + constant) * width, the entire starting offset
            // folds at a constant entry. Carry one DAG pointer instead of
            // doing an add, multiply and dynamic MODIFY on every row.
            let fixed = inv.is_some_and(|v| const_of(f, v).is_some())
                && lp.entries.iter().all(|&e| matches!(&f.blocks[e].term, Term::Br(t) if const_of(f, t.args[k]).is_some()));
            // A step known only at run time keeps its multiple in a modify register.
            let worth = fixed || matches!(step, Step::Of(_)) || addresses_f40(f, pa.result?, 3);
            worth.then_some(((sign, inv, inv_minus, false), c))
        };
        let Some(((sign, inv, inv_minus, conv), scale)) = plain.or_else(scaled) else {
            continue;
        };
        return Some(SrCand {
            b,
            ii,
            k,
            pty,
            step,
            pa: pa.clone(),
            sign,
            inv,
            inv_minus,
            conv,
            scale,
        });
    }
    None
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Emits the invariant-plus-counter entry offset when `cand.inv` is `Some(iv)`.
fn emit_entry_with_inv(em: &mut Emitter, cand: &SrCand, (p0, iv): (Value, Value)) -> Value {
    let pty = cand.pty;
    if !cand.inv_minus && cand.sign != 1 {
        let c = em.konst(pty, cand.sign);
        let m = em.push(Opcode::Mul, pty, vec![p0, c]);
        return em.push(Opcode::Add, pty, vec![m, iv]);
    }
    let (op, args) = if cand.inv_minus {
        (Opcode::Sub, vec![iv, p0])
    } else {
        (Opcode::Add, vec![p0, iv])
    };
    em.push(op, pty, args)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Emits the initial entry-edge offset expression for `cand` given entry counter `p0`.
fn emit_entry_offset(f: &mut Function, cand: &SrCand, p0: Value) -> (Vec<Inst>, Value) {
    let mut out = Vec::new();
    let mut em = Emitter { f, out: &mut out };
    let pty = cand.pty;
    let off = match cand.inv {
        Some(iv) => emit_entry_with_inv(&mut em, cand, (p0, iv)),
        None if cand.inv_minus => em.push(Opcode::Neg, pty, vec![p0]),
        None if cand.sign != 1 => {
            let c = em.konst(pty, cand.sign);
            em.push(Opcode::Mul, pty, vec![p0, c])
        }
        None => p0,
    };
    let off = if cand.scale != 1 {
        let c = em.konst(pty, cand.scale);
        em.push(Opcode::Mul, pty, vec![off, c])
    } else {
        off
    };
    let off = if cand.conv {
        em.push(Opcode::Conv, Type::I32, vec![off])
    } else {
        off
    };
    (out, off)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Emits what each round adds to the address of `cand`.
fn emit_step(em: &mut Emitter, cand: &SrCand) -> Value {
    let factor = cand.sign * cand.scale;
    let m = match cand.step {
        Step::By(c) => return em.konst(Type::I32, (factor * c) as i32 as i64),
        Step::Of(m) if cand.pty == Type::I32 => m,
        Step::Of(m) => em.push(Opcode::Conv, Type::I32, vec![m]),
    };
    let c = em.konst(Type::I32, factor as i32 as i64);
    em.push(Opcode::Mul, Type::I32, vec![m, c])
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-216
/// Rewrites `lp` to carry `cand`'s address as a stepped pointer parameter `q`.
fn rewrite_sr_cand(f: &mut Function, lp: &SimpleLoop, cand: &SrCand) {
    let pt = f.ty(cand.pa.result.unwrap());
    let base = cand.pa.args[0];
    let q = f.add_param(Block(lp.h as u32), pt);
    for &e in &lp.entries {
        let Term::Br(t) = &f.blocks[e].term else {
            unreachable!();
        };
        let p0 = t.args[cand.k];
        let (mut insts, off) = emit_entry_offset(f, cand, p0);
        let q0 = Emitter { f, out: &mut insts }.push(Opcode::PtrAdd, pt, vec![base, off]);
        f.blocks[e].insts.extend(insts);
        if let Term::Br(t) = &mut f.blocks[e].term {
            t.args.push(q0);
        }
    }
    let mut step_insts = Vec::new();
    let qn = {
        let mut em = Emitter {
            f,
            out: &mut step_insts,
        };
        let c = emit_step(&mut em, cand);
        em.push(Opcode::PtrAdd, pt, vec![q, c])
    };
    f.blocks[lp.latch].insts.extend(step_insts);
    if let Term::Br(t) = &mut f.blocks[lp.latch].term {
        t.args.push(qn);
    }
    let r = cand.pa.result.unwrap();
    f.blocks[cand.b].insts.remove(cand.ii);
    let map = BTreeMap::from([(r, q)]);
    apply_subst(f, &map);
    if matches!(cand.step, Step::Of(_)) {
        // The step of the pointer is a product that stands in the loop.
        crate::opt::licm(f);
    }
}

type Lin = (BTreeMap<Value, u32>, u32);

// TRLC-LINKS: REQ-TC-216
/// Computes `x + m * y` modulo 2^32 on linear combinations of leaf values.
fn lin_add(mut x: Lin, y: Lin, m: u32) -> Lin {
    for (l, n) in y.0 {
        let e = x.0.entry(l).or_insert(0);
        *e = e.wrapping_add(n.wrapping_mul(m));
    }
    x.0.retain(|_, n| *n != 0);
    (x.0, x.1.wrapping_add(y.1.wrapping_mul(m)))
}

// TRLC-LINKS: REQ-TC-216
/// Scales linear combination `x` by `m` modulo 2^32.
fn lin_scale(x: Lin, m: u32) -> Lin {
    lin_add((BTreeMap::new(), 0), x, m)
}

// TRLC-LINKS: REQ-TC-216
/// A value as a linear combination of leaf values plus a constant, modulo 2^32: through
/// `ptradd`, `add`, `sub`, `neg` and multiplication or left shift by constants (all
/// wrapping, without saturation).
pub(crate) fn linear(f: &Function, v: Value, depth: u32) -> Lin {
    let leaf = || (BTreeMap::from([(v, 1u32)]), 0u32);
    if depth == 0 {
        return leaf();
    }
    let Some((b, k)) = def_of(f, v) else {
        return leaf();
    };
    let i = &f.blocks[b].insts[k];
    let int = |t: Type| matches!(t, Type::I32 | Type::U32 | Type::Ptr(_));
    if i.flags.sat || !i.ty.is_some_and(int) {
        return leaf();
    }
    linear_inst(f, i, depth - 1).unwrap_or_else(leaf)
}

// TRLC-LINKS: REQ-TC-216
/// Evaluates one linear instruction at remaining recursion budget `rem`.
fn linear_inst(f: &Function, i: &Inst, rem: u32) -> Option<Lin> {
    match i.op {
        Opcode::Const => linear_const(i),
        Opcode::PtrAdd | Opcode::Add => Some(lin_add(
            linear(f, i.args[0], rem),
            linear(f, i.args[1], rem),
            1,
        )),
        Opcode::Sub => Some(lin_add(
            linear(f, i.args[0], rem),
            linear(f, i.args[1], rem),
            u32::MAX,
        )),
        Opcode::Neg => Some(lin_scale(linear(f, i.args[0], rem), u32::MAX)),
        Opcode::Mul => linear_mul(f, i, rem),
        Opcode::Shl => linear_shl(f, i, rem),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-216
/// Evaluates an integer constant for [`linear`].
fn linear_const(i: &Inst) -> Option<Lin> {
    match i.imm {
        Imm::Int(n) => Some((BTreeMap::new(), n as u32)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-216
/// Evaluates a constant-shift `shl` for [`linear`].
fn linear_shl(f: &Function, i: &Inst, rem: u32) -> Option<Lin> {
    const_of(f, i.args[1])
        .filter(|c| (0..32).contains(c))
        .map(|c| lin_scale(linear(f, i.args[0], rem), 1 << c))
}

// TRLC-LINKS: REQ-TC-216
/// Evaluates `mul` by a constant on either side for [`linear`].
fn linear_mul(f: &Function, i: &Inst, rem: u32) -> Option<Lin> {
    match (const_of(f, i.args[0]), const_of(f, i.args[1])) {
        (_, Some(c)) => Some(lin_scale(linear(f, i.args[0], rem), c as u32)),
        (Some(c), _) => Some(lin_scale(linear(f, i.args[1], rem), c as u32)),
        _ => None,
    }
}

/// Header and edge-argument tables for a loop examined by [`merge_pointer_ivs`].
struct MergeLoop {
    params: Vec<Value>,
    largs: Vec<Value>,
    eargs: Vec<Vec<Value>>,
}

// TRLC-LINKS: REQ-TC-243
/// Merges pointer induction parameters of one loop that walk the same stream: a header
/// parameter `q2` whose latch value is `q2 + s` while another's, `q1`, is `q1 + s`, and
/// whose entry values are `q1`'s plus the same constant `k` on every entry edge, is
/// `q1 + k` at every arrival at the header (by induction over the back edge). Its uses then
/// read `ptradd q1, k`, so the accesses go through one pointer at constant offsets, as
/// `w[2 * i]` and `w[2 * i + 1]` (the backend pairs such accesses for the two processing
/// elements, sharc-cc `slp`). The dead parameter is removed afterwards.
pub fn merge_pointer_ivs(f: &mut Function) {
    let idom = idoms(f);
    let preds = f.preds();
    for h in 1..f.blocks.len() {
        let Some(lp) = find_merge_loop(f, (&idom, &preds), h) else {
            continue;
        };
        pack_local_streams(f, &lp);
        let map = find_iv_merges(f, &lp);
        for (q2, (q1, k)) in map {
            rewrite_merged_iv(f, q2, (q1, k));
        }
    }
}

// TRLC-LINKS: REQ-TC-243
/// The two local arrays that `a` and `b` allocate, and their size, if it is small and the
/// same and neither needs a special alignment.
fn equal_arrays(a: &Inst, b: &Inst) -> Option<(Value, Value, i64)> {
    let plain = |i: &Inst| i.op == Opcode::Stack && !i.flags.al;
    match a.imm {
        Imm::Int(n @ 2..=31) if plain(a) && plain(b) && a.imm == b.imm => {
            Some((a.result?, b.result?, n))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-243
/// The addresses derived from array `v` serve only plain loads, stores and offsets.
fn only_accessed(f: &Function, v: Value) -> bool {
    use Opcode::*;
    let Some(may) = crate::noalias::derived(f, v) else {
        return false;
    };
    let derived = |p: &Value| may[p.0 as usize];
    let access = |i: &Inst| !i.flags.al && matches!(i.op, PtrAdd | Load | Store);
    let returned = |b: &BlockData| matches!(&b.term, Term::Ret(Some(r)) if derived(r));
    f.blocks.iter().all(|b| {
        let mut users = b.insts.iter().filter(|i| i.args.iter().any(derived));
        !returned(b) && users.all(access)
    })
}

// TRLC-LINKS: REQ-TC-243
/// Two small, private arrays traversed in lockstep can share a cursor if we
/// give them a fixed displacement. Never expose the new layout to address
/// comparisons, escaping pointers or accesses requiring special alignment.
fn pack_local_streams(f: &mut Function, lp: &MergeLoop) {
    let [entry] = lp.eargs.as_slice() else { return };
    // Strength reduction still spells a zero start as ptradd(slot, 0).
    let step = |slot| {
        entry.iter().enumerate().find_map(|(k, &v)| {
            let stride = ptr_iv_step(f, lp.params[k], lp.largs[k])?;
            let (terms, offset) = linear(f, v, 4);
            (offset == 0 && terms.len() == 1 && terms.get(&slot) == Some(&1)).then_some(stride)
        })
    };
    let pair = f.blocks[0]
        .insts
        .windows(2)
        .enumerate()
        .find_map(|(idx, w)| {
            let (x, y, n) = equal_arrays(&w[0], &w[1])?;
            let lockstep = step(x)? == step(y)?;
            (lockstep && only_accessed(f, x) && only_accessed(f, y)).then_some((idx, x, n))
        });
    let Some((idx, x, n)) = pair else { return };
    let offset = f.new_value(Type::I32);
    let mut c = plain_inst((Some(offset), Some(Type::I32)), Opcode::Const, vec![]);
    c.imm = Imm::Int(n);
    let insts = &mut f.blocks[0].insts;
    insts[idx].imm = Imm::Int(2 * n);
    let second = &mut insts[idx + 1];
    *second = plain_inst((second.result, second.ty), Opcode::PtrAdd, vec![x, offset]);
    insts.insert(idx + 1, c);
}

// TRLC-LINKS: REQ-TC-243
/// Collects header parameters and branch arguments for a single-latch loop at `h`.
fn find_merge_loop(
    f: &Function,
    (idom, preds): (&[Option<Block>], &[Vec<Block>]),
    h: usize,
) -> Option<MergeLoop> {
    let latches = loop_latches(idom, preds, h);
    if latches.len() != 1 {
        return None;
    }
    let latch = latches[0];
    let entries: Vec<usize> = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|&p| p != latch)
        .collect();
    if entries.is_empty() {
        return None;
    }
    let largs = br_args_to(f, latch, h)?;
    let eargs: Vec<Vec<Value>> = entries
        .iter()
        .map(|&e| br_args_to(f, e, h))
        .collect::<Option<_>>()?;
    Some(MergeLoop {
        params: f.blocks[h].params.clone(),
        largs,
        eargs,
    })
}

// TRLC-LINKS: REQ-TC-243
/// Returns branch arguments if block `b` ends in an unconditional `br` to `h`.
fn br_args_to(f: &Function, b: usize, h: usize) -> Option<Vec<Value>> {
    match &f.blocks[b].term {
        Term::Br(t) if t.block.0 as usize == h => Some(t.args.clone()),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-243
/// Computes constant step `s` when header pointer parameter `q` steps by `q + s` on the latch.
fn ptr_iv_step(f: &Function, q: Value, la: Value) -> Option<u32> {
    if !matches!(f.ty(q), Type::Ptr(_)) {
        return None;
    }
    let (mut t, c) = linear(f, la, 4);
    (t.remove(&q) == Some(1) && t.is_empty()).then_some(c)
}

// TRLC-LINKS: REQ-TC-243
/// Returns the constant non-negative offset `a2 - a1 <= 2^20` if identical on every entry edge.
fn entry_const_diff(f: &Function, eargs: &[Vec<Value>], (k1, k2): (usize, usize)) -> Option<i64> {
    let mut kk: Option<u32> = None;
    for ea in eargs {
        let (t1, c1) = crate::jamdep::linear_addr(f, ea[k1]);
        let (t2, c2) = crate::jamdep::linear_addr(f, ea[k2]);
        let d = c2.wrapping_sub(c1);
        if t1 != t2 || kk.is_some_and(|x| x != d) {
            return None;
        }
        kk = Some(d);
    }
    let kc = kk? as i32;
    (0..=1 << 20).contains(&kc).then_some(kc as i64)
}

// TRLC-LINKS: REQ-TC-243
/// Finds `q2 -> (q1, k)` pairs of pointer induction parameters sharing a constant-offset stream.
fn find_iv_merges(f: &Function, lp: &MergeLoop) -> BTreeMap<Value, (Value, i64)> {
    let steps: Vec<Option<u32>> = (0..lp.params.len())
        .map(|k| ptr_iv_step(f, lp.params[k], lp.largs[k]))
        .collect();
    let mut map = BTreeMap::new();
    let mut merged = BTreeSet::new();
    let mut targets = BTreeSet::new();
    for k2 in 0..lp.params.len() {
        let Some(s2) = steps[k2] else { continue };
        if targets.contains(&k2) {
            continue;
        }
        let Some((k1, off)) = find_base_iv(f, lp, (&steps, &merged, k2, s2)) else {
            continue;
        };
        map.insert(lp.params[k2], (lp.params[k1], off));
        merged.insert(k2);
        targets.insert(k1);
    }
    map
}

// TRLC-LINKS: REQ-TC-243
/// Finds the first surviving parameter `k1` from which `k2` differs by a constant offset.
fn find_base_iv(
    f: &Function,
    lp: &MergeLoop,
    (steps, merged, k2, s2): (&[Option<u32>], &BTreeSet<usize>, usize, u32),
) -> Option<(usize, i64)> {
    for (k1, &s1) in steps.iter().enumerate() {
        if k1 == k2 || merged.contains(&k1) {
            continue;
        }
        if s1 != Some(s2) || f.ty(lp.params[k1]) != f.ty(lp.params[k2]) {
            continue;
        }
        if let Some(off) = entry_const_diff(f, &lp.eargs, (k1, k2)) {
            return Some((k1, off));
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-243
/// Returns whether block `blk` references value `v` in any instruction or terminator.
fn block_uses(blk: &BlockData, v: Value) -> bool {
    if blk.insts.iter().any(|i| i.args.contains(&v)) {
        return true;
    }
    blk.term.uses().into_iter().any(|u| u == v)
}

// TRLC-LINKS: REQ-TC-243
/// Replaces every block's uses of `q2` with `ptradd q1, k` inserted at the top of that block.
fn rewrite_merged_iv(f: &mut Function, q2: Value, (q1, k): (Value, i64)) {
    let ty = f.ty(q2);
    for b in 0..f.blocks.len() {
        if !block_uses(&f.blocks[b], q2) {
            continue;
        }
        let c = f.new_value(Type::I32);
        let r = f.new_value(ty);
        let one = BTreeMap::from([(q2, r)]);
        let blk = &mut f.blocks[b];
        subst_block(blk, &one);
        blk.insts.insert(
            0,
            plain_inst((Some(r), Some(ty)), Opcode::PtrAdd, vec![q1, c]),
        );
        blk.insts.insert(
            0,
            Inst {
                result: Some(c),
                ty: Some(Type::I32),
                op: Opcode::Const,
                flags: Flags::default(),
                imm: Imm::Int(k),
                args: vec![],
            },
        );
    }
}
