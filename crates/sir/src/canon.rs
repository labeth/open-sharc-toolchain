// ENGMODEL-OWNER-UNIT: FU-TC-SIR-LOOPOPT
//! Counted-loop canonicalisation: every counted loop is brought to the one shape that
//! `opt::unroll_small_loops` and the backend's hardware-loop finder (sharc-cc
//! `isel::find_hw_loops`) accept: a header holding only `c = cmp.lt i, n` on a counter
//! stepped by `add i, 1`, with `n` defined outside the loop and the loop body on the true
//! edge.
//!
//! Shapes handled, for a loop whose header holds only the exit compare of an `i32` header
//! parameter `i` against a loop-invariant bound and whose back edge passes `i + s` or
//! `i - s` for a constant `s`:
//!
//! * the exit on the true edge (`for (...; !(i < n); ...)` after cfront): edges swapped,
//!   condition inverted (integers only);
//! * operands swapped (`n > i`);
//! * `i <= n`, step +1: `i < n + 1`;
//! * `i != n`, step +1: `i < n`;
//! * every other step and the downward forms `i > a`, `i >= a`, `i != a` (step -1): a new
//!   `u32` counter `j` from 0 with `cmp.lt j, t`, where the trip count `t` is computed once
//!   on the entry edge (`i0 < n ? (n - i0 - 1) / s + 1 : 0`, and mirrored downwards). The
//!   old counter stays an ordinary induction variable of the body.
//!
//! * `i < n`, step a power of two that the loop leaves alone (`1 << s`, or `m` of an outer
//!   `m <<= 1`): the same counter `j`, the division a shift ([`power`]).
//!
//! Every other step keeps the number of rounds for all values: `trips` counts them without
//! overflow. Moving a bound by one and reading `!=` as an order do so only while the bound is
//! not the last value of `int` and the counter starts on the near side of it. Constants show
//! that directly. With other values the rewrite rests on C's rule that signed overflow is
//! undefined (C11 §6.5p5; `i32` in `sir` is C's `int`, unsigned C types lower to `u32`), and
//! the rule helps only if the test is the one way out ([`ends_at_test`]): then `i <= INT_MAX`,
//! and `i != n` entered with `i > n`, must step the counter past `INT_MAX`. A `break`, a
//! `return` or a call that does not come back may leave long before that, in a program
//! without any overflow, and such a loop stays as it is. The wrap of a `u32` counter is defined
//! behaviour: it is rewritten only if its constant ends show that it reaches the bound without one
//! ([`unsigned_trips`]).
//!
//! Translation validation finds a loop that wrongly keeps the rewrite and leaves by a second
//! edge. It leaves out the inputs on which a side runs more than k rounds (`PROVEN-UP-TO-K`),
//! and takes every call to come back, so it does not see a call that ends the program;
//! `tests/loops.rs` has that case. The recorded decision is in model/decisions.yml
//! (ADR-TC-LOOP-CANON).

use crate::ir::*;
use crate::opt::{const_of, def_of};
use crate::verify::{dominates, idoms};

mod power;

// TRLC-LINKS: REQ-TC-208
// ENGMODEL-LINKS: IF-TC-SIR-PASS, FLOW-TC-COMPILE-PASSES
/// Runs [`canon_one`] on every loop header; true if anything changed.
pub fn canon_loops(f: &mut Function) -> bool {
    let mut any = false;
    for h in 1..f.blocks.len() {
        any |= combine_bounds(f, h).is_some();
        any |= offset_counter(f, h);
        any |= canon_one(f, h);
    }
    any
}

/// A header test `i < end` whose true edge leads to a second test `i < n` in `second`; both
/// failures leave the loop with identical values. `next`: where the loop goes on.
struct TwoBounds {
    second: usize,
    entry: usize,
    bounds: [Value; 2],
    next: Target,
}

// TRLC-LINKS: REQ-TC-208
/// The compare and the edges of a block that holds only `c = cmp.lt a, b; cbr c`.
fn lt_test(b: &BlockData) -> Option<(&Inst, &Target, &Target)> {
    let (Term::CondBr(c, yes, no), [i]) = (&b.term, &b.insts[..]) else {
        return None;
    };
    let lt = i.op == Opcode::Cmp && i.imm == Imm::Cond(Cond::Lt);
    (lt && i.result == Some(*c) && b.wcet_guard.is_none()).then_some((i, yes, no))
}

// TRLC-LINKS: REQ-TC-208
/// Block `j` takes no values, is entered from one place, and the two `tests` are used only
/// once, by their branches.
fn only_follows(f: &Function, j: usize, tests: [Value; 2]) -> bool {
    let plain = f.blocks[j].params.is_empty() && f.preds()[j].len() == 1;
    plain && tests.iter().all(|t| uses(f, *t) == 1)
}

// TRLC-LINKS: REQ-TC-208
/// The [`TwoBounds`] of the loop with header `h`.
fn two_bounds(f: &Function, h: usize) -> Option<TwoBounds> {
    let (a, t, exit) = lt_test(&f.blocks[h])?;
    let j = t.block.0 as usize;
    let (b, next, no) = lt_test(&f.blocks[j])?;
    let i = a.args[0];
    let counter = f.ty(i) == Type::I32 && f.blocks[h].params.contains(&i);
    let same = (i, exit) == (b.args[0], no);
    if !counter || !same || !only_follows(f, j, [a.result?, b.result?]) {
        return None;
    }
    let (_, entry, body) = loop_edges(f, h)?;
    let bounds = [a.args[1], b.args[1]];
    let inside = body[j] && !body[exit.block.0 as usize];
    let invariant = !bounds.iter().any(|v| defined_in(f, &body, *v));
    (inside && invariant).then(|| TwoBounds {
        second: j,
        entry,
        bounds,
        next: next.clone(),
    })
}

// TRLC-LINKS: REQ-TC-208
/// `i < end && i < n` has one invariant upper bound when both failures
/// leave with identical values. Keep the signed minimum in the preheader.
fn combine_bounds(f: &mut Function, h: usize) -> Option<()> {
    let two = two_bounds(f, h)?;
    let min = (Type::I32, Opcode::Min, Imm::None);
    let (limit, min) = mk(f, min, two.bounds.to_vec());
    f.blocks[two.entry].insts.push(min);
    f.blocks[h].insts[0].args[1] = limit;
    f.blocks[h].prob = None;
    let second = &mut f.blocks[two.second];
    second.insts.clear();
    second.term = Term::Br(two.next);
    second.prob = None;
    Some(())
}

/// A header `t = add i, c; x = cmp.lt t, n; cbr x, B(), X()` of a loop stepping `i` by one
/// (`for (k = 0; k + 1 < n; k++)`): the header parameter `i`, the add and its constant.
struct Offset {
    ipos: usize,
    add: Value,
    c: Value,
    ty: Type,
}

// TRLC-LINKS: REQ-TC-208
/// The header's `t = add i, c; x = cmp.lt t, n; cbr x, T(), X()` (plain edges, `x` used
/// only by the branch, no saturation): the add, the compare, `T` and `X`.
fn offset_header(f: &Function, h: usize) -> Option<(&Inst, &Inst, usize, usize)> {
    let hb = &f.blocks[h];
    let Term::CondBr(x, t, e) = &hb.term else {
        return None;
    };
    let [ai, ci] = hb.insts.as_slice() else {
        return None;
    };
    let ok = plain_edges(t, e) && add_compare((ai, ci), *x) && uses(f, *x) == 1;
    ok.then_some((ai, ci, t.block.0 as usize, e.block.0 as usize))
}

// TRLC-LINKS: REQ-TC-208
/// `ai` is `t = add i, c` (no saturation) and `ci` is `x = cmp.lt t, n`.
fn add_compare((ai, ci): (&Inst, &Inst), x: Value) -> bool {
    let compare = ci.op == Opcode::Cmp && ci.imm == Imm::Cond(Cond::Lt) && ci.result == Some(x);
    let add = ai.op == Opcode::Add && !ai.flags.sat;
    compare && add && ai.result == ci.args.first().copied()
}

// TRLC-LINKS: REQ-TC-208
/// Recognises [`Offset`] at header `h`: [`offset_header`] with a constant `c`, an `i32` or
/// `u32` counter stepped by one on the back edge, the bound defined outside the loop and
/// the exit on the false edge.
fn offset_shape(f: &Function, h: usize) -> Option<Offset> {
    let (ai, ci, tb, xb) = offset_header(f, h)?;
    let (latch, _, body) = loop_edges(f, h)?;
    let ipos = f.blocks[h].params.iter().position(|p| *p == ai.args[0])?;
    let ty = f.ty(ai.args[0]);
    let steps_by_one =
        step_of(f, &body, (ai.args[0], br_args(f, latch)[ipos])) == Some(Step::By(1));
    let inside = exit_on_true(&body, h, (tb, xb)) == Some(false);
    let counter = matches!(ty, Type::I32 | Type::U32) && steps_by_one;
    let bound_ok = const_of(f, ai.args[1]).is_some() && !defined_in(f, &body, ci.args[1]);
    (counter && inside && bound_ok).then_some(Offset {
        ipos,
        add: ai.result?,
        c: ai.args[1],
        ty,
    })
}

// TRLC-LINKS: REQ-TC-208
/// [`Offset`] becomes a canonical counted loop on a new counter `j = i + c` (computed on the
/// entry edge, stepped by one on the back edge) that replaces the add: `j` equals `i + c`
/// (modulo 2^32) on every trip, so the compare and every use of the add read the same value
/// and the trip count is unchanged for `i32` and `u32` alike. The old counter stays an
/// ordinary induction variable (removed by [`remove_dead_cycles`] when nothing else uses it).
fn offset_counter(f: &mut Function, h: usize) -> bool {
    let Some(o) = offset_shape(f, h) else {
        return false;
    };
    let Some((latch, e, _)) = loop_edges(f, h) else {
        return false;
    };
    let i0 = br_args(f, e)[o.ipos];
    let (j0, j0i) = mk(f, (o.ty, Opcode::Add, Imm::None), vec![i0, o.c]);
    let j = f.add_param(Block(h as u32), o.ty);
    let (one, onei) = mk(f, (o.ty, Opcode::Const, Imm::Int(1)), vec![]);
    let (jn, jni) = mk(f, (o.ty, Opcode::Add, Imm::None), vec![j, one]);
    f.blocks[e].insts.extend([j0i, onei]);
    push_arg(&mut f.blocks[e], j0);
    f.blocks[latch].insts.push(jni);
    push_arg(&mut f.blocks[latch], jn);
    f.blocks[h].insts.remove(0);
    for blk in &mut f.blocks {
        crate::pressure::subst_value(blk, o.add, j);
    }
    true
}

// TRLC-LINKS: REQ-TC-208
/// Appends `v` to the arguments of block `b`'s plain branch.
fn push_arg(b: &mut BlockData, v: Value) {
    if let Term::Br(t) = &mut b.term {
        t.args.push(v);
    }
}

// TRLC-LINKS: REQ-TC-208
/// A new instruction `(ty, op, imm)` on `args` and its result.
fn mk(f: &mut Function, (ty, op, imm): (Type, Opcode, Imm), args: Vec<Value>) -> (Value, Inst) {
    let r = f.new_value(ty);
    (
        r,
        Inst {
            result: Some(r),
            ty: Some(ty),
            op,
            flags: Flags::default(),
            imm,
            args,
        },
    )
}

// TRLC-LINKS: REQ-TC-208
/// Uses of `v` in instruction operands and terminators.
fn uses(f: &Function, v: Value) -> usize {
    f.blocks
        .iter()
        .map(|b| {
            b.insts.iter().filter(|x| x.args.contains(&v)).count()
                + b.term.uses().iter().filter(|u| **u == v).count()
        })
        .sum()
}

// TRLC-LINKS: REQ-TC-208
/// The natural loop of header `h` with the single latch `latch`.
fn loop_body(preds: &[Vec<Block>], h: usize, latch: usize) -> Vec<bool> {
    let mut body = vec![false; preds.len()];
    body[h] = true;
    body[latch] = true;
    let mut work = vec![latch];
    while let Some(x) = work.pop() {
        if x == h {
            continue;
        }
        let new: Vec<usize> = preds[x]
            .iter()
            .map(|p| p.0 as usize)
            .filter(|p| !std::mem::replace(&mut body[*p], true))
            .collect();
        work.extend(new);
    }
    body
}

/// A counted loop found by [`recognise`]: header `h`, entry block `e`, latch `latch`.
struct Counted {
    h: usize,
    e: usize,
    latch: usize,
    /// The counter (a header parameter) and its entry value.
    iv: Value,
    i0: Value,
    /// The loop-invariant bound and the condition `iv cond bound` that keeps looping.
    bound: Value,
    cond: Cond,
    /// The exit is on the true edge (edges to be swapped).
    inverted: bool,
    /// Already in canonical form.
    canonical: bool,
    /// See [`ends_at_test`].
    ends_at_test: bool,
    /// Accesses a volatile object, so that it may run for ever.
    volatile: bool,
    step: Step,
}

/// What a round adds to the counter: a constant, or a power of two the loop does not change.
#[derive(Clone, Copy, PartialEq)]
enum Step {
    By(i64),
    Power(Value),
}

// TRLC-LINKS: REQ-TC-208
/// Two different targets without arguments.
fn plain_edges(t: &Target, x: &Target) -> bool {
    t.args.is_empty() && x.args.is_empty() && t.block != x.block
}

// TRLC-LINKS: REQ-TC-208
/// The header's compare `c = cmp.cond a, b` as its only instruction, feeding only the
/// terminator `cbr c, T(), X()`: (c's condition, a, b, T, X).
fn header_compare(f: &Function, h: usize) -> Option<(Cond, Value, Value, usize, usize)> {
    let hb = &f.blocks[h];
    let Term::CondBr(c, t, x) = &hb.term else {
        return None;
    };
    if !plain_edges(t, x) {
        return None;
    }
    let [ci] = hb.insts.as_slice() else {
        return None;
    };
    if ci.result != Some(*c) || ci.op != Opcode::Cmp {
        return None;
    }
    let Imm::Cond(cond) = ci.imm else {
        return None;
    };
    if !matches!(f.ty(ci.args[0]), Type::I32 | Type::U32) || uses(f, *c) != 1 {
        return None;
    }
    Some((
        cond,
        ci.args[0],
        ci.args[1],
        t.block.0 as usize,
        x.block.0 as usize,
    ))
}

// TRLC-LINKS: REQ-TC-208
/// The single latch and entry block of header `h` (both ending in a plain branch to `h`)
/// and its natural loop.
fn loop_edges(f: &Function, h: usize) -> Option<(usize, usize, Vec<bool>)> {
    let preds = f.preds();
    if preds[h].len() != 2 {
        return None;
    }
    let idom = idoms(f);
    let back: Vec<usize> = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|p| dominates(&idom, Block(h as u32), Block(*p as u32)))
        .collect();
    let [latch] = back[..] else { return None };
    let e = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .find(|p| *p != latch)?;
    let to_h = |b: usize| matches!(&f.blocks[b].term, Term::Br(t) if t.block.0 as usize == h);
    if !to_h(e) || !to_h(latch) {
        return None;
    }
    Some((latch, e, loop_body(&preds, h, latch)))
}

// TRLC-LINKS: REQ-TC-208
/// The branch arguments of block `b` (ending in a plain branch).
fn br_args(f: &Function, b: usize) -> &[Value] {
    match &f.blocks[b].term {
        Term::Br(t) => &t.args,
        _ => &[],
    }
}

// TRLC-LINKS: REQ-TC-208
/// The step of counter `iv` from the back-edge value `next`.
fn step_of(f: &Function, body: &[bool], ends: (Value, Value)) -> Option<Step> {
    let constant = constant_step(f, body, ends).map(Step::By);
    constant.or_else(|| power::step(f, body, ends).map(Step::Power))
}

// TRLC-LINKS: REQ-TC-208
/// The constant step of counter `iv` from the back-edge value `next` (`add`/`sub` with a
/// constant inside the loop).
fn constant_step(f: &Function, body: &[bool], (iv, next): (Value, Value)) -> Option<i64> {
    let (db, dk) = def_of(f, next)?;
    let di = &f.blocks[db].insts[dk];
    if !body[db] || di.flags.sat || di.args.first() != Some(&iv) {
        return None;
    }
    let k = const_of(f, *di.args.get(1)?)? as i32 as i64;
    let step = match di.op {
        Opcode::Add => k,
        Opcode::Sub => -k,
        _ => return None,
    };
    (step != 0 && step.abs() <= i32::MAX as i64).then_some(step)
}

// TRLC-LINKS: REQ-TC-208
fn defined_in(f: &Function, body: &[bool], v: Value) -> bool {
    (0..f.blocks.len()).any(|k| {
        body[k]
            && (f.blocks[k].params.contains(&v)
                || f.blocks[k].insts.iter().any(|i| i.result == Some(v)))
    })
}

// TRLC-LINKS: REQ-TC-208
/// Which edge of header `h` stays in the loop: Some(true) when the exit is on the true edge
/// (`tb`), Some(false) when on the false edge (`xb`), None when not exactly one leaves.
fn exit_on_true(body: &[bool], h: usize, (tb, xb): (usize, usize)) -> Option<bool> {
    let inside = |b: usize| body[b] && b != h;
    match (inside(tb), inside(xb)) {
        (true, false) => Some(false),
        (false, true) => Some(true),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-208
/// The compare `cond a, b` with a header parameter on the left (swapped when `a` is not
/// one): (condition, counter, bound, swapped).
fn counter_left(
    params: &[Value],
    (cond, a, b): (Cond, Value, Value),
) -> (Cond, Value, Value, bool) {
    if params.contains(&a) {
        (cond, a, b, false)
    } else {
        (cond.swap(), b, a, true)
    }
}

// TRLC-LINKS: REQ-TC-208
/// Recognises a counted loop at header `h`.
fn recognise(f: &Function, h: usize) -> Option<Counted> {
    let (cond, a, b, tb, xb) = header_compare(f, h)?;
    let (latch, e, body) = loop_edges(f, h)?;
    let inverted = exit_on_true(&body, h, (tb, xb))?;
    // The counter: a header parameter; the other operand must be defined outside the loop.
    let params = &f.blocks[h].params;
    let (mut cond, a, b, swapped) = counter_left(params, (cond, a, b));
    let ipos = params.iter().position(|p| *p == a)?;
    if defined_in(f, &body, b) {
        return None;
    }
    if inverted {
        cond = cond.invert();
    }
    let i0 = br_args(f, e)[ipos];
    let step = step_of(f, &body, (a, br_args(f, latch)[ipos]))?;
    let plain = !inverted && !swapped;
    Some(Counted {
        h,
        e,
        latch,
        iv: a,
        i0,
        bound: b,
        cond,
        inverted,
        canonical: plain && step == Step::By(1) && cond == Cond::Lt,
        ends_at_test: ends_at_test(f, h, &body),
        volatile: accesses_volatile(f, &body),
        step,
    })
}

// TRLC-LINKS: REQ-TC-208
/// Whether the loop of header `h` ends only when its test says so: no block of `body` leaves it,
/// it makes no call (which need not come back), and no loop inside it can wait for ever (C lets
/// us assume that a loop ends unless it accesses volatile objects, C11 §6.8.5p6).
fn ends_at_test(f: &Function, h: usize, body: &[bool]) -> bool {
    let blocks = || (0..f.blocks.len()).filter(|b| body[*b]);
    let stays = |b: usize| {
        let targets = f.blocks[b].term.targets();
        !targets.is_empty() && targets.iter().all(|t| body[t.block.0 as usize])
    };
    let call = |i: &Inst| matches!(i.op, Opcode::Call | Opcode::CallInd);
    let calls = blocks().any(|b| f.blocks[b].insts.iter().any(call));
    let waits = accesses_volatile(f, body) && has_inner_loop(f, h, body);
    !calls && !waits && blocks().all(|b| b == h || stays(b))
}

// TRLC-LINKS: REQ-TC-208
fn accesses_volatile(f: &Function, body: &[bool]) -> bool {
    let blocks = (0..f.blocks.len()).filter(|b| body[*b]);
    blocks.flat_map(|b| &f.blocks[b].insts).any(|i| i.flags.vol)
}

// TRLC-LINKS: REQ-TC-208
/// Whether an edge inside `body` other than that of the latch to `h` goes back.
fn has_inner_loop(f: &Function, h: usize, body: &[bool]) -> bool {
    let idom = idoms(f);
    let back = |b: usize, t: &Target| {
        t.block.0 as usize != h && dominates(&idom, t.block, Block(b as u32))
    };
    (0..f.blocks.len())
        .filter(|b| body[*b])
        .any(|b| f.blocks[b].term.targets().iter().any(|t| back(b, t)))
}

// TRLC-LINKS: REQ-TC-208
/// Whether the condition of [`bound_adjustment`] holds in the same rounds as that of `l`: by its
/// constants, or because the loop overflows where it does not.
fn keeps_rounds(f: &Function, l: &Counted, step: i64) -> bool {
    let constant = |v| const_of(f, v).map(|c| c as i32);
    let by_constants = match (l.cond, constant(l.i0), constant(l.bound)) {
        (Cond::Lt | Cond::Gt, ..) => true,
        (Cond::Le, _, Some(n)) => n != i32::MAX,
        (Cond::Ge, _, Some(n)) => n != i32::MIN,
        (Cond::Ne, Some(i0), Some(n)) if step > 0 => i0 <= n,
        (Cond::Ne, Some(i0), Some(n)) => i0 >= n,
        _ => false,
    };
    by_constants || l.ends_at_test
}

// TRLC-LINKS: REQ-TC-208
/// `i <= n` -> `i < n + 1`; `i >= a` -> `i > a - 1` (where [`keeps_rounds`] allows it):
/// (bound delta, new condition), or None for an unsupported condition and step.
fn bound_adjustment(cond: Cond, step: i64) -> Option<(i64, Cond)> {
    match (cond, step > 0) {
        (Cond::Le, true) => Some((1, Cond::Lt)),
        (Cond::Ge, false) => Some((-1, Cond::Gt)),
        (Cond::Ne, true) if step == 1 => Some((0, Cond::Lt)),
        (Cond::Ne, false) if step == -1 => Some((0, Cond::Gt)),
        (Cond::Lt, true) | (Cond::Gt, false) => Some((0, cond)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-208
/// The bound moved by `delta` (instructions for the entry block in `pre`): its value and
/// its constant value when known.
fn adjusted_bound(
    f: &mut Function,
    pre: &mut Vec<Inst>,
    (b, delta): (Value, i64),
) -> (Value, Option<i64>) {
    let bound_c = const_of(f, b);
    if delta == 0 {
        return (b, bound_c);
    }
    match bound_c {
        Some(n) => {
            let nc = (n as i32).wrapping_add(delta as i32) as i64;
            let (v, i) = mk(f, (Type::I32, Opcode::Const, Imm::Int(nc)), vec![]);
            pre.push(i);
            (v, Some(nc))
        }
        None => {
            let (d, di) = mk(f, (Type::I32, Opcode::Const, Imm::Int(delta)), vec![]);
            let (v, vi) = mk(f, (Type::I32, Opcode::Add, Imm::None), vec![b, d]);
            pre.extend([di, vi]);
            (v, None)
        }
    }
}

// TRLC-LINKS: REQ-TC-208
/// The header's compare becomes `cmp.lt a, n`, the edges swapped if the exit was on the
/// true edge.
fn set_header(f: &mut Function, l: &Counted, (a, n): (Value, Value)) {
    let hb = &mut f.blocks[l.h];
    hb.insts[0].imm = Imm::Cond(Cond::Lt);
    hb.insts[0].args = vec![a, n];
    if l.inverted {
        if let Term::CondBr(_, t, x) = &mut hb.term {
            std::mem::swap(t, x);
        }
    }
}

/// A loop end: its value and its constant value when known.
type End = (Value, Option<i64>);

// TRLC-LINKS: REQ-TC-208
/// The trip count of [`trip_count`] for constant ends.
fn const_trips(lo: i32, hi: i32, s: u32) -> u32 {
    if lo < hi {
        (hi as u32).wrapping_sub(lo as u32).wrapping_sub(1) / s + 1
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-208
/// What [`divide`] divides by: a constant, or a power of two by its exponent.
#[derive(Clone, Copy)]
enum Divisor {
    By(u32),
    Power(Value),
}

// TRLC-LINKS: REQ-TC-208
/// `n / s` as unsigned words. Canonicalisation runs after div_pow2. Keep the unsigned distance
/// unsigned even when the signed endpoints straddle zero.
fn divide(f: &mut Function, pre: &mut Vec<Inst>, (n, s): (Value, Divisor)) -> Value {
    let s = match s {
        Divisor::By(1) => return n,
        Divisor::By(s) => s,
        Divisor::Power(e) => {
            let (q, qi) = mk(f, (Type::U32, Opcode::Shr, Imm::None), vec![n, e]);
            pre.push(qi);
            return q;
        }
    };
    let (op, ty, rhs) = if s.is_power_of_two() {
        (Opcode::Shr, Type::I32, s.trailing_zeros())
    } else {
        (Opcode::Div, Type::U32, s)
    };
    let (sv, svi) = mk(f, (ty, Opcode::Const, Imm::Int(rhs as i64)), vec![]);
    let (q, qi) = mk(f, (Type::U32, op, Imm::None), vec![n, sv]);
    pre.extend([svi, qi]);
    q
}

// TRLC-LINKS: REQ-TC-208
/// `hi - lo` as a `u32` and its instructions.
fn unsigned_distance(f: &mut Function, (lo, hi): (Value, Value)) -> (Value, Vec<Inst>) {
    let ty = f.ty(lo);
    let (d, di) = mk(f, (ty, Opcode::Sub, Imm::None), vec![hi, lo]);
    if ty == Type::U32 {
        return (d, vec![di]);
    }
    let (du, dui) = mk(f, (Type::U32, Opcode::Bitcast, Imm::None), vec![d]);
    (du, vec![di, dui])
}

// TRLC-LINKS: REQ-TC-208
/// Trip count `lo < hi ? (hi - lo - 1) / s + 1 : 0` as a `u32` value, folded when both
/// ends are constants.
fn trip_count(
    f: &mut Function,
    pre: &mut Vec<Inst>,
    ((lo, lo_c), (hi, hi_c), s): (End, End, Divisor),
) -> Value {
    if let (Some(l), Some(h), Divisor::By(s)) = (lo_c, hi_c, s) {
        let t = const_trips(l as i32, h as i32, s);
        let (v, i) = mk(f, (Type::U32, Opcode::Const, Imm::Int(t as i64)), vec![]);
        pre.push(i);
        return v;
    }
    let (lt_, lti) = mk(
        f,
        (Type::I1, Opcode::Cmp, Imm::Cond(Cond::Lt)),
        vec![lo, hi],
    );
    let (du, distance) = unsigned_distance(f, (lo, hi));
    let (one, onei) = mk(f, (Type::U32, Opcode::Const, Imm::Int(1)), vec![]);
    let (zero, zeroi) = mk(f, (Type::U32, Opcode::Const, Imm::Int(0)), vec![]);
    let (m1, m1i) = mk(f, (Type::U32, Opcode::Sub, Imm::None), vec![du, one]);
    pre.push(lti);
    pre.extend(distance);
    pre.extend([onei, zeroi, m1i]);
    let q = divide(f, pre, (m1, s));
    let (p1, p1i) = mk(f, (Type::U32, Opcode::Add, Imm::None), vec![q, one]);
    let (t, ti) = mk(
        f,
        (Type::U32, Opcode::Select, Imm::None),
        vec![lt_, p1, zero],
    );
    pre.extend([p1i, ti]);
    t
}

// TRLC-LINKS: REQ-TC-208
/// A new `u32` counter `j` from 0, stepped by 1 on the back edge, compared with `trips`.
fn add_counter(f: &mut Function, l: &Counted, (mut pre, trips): (Vec<Inst>, Value)) {
    let (z, zi) = mk(f, (Type::U32, Opcode::Const, Imm::Int(0)), vec![]);
    pre.push(zi);
    let j = f.add_param(Block(l.h as u32), Type::U32);
    let (one, onei) = mk(f, (Type::U32, Opcode::Const, Imm::Int(1)), vec![]);
    pre.push(onei);
    let (jn, jni) = mk(f, (Type::U32, Opcode::Add, Imm::None), vec![j, one]);
    let lb = &mut f.blocks[l.latch];
    lb.insts.push(jni);
    if let Term::Br(t) = &mut lb.term {
        t.args.push(jn);
    }
    let eb = &mut f.blocks[l.e];
    eb.insts.extend(pre);
    if let Term::Br(t) = &mut eb.term {
        t.args.push(z);
    }
    set_header(f, l, (j, trips));
}

// TRLC-LINKS: REQ-TC-208
/// The rounds of a loop with a `u32` counter between constant ends, None if the counter would
/// wrap on the way or the ends are not constants.
fn unsigned_trips(f: &Function, l: &Counted, step: i64) -> Option<u32> {
    let end = |v| Some(const_of(f, v)? as u32 as i64);
    let (i0, s) = (end(l.i0)?, step.abs());
    let n = open_end(l.cond, step, (i0, end(l.bound)?))?;
    let way = if step > 0 { n - i0 } else { i0 - n };
    let trips = (way.max(0) + s - 1) / s;
    let last = i0 + step * trips;
    let wraps = !(0..=u32::MAX as i64).contains(&last);
    (!wraps).then_some(trips as u32)
}

// TRLC-LINKS: REQ-TC-208
/// The first value that ends the loop `i0, i0 + step, ...` with this condition and the bound `n`.
fn open_end(cond: Cond, step: i64, (i0, n): (i64, i64)) -> Option<i64> {
    let up = step > 0;
    match (cond, up) {
        (Cond::Lt, true) | (Cond::Gt, false) => Some(n),
        (Cond::Le, true) => Some(n + 1),
        (Cond::Ge, false) => Some(n - 1),
        // The counter must hit the end: from the near side and in whole steps.
        (Cond::Ne, _) => ((n - i0) % step == 0 && (n - i0) / step >= 0).then_some(n),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-208
/// Gives the loop `l` with a `u32` counter a new one from 0 by 1.
fn canon_unsigned(f: &mut Function, l: &Counted, step: i64) -> bool {
    let Some(trips) = unsigned_trips(f, l, step) else {
        return false;
    };
    let of = (Type::U32, Opcode::Const, Imm::Int(trips as i64));
    let (t, ti) = mk(f, of, vec![]);
    add_counter(f, l, (vec![ti], t));
    true
}

// TRLC-LINKS: REQ-TC-208
fn canon_one(f: &mut Function, h: usize) -> bool {
    let Some(l) = recognise(f, h) else {
        return false;
    };
    if l.canonical {
        return false;
    }
    let step = match l.step {
        Step::By(step) => step,
        Step::Power(m) => return power::canon(f, &l, m),
    };
    if f.ty(l.iv) == Type::U32 {
        return canon_unsigned(f, &l, step);
    }
    canon_signed(f, &l, step)
}

// TRLC-LINKS: REQ-TC-208
/// Brings the loop `l` with an `i32` counter to `i < n`, or gives it a new counter.
fn canon_signed(f: &mut Function, l: &Counted, step: i64) -> bool {
    if !keeps_rounds(f, l, step) {
        return false;
    }
    let Some((delta, ncond)) = bound_adjustment(l.cond, step) else {
        return false;
    };
    let mut pre: Vec<Inst> = Vec::new();
    let (bound, bound_c) = adjusted_bound(f, &mut pre, (l.bound, delta));
    if step == 1 && ncond == Cond::Lt {
        // Same counter, compare rewritten.
        set_header(f, l, (l.iv, bound));
        f.blocks[l.e].insts.extend(pre);
        return true;
    }
    // A new u32 counter j < trips with (lo, hi) = (i0, n) upwards and (n, i0) downwards.
    let i0 = (l.i0, const_of(f, l.i0));
    let n = (bound, bound_c);
    let (lo, hi) = if step > 0 { (i0, n) } else { (n, i0) };
    let trips = trip_count(
        f,
        &mut pre,
        (lo, hi, Divisor::By(step.unsigned_abs() as u32)),
    );
    add_counter(f, l, (pre, trips));
    true
}

/// Removes induction variables that only feed themselves: block parameters and pure
/// instructions that reach no store, call, volatile load, branch condition or return value,
/// even through each other (the old strided counter `o += 2` once a trip counter runs the
/// loop and strength reduction turned its accesses into pointers; a wrapped ring position
/// `p = p + 1 < n ? p + 1 : 0` whose accesses became `circ` values). Dead code elimination
/// cannot see such a cycle. Exact: no removed value is observable.
// TRLC-LINKS: REQ-TC-201
// ENGMODEL-LINKS: IF-TC-SIR-PASS
pub fn remove_dead_cycles(f: &mut Function) -> bool {
    let live = live_values(f);
    let dead = |v: &Value| !live.contains(v);
    let mut any = false;
    for b in 1..f.blocks.len() {
        let gone: Vec<usize> = (0..f.blocks[b].params.len())
            .filter(|k| dead(&f.blocks[b].params[*k]))
            .collect();
        for k in gone.into_iter().rev() {
            drop_param(f, (b, k));
            any = true;
        }
    }
    for blk in &mut f.blocks {
        let before = blk.insts.len();
        blk.insts
            .retain(|i| !(pure(i) && i.result.is_some_and(|r| dead(&r))));
        any |= blk.insts.len() != before;
    }
    any
}

// TRLC-LINKS: REQ-TC-201
/// Whether removing `i` (when its result is unused) changes nothing observable.
pub(crate) fn pure(i: &Inst) -> bool {
    !(i.op.has_side_effects() || i.op == Opcode::Load && i.flags.vol)
}

// TRLC-LINKS: REQ-TC-201
/// Parameter `k` of block `b` and its argument on every edge into `b` removed.
fn drop_param(f: &mut Function, (b, k): (usize, usize)) {
    f.blocks[b].params.remove(k);
    let edges = f.blocks.iter_mut().flat_map(|blk| blk.term.targets_mut());
    for t in edges.filter(|t| t.block.0 as usize == b) {
        t.args.remove(k);
    }
}

/// Per value, the values it is computed from: a pure instruction's operands, a block
/// parameter's incoming arguments.
type Deps = std::collections::BTreeMap<Value, Vec<Value>>;

// TRLC-LINKS: REQ-TC-201
/// The values block `blk` observes (operands of its impure instructions, its branch
/// condition or return value) into `work`, and its dependences into `deps`.
fn block_roots(f: &Function, blk: &BlockData, (deps, work): (&mut Deps, &mut Vec<Value>)) {
    for i in &blk.insts {
        match (pure(i), i.result) {
            (true, Some(r)) => deps.entry(r).or_default().extend(&i.args),
            _ => work.extend(&i.args),
        }
    }
    if let Term::CondBr(c, ..) | Term::Switch(c, ..) | Term::Ret(Some(c)) = &blk.term {
        work.push(*c);
    }
    for t in blk.term.targets() {
        let params = &f.blocks[t.block.0 as usize].params;
        let pairs = params.iter().zip(&t.args);
        pairs.for_each(|(p, a)| deps.entry(*p).or_default().push(*a));
    }
}

// TRLC-LINKS: REQ-TC-201
/// The values an observable effect depends on: the operands of impure instructions, branch
/// conditions and return values, and transitively the operands of their definitions and
/// the arguments every edge passes for a live block parameter. Entry parameters stay.
fn live_values(f: &Function) -> std::collections::BTreeSet<Value> {
    let mut deps = Deps::new();
    let mut work: Vec<Value> = f.blocks[0].params.clone();
    for blk in &f.blocks {
        block_roots(f, blk, (&mut deps, &mut work));
    }
    let mut live = std::collections::BTreeSet::new();
    while let Some(v) = work.pop() {
        if live.insert(v) {
            work.extend(deps.get(&v).into_iter().flatten());
        }
    }
    live
}
