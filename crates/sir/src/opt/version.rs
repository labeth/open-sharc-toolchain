// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Loop versioning on reloaded trip bounds and induction-pointer disjointness
//! (`version_loop_bounds`, `version_loops`, docs/architecture.md).

use super::mem::{address_keys, masked_spans, span_misses, Root};
use super::promote::{objects, span_pressure, Obj};
use super::util::{bare_block, collect_natural_body, int_consts, loop_latches, mk, subst_block};
use crate::ir::*;
use crate::verify::idoms;
use std::collections::{BTreeMap, BTreeSet};

/// Pairs proved disjoint by a versioning test, per loop header of the copy that runs under
/// it: (header block, the protected word, induction pointer of the copy). The proof is about
/// that one word and says nothing of another with the same root.
pub(crate) type Assumed = BTreeSet<(usize, (Root, i64), Value)>;

/// A memory access of a loop body.
#[derive(Clone, Copy)]
struct Access {
    addr: Value,
    store: bool,
    words: i64,
    /// Whether it runs only after the header's test let a round begin. An access of the header
    /// also runs once more, when the loop ends, and no range over the rounds covers it.
    in_round: bool,
}

/// Symbolic target of a versioning guard check block.
#[derive(Clone, Copy)]
enum Next {
    Chk(usize),
    Fast,
    Slow,
}

type CheckBlock = (Vec<Inst>, Value, Next, Next);
type IndRange = (usize, i64, i64, i64);
type IndAccess = (usize, i64, i64);
type ProtectedWord = (Value, bool);

/// Precomputed function-level analysis used across candidate loops in [`version_one`].
struct VerEnv {
    consts: BTreeMap<Value, i64>,
    def: BTreeMap<Value, (Opcode, Vec<Value>, Imm)>,
    keys: BTreeMap<Value, (Root, i64)>,
    obj: Vec<Obj>,
    noalias: crate::noalias::NoAlias,
    idom: Vec<Option<Block>>,
    preds: Vec<Vec<Block>>,
}

impl VerEnv {
    // TRLC-LINKS: REQ-TC-053, REQ-TC-212
    /// Collects constants, defining instructions, address keys, objects, noalias, and CFG info.
    fn new(f: &Function) -> VerEnv {
        let consts = int_consts(f);
        let def = f
            .blocks
            .iter()
            .flat_map(|b| b.insts.iter())
            .filter_map(|i| Some((i.result?, (i.op, i.args.clone(), i.imm.clone()))))
            .collect();
        let keys = address_keys(f, &consts);
        VerEnv {
            consts,
            def,
            keys,
            obj: objects(f),
            noalias: crate::noalias::NoAlias::of(f),
            idom: idoms(f),
            preds: f.preds(),
        }
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-212
    /// Strips one constant `ptradd` offset from `v`.
    fn base_off(&self, v: Value) -> (Value, i64) {
        match self.def.get(&v) {
            Some((Opcode::PtrAdd, args, _)) if self.consts.contains_key(&args[1]) => {
                (args[0], self.consts[&args[1]])
            }
            _ => (v, 0),
        }
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-212
    /// Address `(Root, offset)` key: deep through `ptradd`s under `-fcircbuf`, one step otherwise.
    fn key_of(&self, f: &Function, v: Value) -> (Root, i64) {
        if f.attrs.circbuf {
            return self.keys.get(&v).cloned().unwrap_or((Root::Val(v), 0));
        }
        let (b, o) = self.base_off(v);
        match self.def.get(&b) {
            Some((Opcode::Addr, _, Imm::Sym(sym, so))) => (Root::Sym(sym.clone()), so + o),
            _ => (Root::Val(b), o),
        }
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-212
    /// Returns whether `a` and `b` point into distinct known objects.
    fn distinct(&self, a: Value, b: Value) -> bool {
        let (oa, ob) = (&self.obj[a.0 as usize], &self.obj[b.0 as usize]);
        !matches!(oa, Obj::Unknown) && !matches!(ob, Obj::Unknown) && oa != ob
    }
}

/// Validated loop geometry for [`version_one`].
struct VerLoop {
    h: usize,
    e: usize,
    pre_t: Target,
    latch_t: Target,
    body: BTreeSet<usize>,
    defined: BTreeSet<Value>,
    exit: usize,
    k0: Value,
    x: Value,
    xk: Option<usize>,
    mode_a: bool,
}

/// Loop geometry plus the protected words and induction pointer ranges to guard.
struct VerPlan {
    lp: VerLoop,
    keep: Vec<(Value, bool)>,
    ind: Vec<IndRange>,
}

// TRLC-LINKS: REQ-TC-212
/// Loop versioning on a reloaded trip bound: a loop `for (k = k0; k < *A; k++)` whose
/// only stores that may hit the bound word `*A` go through pointers stepped by a positive
/// constant per iteration (`z += 2` state pointers) is preceded by a run-time test: with
/// `N = *A` at entry and `n = N - k0` iterations, the words those stores reach,
/// `[P0 + min offset, P0 + (n - 1) step + max offset]` per pointer, must not contain `A`
/// (or `n <= 0`; and `n < 2^20`, so the bounds cannot wrap). Then no iteration changes `*A`, so a copy of the loop with the bound `N`
/// (a counted loop the backend turns into a hardware loop) runs instead of the original,
/// which stays as the fallback. The biquad cascade's `for (k = 0; k < s->nsec; k++)` with
/// its state stores through `s->st` is the case this is for.
pub fn version_loop_bounds(f: &mut Function) {
    let mut assume = Assumed::new();
    version_loops(f, &mut BTreeSet::new(), &mut assume);
}

// TRLC-LINKS: REQ-TC-212, REQ-TC-515, REQ-TC-625
/// [`version_loop_bounds`], and the same versioning for words that a loop with an
/// invariant bound would promote ([`promote_loop_memory`]) but for accesses through
/// induction pointers (parameters stepped by a constant, unrelated pointer arguments): the
/// test proves the protected words outside every such access range, and `assume` records
/// that for the copy, so promotion may use it. Also versions single-block loops where a
/// repeated load through a constant-step induction pointer is blocked only by stores
/// through distinct same-step induction pointers (`base_a != base_b`).
pub(super) fn version_loops(f: &mut Function, done: &mut BTreeSet<usize>, assume: &mut Assumed) {
    // `done`: headers already versioned (the original, which stays as the fallback, and the
    // copy).
    for _ in 0..8 {
        if !version_one(f, done, assume) {
            break;
        }
    }
    run_same_step_cse(f, done);
}

// TRLC-LINKS: REQ-TC-625
fn run_same_step_cse(f: &mut Function, done: &mut BTreeSet<usize>) {
    if f.attrs.opt_size {
        return;
    }
    for _ in 0..4 {
        if !version_same_step_cse(f, done) {
            break;
        }
    }
}

// TRLC-LINKS: REQ-TC-515
/// The protected words of a versioned loop that are words of a function parameter's object,
/// for the copy's header ([`BlockData::private`]): every access of the loop was checked
/// against a word stored in the loop, only the stores against a word it only reads.
fn private_words(
    f: &Function,
    keep: &[(Value, bool)],
    key_of: &dyn Fn(Value) -> (Root, i64),
) -> Vec<PrivateWord> {
    keep.iter()
        .filter_map(|(pa, stored)| match key_of(*pa) {
            (Root::Val(r), off) if f.blocks[0].params.contains(&r) => Some(PrivateWord {
                root: r,
                off,
                loads: *stored,
            }),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-144, REQ-TC-515
/// Versions the first eligible loop in `f`, updating `done` and `assume`.
fn version_one(f: &mut Function, done: &mut BTreeSet<usize>, assume: &mut Assumed) -> bool {
    let env = VerEnv::new(f);
    for h in 1..f.blocks.len() {
        if done.contains(&h) {
            continue;
        }
        let Some(plan) = find_ver_plan(f, &env, h) else {
            continue;
        };
        apply_ver_plan(f, (&env, plan), (done, assume));
        return true;
    }
    false
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Checks single-entry / single-latch CFG shape for header `h` and returns `(e, pre_t, latch_t, body)`.
fn find_ver_cfg(
    f: &Function,
    env: &VerEnv,
    h: usize,
) -> Option<(usize, Target, Target, BTreeSet<usize>)> {
    let latches = loop_latches(&env.idom, &env.preds, h);
    let entries: Vec<usize> = env.preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|p| !latches.contains(p))
        .collect();
    if latches.len() != 1 || entries.len() != 1 {
        return None;
    }
    let (e, l) = (entries[0], latches[0]);
    let Term::Br(pre_t) = f.blocks[e].term.clone() else {
        return None;
    };
    if pre_t.block.0 as usize != h {
        return None;
    }
    let Term::Br(latch_t) = f.blocks[l].term.clone() else {
        return None;
    };
    Some((e, pre_t, latch_t, collect_natural_body(&env.preds, h, &[l])))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Returns whether `body` has only the single exit `exit` leaving solely from `h`.
fn single_header_exit(
    f: &Function,
    env: &VerEnv,
    (h, exit, body): (usize, usize, &BTreeSet<usize>),
) -> bool {
    let all_internal = body.iter().all(|&b| {
        f.blocks[b].term.targets().iter().all(|t| {
            let tb = t.block.0 as usize;
            body.contains(&tb) || (b == h && tb == exit)
        })
    });
    all_internal && env.preds[exit].iter().all(|p| p.0 as usize == h)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Parses header exit compare, counter step-by-1, and Mode A vs Mode B bound classification.
fn find_ver_loop(f: &Function, env: &VerEnv, h: usize) -> Option<VerLoop> {
    let (e, pre_t, latch_t, body) = find_ver_cfg(f, env, h)?;
    let defined: BTreeSet<Value> = body
        .iter()
        .flat_map(|&b| {
            let blk = &f.blocks[b];
            blk.params
                .iter()
                .copied()
                .chain(blk.insts.iter().filter_map(|i| i.result))
        })
        .collect();
    let (exit, k, x, kpos) = match_ver_header(f, env, (h, &body))?;
    let (xk, mode_a) = classify_ver_bound(&f.blocks[h], &defined, x)?;
    let k0 = pre_t.args[kpos];
    if !ver_step_one(env, k, latch_t.args[kpos]) || !single_header_exit(f, env, (h, exit, &body)) {
        return None;
    }
    Some(VerLoop {
        h,
        e,
        pre_t,
        latch_t,
        body,
        defined,
        exit,
        k0,
        x,
        xk,
        mode_a,
    })
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Matches header `cbr (cmp.lt k, x), tin, exit` with `k` an `i32` header param and `x: i32`.
fn match_ver_header(
    f: &Function,
    env: &VerEnv,
    (h, body): (usize, &BTreeSet<usize>),
) -> Option<(usize, Value, Value, usize)> {
    let hb = &f.blocks[h];
    let Term::CondBr(c, t1, t2) = &hb.term else {
        return None;
    };
    if !t1.args.is_empty() || !t2.args.is_empty() {
        return None;
    }
    let (tin, exit) = (t1.block.0 as usize, t2.block.0 as usize);
    if !body.contains(&tin) || body.contains(&exit) {
        return None;
    }
    let (Opcode::Cmp, cargs, Imm::Cond(Cond::Lt)) = env.def.get(c)? else {
        return None;
    };
    let (k, x) = (cargs[0], cargs[1]);
    let kpos = hb.params.iter().position(|&p| p == k)?;
    (f.ty(k) == Type::I32 && f.ty(x) == Type::I32).then_some((exit, k, x, kpos))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Classifies bound `x`: Mode A (non-volatile load of invariant addr in header) or Mode B (invariant).
fn classify_ver_bound(
    hb: &BlockData,
    defined: &BTreeSet<Value>,
    x: Value,
) -> Option<(Option<usize>, bool)> {
    let xk = hb.insts.iter().position(|i| i.result == Some(x));
    match xk {
        Some(j) => {
            let xi = &hb.insts[j];
            let ok = xi.op == Opcode::Load && !xi.flags.vol && !defined.contains(&xi.args[0]);
            ok.then_some((Some(j), true))
        }
        None if !defined.contains(&x) => Some((None, false)),
        None => None,
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Returns whether latch argument `la` is `k + 1`.
fn ver_step_one(env: &VerEnv, k: Value, la: Value) -> bool {
    matches!(
        env.def.get(&la),
        Some((Opcode::Add, v, _)) if v[0] == k && env.consts.get(&v[1]) == Some(&1)
    )
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Collects all non-volatile memory accesses in the body of the loop with header `h`; `None` on
/// effects.
fn collect_ver_accesses(f: &Function, (h, body): (usize, &BTreeSet<usize>)) -> Option<Vec<Access>> {
    let mut acc = Vec::new();
    let insts = |&b: &usize| f.blocks[b].insts.iter().map(move |i| (b != h, i));
    for (in_round, i) in body.iter().flat_map(insts) {
        let access = |store, t: Type| Access {
            addr: i.args[0],
            store,
            words: t.words() as i64,
            in_round,
        };
        match i.op {
            Opcode::Load | Opcode::Store if i.flags.vol => return None,
            Opcode::Load => acc.push(access(false, i.ty.unwrap())),
            Opcode::Store => acc.push(access(true, f.ty(i.args[1]))),
            Opcode::Call if i.flags.nomem => {}
            o if o.has_side_effects() => return None,
            _ => {}
        }
    }
    Some(acc)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Resolves `v` as an induction pointer `(param_index, step > 0, const_offset)` in `lp`.
fn induction_ptr(
    f: &Function,
    env: &VerEnv,
    (lp, v): (&VerLoop, Value),
) -> Option<(usize, i64, i64)> {
    let (b, o) = env.base_off(v);
    let ip = f.blocks[lp.h].params.iter().position(|&q| q == b)?;
    let s = match env.def.get(&lp.latch_t.args[ip]) {
        Some((Opcode::PtrAdd, w, _)) if w[0] == b => env.consts.get(&w[1]).copied(),
        _ => None,
    }?;
    // Bound step and constant offset so `(n - 1) * step + (hi_o - lo_o) + span_g` never wraps u32.
    ((1..=256).contains(&s) && o.abs() <= (1 << 20)).then_some((ip, s, o))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Collects the candidate protected words `(addr, stored)` for Mode A or Mode B.
fn collect_protected_words(
    f: &Function,
    env: &VerEnv,
    (lp, acc): (&VerLoop, &[Access]),
) -> Vec<(Value, bool)> {
    if lp.mode_a {
        return vec![(f.blocks[lp.h].insts[lp.xk.unwrap()].args[0], false)];
    }
    let mut ws: Vec<(Value, bool)> = Vec::new();
    for x in acc {
        if lp.defined.contains(&x.addr) || x.words != 1 {
            continue;
        }
        let key = env.key_of(f, x.addr);
        match ws.iter_mut().find(|w| env.key_of(f, w.0) == key) {
            Some(w) => w.1 |= x.store,
            None => ws.push((x.addr, x.store)),
        }
    }
    ws
}

/// Shared read-only context for evaluating protected words against loop accesses.
struct GuardCheckCtx<'a> {
    f: &'a Function,
    env: &'a VerEnv,
    lp: &'a VerLoop,
    acc: &'a [Access],
    spans: &'a BTreeMap<Value, (Root, i64, i64)>,
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Returns whether `kb` (width `w`) shares the root of `kp` (width 1) at a non-overlapping offset
/// or is the exact same single-word key.
fn same_root_clear(kp: &(Root, i64), kb: &(Root, i64), w: i64) -> bool {
    if kb.0 != kp.0 {
        return false;
    }
    if *kb == *kp && w == 1 {
        return true;
    }
    kb.1 + w <= kp.1 || kp.1 < kb.1
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-144, REQ-TC-212
/// Returns whether access `(b, w)` provably misses protected word `(pa, kp)` without a guard.
fn access_statically_disjoint(
    cx: &GuardCheckCtx,
    (pa, kp): (Value, &(Root, i64)),
    (b, w): (Value, i64),
) -> bool {
    let kb = cx.env.key_of(cx.f, b);
    if same_root_clear(kp, &kb, w) {
        return true;
    }
    if span_misses(cx.spans, (kp, 1), (b, w)) == Some(true) {
        return true;
    }
    cx.env.distinct(pa, b) || cx.env.noalias.apart((kp, 1), (&kb, w))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Evaluates one protected word `(pa, pst)` against `cx.acc`, returning needed induction checks.
fn check_protected_word(
    cx: &GuardCheckCtx,
    (pa, pst): ProtectedWord,
) -> Option<(Vec<IndAccess>, bool)> {
    let kp = cx.env.key_of(cx.f, pa);
    let mut mine = Vec::new();
    let mut needs = false;
    for x in cx.acc {
        if !(x.store || pst) || access_statically_disjoint(cx, (pa, &kp), (x.addr, x.words)) {
            continue;
        }
        let covered = x.words == 1 && x.in_round;
        let (ip, s, o) = induction_ptr(cx.f, cx.env, (cx.lp, x.addr)).filter(|_| covered)?;
        mine.push((ip, s, o));
        needs = true;
    }
    Some((mine, needs))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Merges induction pointer offset `(ip, s, o)` into `ind`.
fn merge_ind_range(ind: &mut Vec<IndRange>, (ip, s, o): (usize, i64, i64)) {
    match ind.iter_mut().find(|x| x.0 == ip) {
        Some(x) => {
            x.2 = x.2.min(o);
            x.3 = x.3.max(o);
        }
        None => ind.push((ip, s, o, o)),
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-144, REQ-TC-212
/// Builds a complete [`VerPlan`] for header `h`, if versioning is sound and worthwhile.
fn find_ver_plan(f: &Function, env: &VerEnv, h: usize) -> Option<VerPlan> {
    let lp = find_ver_loop(f, env, h)?;
    let acc = collect_ver_accesses(f, (h, &lp.body))?;
    let key_fn = |v: Value| env.key_of(f, v);
    let mut spans = masked_spans(f, &env.consts, &key_fn);
    let protect = collect_protected_words(f, env, (&lp, &acc));
    if !spans.is_empty() && over_budget(f, &lp, protect.len()) {
        spans.clear();
    }
    let cx = GuardCheckCtx {
        f,
        env,
        lp: &lp,
        acc: &acc,
        spans: &spans,
    };
    let (keep, ind) = resolve_guarded_words(&cx, &protect)?;
    // A stereo pair cannot amortize copying a bank of read-only coefficients
    // to spills. SHARC has only 16 data registers, before the body needs any.
    let bank = keep.iter().filter(|(_, stored)| !stored).count() > 16;
    if bank && known_trips(env, &lp).is_some_and(|n| (1..=2).contains(&n)) {
        return None;
    }
    // A variable-length tail needs both a trip guard and an overlap test.
    // Hoisting one read saves at most 15 loads on a 16-word tail, often
    // already paired with arithmetic. Keep the original loop instead.
    if matches!(keep.as_slice(), [(_, false)]) && short_tail(f, env, &lp) {
        return None;
    }
    Some(VerPlan { lp, keep, ind })
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-144
/// The loop has no registers left for the addresses and values of `words` promoted words.
fn over_budget(f: &Function, lp: &VerLoop, words: usize) -> bool {
    !f.attrs.circbuf && crate::pressure::peak(f, &lp.body) + words > span_pressure()
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// The iterations of `lp` when both ends are constants (negative when it does not run).
fn known_trips(env: &VerEnv, lp: &VerLoop) -> Option<i64> {
    let end = env.consts.get(&lp.x)?;
    let start = env.consts.get(&lp.k0)?;
    Some(i64::from(*end as i32) - i64::from(*start as i32))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// `lp` runs from a variable start to a constant end at most 16 above its lowest value.
fn short_tail(f: &Function, env: &VerEnv, lp: &VerLoop) -> bool {
    let Some(&end) = env.consts.get(&lp.x) else {
        return false;
    };
    let variable = !env.consts.contains_key(&lp.k0);
    variable
        && crate::span::Ranges::new(f)
            .range(lp.k0)
            .is_some_and(|(start, _)| (1..=16).contains(&(end.saturating_sub(start))))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Filters `protect` to words whose conflicting accesses are all guarded induction pointers.
fn resolve_guarded_words(
    cx: &GuardCheckCtx,
    protect: &[ProtectedWord],
) -> Option<(Vec<ProtectedWord>, Vec<IndRange>)> {
    let mut ind: Vec<IndRange> = Vec::new();
    let mut keep: Vec<(Value, bool)> = Vec::new();
    for &(pa, pst) in protect {
        let Some((mine, needs)) = check_protected_word(cx, (pa, pst)) else {
            if cx.lp.mode_a {
                return None;
            }
            continue;
        };
        if !cx.lp.mode_a && !needs {
            continue;
        }
        keep.push((pa, pst));
        for m in mine {
            merge_ind_range(&mut ind, m);
        }
    }
    (!ind.is_empty() && !keep.is_empty()).then_some((keep, ind))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Collects header values of `h` that are used by any block outside `body`.
fn header_used_outside(f: &Function, body: &BTreeSet<usize>, h: usize) -> Vec<Value> {
    let hvals: Vec<Value> = f.blocks[h]
        .params
        .iter()
        .copied()
        .chain(f.blocks[h].insts.iter().filter_map(|i| i.result))
        .collect();
    let mut used_out = Vec::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        if !body.contains(&bi) {
            collect_block_header_uses(b, &hvals, &mut used_out);
        }
    }
    used_out
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Appends values from `hvals` referenced in block `b` into `used_out` (preserving first-seen order).
fn collect_block_header_uses(b: &BlockData, hvals: &[Value], used_out: &mut Vec<Value>) {
    let inst_uses = b.insts.iter().flat_map(|i| i.args.iter().copied());
    let tgt_uses = b
        .term
        .targets()
        .into_iter()
        .flat_map(|t| t.args.iter().copied());
    for u in inst_uses.chain(b.term.uses()).chain(tgt_uses) {
        if hvals.contains(&u) && !used_out.contains(&u) {
            used_out.push(u);
        }
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Allocates fresh SSA values for every parameter and instruction result in `order`.
fn alloc_copy_vmap(f: &mut Function, order: &[usize]) -> BTreeMap<Value, Value> {
    let mut vmap = BTreeMap::new();
    for &b in order {
        let params = f.blocks[b].params.clone();
        let results: Vec<Value> = f.blocks[b].insts.iter().filter_map(|i| i.result).collect();
        for v in params.into_iter().chain(results) {
            let t = f.ty(v);
            vmap.insert(v, f.new_value(t));
        }
    }
    vmap
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Emits the preheader trip-count prelude `(pre, nn, nu, none)`:
/// `none` is exact `k0 >= nn` (no signed subtraction overflow), and when `!none`,
/// `nu = (u32)(nn - k0)` is the exact unsigned trip count in `1..=2^32 - 1`.
fn emit_preheader_init(f: &mut Function, plan: &VerPlan) -> (Vec<Inst>, Value, Value, Value) {
    let mut pre = Vec::new();
    let nn = if plan.lp.mode_a {
        let (nn, i1) = mk(
            f,
            (Type::I32, Opcode::Load, Imm::None),
            vec![plan.keep[0].0],
        );
        pre.push(i1);
        nn
    } else {
        plan.lp.x
    };
    let (none, i2) = mk(
        f,
        (Type::I1, Opcode::Cmp, Imm::Cond(Cond::Ge)),
        vec![plan.lp.k0, nn],
    );
    let (n, i3) = mk(f, (Type::I32, Opcode::Sub, Imm::None), vec![nn, plan.lp.k0]);
    let (nu, i4) = mk(f, (Type::U32, Opcode::Conv, Imm::None), vec![n]);
    pre.extend([i2, i3, i4]);
    (pre, nn, nu, none)
}

type RootSpan = (Root, (i64, Value), (i64, Value));

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Groups protected words by root into `[lowest, highest]` spans (kept within `2^20` words so
/// `span_g + span_s` never wraps `u32`).
fn group_root_spans(f: &Function, env: &VerEnv, keep: &[(Value, bool)]) -> Vec<RootSpan> {
    let mut spans: Vec<RootSpan> = Vec::new();
    for &(pa, _) in keep {
        let (r, o) = env.key_of(f, pa);
        update_root_span(&mut spans, r, (o, pa));
    }
    spans
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Updates an existing root span with `(o, pa)` when within `2^20` words, or appends a new span.
fn update_root_span(spans: &mut Vec<RootSpan>, r: Root, (o, pa): (i64, Value)) {
    let near = |x: &RootSpan| {
        x.0 == r && (o - x.1 .0).abs() <= (1 << 20) && (o - x.2 .0).abs() <= (1 << 20)
    };
    let Some(x) = spans.iter_mut().find(|x| near(x)) else {
        spans.push((r, (o, pa), (o, pa)));
        return;
    };
    if o < x.1 .0 {
        x.1 = (o, pa);
    }
    if o > x.2 .0 {
        x.2 = (o, pa);
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Adds signed/unsigned `off` to `u32` value `x`, returning `x` unchanged when `off == 0`.
fn u32_offset(f: &mut Function, (x, off): (Value, i64), insts: &mut Vec<Inst>) -> Value {
    if off == 0 {
        return x;
    }
    let (c, ic) = mk(
        f,
        (Type::U32, Opcode::Const, Imm::Int((off as u32) as i64)),
        vec![],
    );
    let (s, is) = mk(f, (Type::U32, Opcode::Add, Imm::None), vec![x, c]);
    insts.extend([ic, is]);
    s
}

/// The guard tests of a versioned loop as they are built; `last`: its iterations minus one.
struct CheckChain<'a> {
    f: &'a mut Function,
    last: Value,
    checks: Vec<CheckBlock>,
}

impl CheckChain<'_> {
    // TRLC-LINKS: REQ-TC-053, REQ-TC-212
    /// Emits a single wraparound-safe modular-`u32` check block proving `[a_lo, a_hi]` (`a_hi = a_lo + span_g`)
    /// and `[p0 + lo_o, p0 + last * step + hi_o]` are disjoint modulo `2^32`:
    /// `(u32)(a_hi - (p0 + lo_o)) >u last * step + (hi_o - lo_o) + span_g`.
    /// `high_word`: `a_hi` as a word once a check of the same span has made it.
    fn pair(
        &mut self,
        (a_hi, span_g): (Value, i64),
        (p0, (step, lo_o, hi_o)): (Value, (i64, i64, i64)),
        high_word: &mut Option<Value>,
    ) {
        let f = &mut *self.f;
        let mut insts = Vec::new();
        let (p0_u, ip0) = mk(f, (Type::U32, Opcode::Bitcast, Imm::None), vec![p0]);
        insts.push(ip0);
        let ahi_u = *high_word.get_or_insert_with(|| {
            let (v, inst) = mk(f, (Type::U32, Opcode::Bitcast, Imm::None), vec![a_hi]);
            insts.push(inst);
            v
        });
        let first = u32_offset(f, (p0_u, lo_o), &mut insts);
        let (diff, idiff) = mk(f, (Type::U32, Opcode::Sub, Imm::None), vec![ahi_u, first]);
        insts.push(idiff);
        let step_span = if step == 1 {
            self.last
        } else {
            let (cst, ic) = mk(f, (Type::U32, Opcode::Const, Imm::Int(step)), vec![]);
            let (sp, im) = mk(f, (Type::U32, Opcode::Mul, Imm::None), vec![self.last, cst]);
            insts.extend([ic, im]);
            sp
        };
        let lim = u32_offset(f, (step_span, (hi_o - lo_o) + span_g), &mut insts);
        let (apart, icmp) = mk(
            f,
            (Type::I1, Opcode::Cmp, Imm::Cond(Cond::Gt)),
            vec![diff, lim],
        );
        insts.push(icmp);
        let next = Next::Chk(self.checks.len() + 1);
        self.checks.push((insts, apart, next, Next::Slow));
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// A nonescaping local array cannot overlap a protected word whose address
/// isn't derived from it. Keep the induction in the promotion witness even
/// when this static proof replaces its runtime check.
fn checked_ranges(f: &Function, env: &VerEnv, plan: &VerPlan) -> Vec<IndRange> {
    plan.ind
        .iter()
        .copied()
        .filter(|&(ip, ..)| {
            let p = plan.lp.pre_t.args[ip];
            let Obj::Slot(slot) = env.obj[p.0 as usize] else {
                return true;
            };
            crate::noalias::derived(f, slot)
                .is_none_or(|may| plan.keep.iter().any(|(a, _)| may[a.0 as usize]))
        })
        .collect()
}

/// The trip count of a versioned loop: the instructions before the tests, the loop's end, the
/// test for no iteration at all, the iterations minus one and the first tests of the chain.
struct TripGuard {
    pre: Vec<Inst>,
    end: Value,
    none: Option<Value>,
    last: Value,
    checks: Vec<CheckBlock>,
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// The [`TripGuard`]: an unsigned trip-count test `< 2^20` unless the count is statically
/// known.
fn trip_guard(f: &mut Function, env: &VerEnv, plan: &VerPlan) -> TripGuard {
    let trips = known_trips(env, &plan.lp).filter(|n| (1..1 << 20).contains(n));
    if let Some(n) = trips {
        let (last, c) = mk(f, (Type::U32, Opcode::Const, Imm::Int(n - 1)), vec![]);
        return TripGuard {
            pre: vec![c],
            end: plan.lp.x,
            none: None,
            last,
            checks: Vec::new(),
        };
    }
    let (pre, end, nu, none) = emit_preheader_init(f, plan);
    let (lim, j1) = mk(f, (Type::U32, Opcode::Const, Imm::Int(1 << 20)), vec![]);
    let (small, j2) = mk(
        f,
        (Type::I1, Opcode::Cmp, Imm::Cond(Cond::Lt)),
        vec![nu, lim],
    );
    let (one, j3) = mk(f, (Type::U32, Opcode::Const, Imm::Int(1)), vec![]);
    let (last, j4) = mk(f, (Type::U32, Opcode::Sub, Imm::None), vec![nu, one]);
    TripGuard {
        pre,
        end,
        none: Some(none),
        last,
        checks: vec![(vec![j1, j2, j3, j4], small, Next::Chk(1), Next::Slow)],
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Builds the guard check chain: the trip-count test, if one is needed, then one modular
/// compare per remaining range pair.
fn build_check_chain(
    f: &mut Function,
    env: &VerEnv,
    plan: &VerPlan,
) -> (Vec<Inst>, Value, Option<Value>, Vec<CheckBlock>) {
    let guard = trip_guard(f, env, plan);
    let ranges = checked_ranges(f, env, plan);
    let ind = if ranges.is_empty() {
        &plan.ind
    } else {
        &ranges
    };
    let spans = group_root_spans(f, env, &plan.keep);
    let mut chain = CheckChain {
        f,
        last: guard.last,
        checks: guard.checks,
    };
    for (_, lo, hi) in spans {
        // The first check dominates all later checks of the same span.
        // Keep its high address in a data register across the chain.
        let mut high_word = None;
        for &(ip, step, lo_o, hi_o) in ind {
            let p0 = plan.lp.pre_t.args[ip];
            chain.pair(
                (hi.1, hi.0 - lo.0),
                (p0, (step, lo_o, hi_o)),
                &mut high_word,
            );
        }
    }
    let mut checks = chain.checks;
    if let Some((_, _, ok, _)) = checks.last_mut() {
        *ok = Next::Fast;
    }
    (guard.pre, guard.end, guard.none, checks)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Clones loop blocks in `order`, remapping values through `vmap` and internal targets through `bmap`.
fn clone_loop_blocks(
    f: &Function,
    plan: &VerPlan,
    (order, bmap, vmap): (&[usize], &BTreeMap<usize, usize>, &BTreeMap<Value, Value>),
) -> Vec<BlockData> {
    order
        .iter()
        .map(|&b| clone_one_loop_block(&f.blocks[b], b == plan.lp.h, (plan, bmap, vmap)))
        .collect()
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Renames block parameter and instruction result definitions in `blk` via `vmap`.
fn remap_block_defs(blk: &mut BlockData, vmap: &BTreeMap<Value, Value>) {
    for p in &mut blk.params {
        *p = vmap[p];
    }
    for i in &mut blk.insts {
        i.result = i.result.map(|r| vmap[&r]);
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Clones and remaps a single loop body block for the versioned copy.
fn clone_one_loop_block(
    orig: &BlockData,
    is_header: bool,
    (plan, bmap, vmap): (&VerPlan, &BTreeMap<usize, usize>, &BTreeMap<Value, Value>),
) -> BlockData {
    let mut blk = orig.clone();
    if is_header && plan.lp.mode_a {
        blk.insts.remove(plan.lp.xk.unwrap());
    }
    remap_block_defs(&mut blk, vmap);
    subst_block(&mut blk, vmap);
    for t in blk.term.targets_mut() {
        if let Some(&nb) = bmap.get(&(t.block.0 as usize)) {
            t.block = Block(nb as u32);
        }
    }
    blk
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Retargets any branch to `exit` in `blk` to jump to `to` instead.
fn retarget_exit(blk: &mut BlockData, exit: usize, to: usize) {
    for t in blk.term.targets_mut() {
        if t.block.0 as usize == exit {
            t.block = Block(to as u32);
        }
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212, REQ-TC-515
/// Records versioning assumptions and private words for Mode B, or maps bound `x -> nn` for Mode A.
fn record_assumptions(
    f: &Function,
    (env, plan): (&VerEnv, &VerPlan),
    (h_copy, nn, vmap, assume): (usize, Value, &mut BTreeMap<Value, Value>, &mut Assumed),
) -> Vec<PrivateWord> {
    if plan.lp.mode_a {
        vmap.insert(plan.lp.x, nn);
        return Vec::new();
    }
    for &(pa, _) in &plan.keep {
        let word = env.key_of(f, pa);
        for &(ip, ..) in &plan.ind {
            let pc = vmap[&f.blocks[plan.lp.h].params[ip]];
            assume.insert((h_copy, word.clone(), pc));
        }
    }
    let key_fn = |v: Value| env.key_of(f, v);
    private_words(f, &plan.keep, &key_fn)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-212
/// Adds exit parameters for header values used outside the loop and pushes `copies` plus exit stubs.
fn wire_exit_stubs(
    f: &mut Function,
    (plan, used_out): (&VerPlan, &[Value]),
    (h_copy, vmap, mut copies, private): (
        usize,
        &BTreeMap<Value, Value>,
        Vec<BlockData>,
        Vec<PrivateWord>,
    ),
) {
    let base = f.blocks.len();
    let omap: BTreeMap<Value, Value> = used_out
        .iter()
        .map(|&v| (v, f.new_value(f.ty(v))))
        .collect();
    for (bi, b) in f.blocks.iter_mut().enumerate() {
        if !plan.lp.body.contains(&bi) {
            subst_block(b, &omap);
        }
    }
    for v in used_out {
        f.blocks[plan.lp.exit].params.push(omap[v]);
    }
    let stub_o = base + copies.len();
    let stub_c = stub_o + 1;
    retarget_exit(&mut f.blocks[plan.lp.h], plan.lp.exit, stub_o);
    let hc = h_copy - base;
    retarget_exit(&mut copies[hc], plan.lp.exit, stub_c);
    copies[hc].private.extend(private);
    f.blocks.extend(copies);
    let copy_out: Vec<Value> = used_out.iter().map(|v| vmap[v]).collect();
    for vals in [used_out.to_vec(), copy_out] {
        f.blocks.push(bare_block(Term::Br(Target {
            block: Block(plan.lp.exit as u32),
            args: vals,
        })));
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-160, REQ-TC-212
/// Appends the preheader guard, check chain blocks, fast/slow landing blocks, and WCET guard mark.
fn emit_guard_blocks(
    f: &mut Function,
    plan: &VerPlan,
    (pre, none, chks, h_copy): (Vec<Inst>, Option<Value>, Vec<CheckBlock>, usize),
) {
    let c0 = f.blocks.len();
    let fast = c0 + chks.len();
    let slow = fast + 1;
    let blk = |nx: Next| -> Block {
        Block(match nx {
            Next::Chk(k) => (c0 + k) as u32,
            Next::Fast => fast as u32,
            Next::Slow => slow as u32,
        })
    };
    let tgt = |b: Block| Target {
        block: b,
        args: vec![],
    };
    f.blocks[plan.lp.e].insts.extend(pre);
    let first = tgt(blk(Next::Chk(0)));
    f.blocks[plan.lp.e].term = match none {
        Some(c) => Term::CondBr(c, tgt(blk(Next::Fast)), first),
        None => Term::Br(first),
    };
    f.blocks[plan.lp.e].prob = None;
    for (insts, c, t, x) in chks {
        let mut bd = bare_block(Term::CondBr(c, tgt(blk(t)), tgt(blk(x))));
        bd.insts = insts;
        f.blocks.push(bd);
    }
    let args = plan.lp.pre_t.args.clone();
    for to in [h_copy, plan.lp.h] {
        f.blocks.push(bare_block(Term::Br(Target {
            block: Block(to as u32),
            args: args.clone(),
        })));
    }
    let tests: Vec<usize> = (c0..fast).collect();
    crate::guard::mark(f, (&tests, slow), crate::guard::GuardKind::Disjoint);
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-144, REQ-TC-515
/// Executes a validated [`VerPlan`], cloning the loop and wiring its entry guards and exit stubs.
fn apply_ver_plan(
    f: &mut Function,
    (env, plan): (&VerEnv, VerPlan),
    (done, assume): (&mut BTreeSet<usize>, &mut Assumed),
) {
    let used_out = header_used_outside(f, &plan.lp.body, plan.lp.h);
    let order: Vec<usize> = plan.lp.body.iter().copied().collect();
    let base = f.blocks.len();
    let bmap: BTreeMap<usize, usize> = order
        .iter()
        .enumerate()
        .map(|(n, &b)| (b, base + n))
        .collect();
    let mut vmap = alloc_copy_vmap(f, &order);
    let (pre, nn, none, chks) = build_check_chain(f, env, &plan);
    let h_copy = bmap[&plan.lp.h];
    let private = record_assumptions(f, (env, &plan), (h_copy, nn, &mut vmap, assume));
    let copies = clone_loop_blocks(f, &plan, (&order, &bmap, &vmap));
    wire_exit_stubs(f, (&plan, &used_out), (h_copy, &vmap, copies, private));
    done.insert(plan.lp.h);
    done.insert(h_copy);
    emit_guard_blocks(f, &plan, (pre, none, chks, h_copy));
}

/// Candidate loop for same-step induction load CSE guarded by `p_entry != q_entry`.
struct StepCsePlan {
    h: usize,
    b_body: usize,
    e: usize,
    exit: usize,
    pre_t: Target,
    body: BTreeSet<usize>,
    /// Pairs `(p_entry, q_entry)` whose inequality proves the intervening stores miss.
    ne_pairs: Vec<(Value, Value)>,
    /// Redundant loads to replace: `(load_inst_idx, old_result, replacement_value)`.
    repls: Vec<(usize, Value, Value)>,
}

// TRLC-LINKS: REQ-TC-625
/// Versions the first eligible single-block loop where a repeated 1-word load through a
/// constant-step induction pointer is blocked only by 1-word stores through same-step
/// induction pointers (`p_entry != q_entry` guarantees `p_j != q_j` for every iteration `j`).
fn version_same_step_cse(f: &mut Function, done: &mut BTreeSet<usize>) -> bool {
    let env = VerEnv::new(f);
    for h in 1..f.blocks.len() {
        if done.contains(&h) {
            continue;
        }
        let Some(plan) = find_step_cse_plan(f, &env, h) else {
            continue;
        };
        apply_step_cse_plan(f, plan, done);
        return true;
    }
    false
}

// TRLC-LINKS: REQ-TC-625
/// Collects constant-step induction pointer parameters of header `h`: `param -> (entry_arg, step)`.
fn ptr_iv_steps(
    f: &Function,
    env: &VerEnv,
    (h, pre_t, latch_t): (usize, &Target, &Target),
) -> BTreeMap<Value, (Value, i64)> {
    f.blocks[h]
        .params
        .iter()
        .enumerate()
        .filter_map(|(idx, &p)| {
            let step = ptr_iv_step(f, env, (p, latch_t.args[idx]))?;
            Some((p, (pre_t.args[idx], step)))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-625
fn ptr_iv_step(f: &Function, env: &VerEnv, (p, latch_arg): (Value, Value)) -> Option<i64> {
    if !matches!(f.ty(p), Type::Ptr(_)) {
        return None;
    }
    let (Opcode::PtrAdd, args, _) = env.def.get(&latch_arg)? else {
        return None;
    };
    let &step = env.consts.get(&args[1])?;
    (args[0] == p && step != 0).then_some(step)
}

// TRLC-LINKS: REQ-TC-625
/// Checks single-block loop `h` for redundant 1-word loads through same-step pointer IVs.
fn find_step_cse_plan(f: &Function, env: &VerEnv, h: usize) -> Option<StepCsePlan> {
    let (e, pre_t, latch_t, body) = find_ver_cfg(f, env, h)?;
    let (b_body, exit) = single_body_and_exit(f, env, (h, &body))?;
    let ivs = ptr_iv_steps(f, env, (h, &pre_t, &latch_t));
    if ivs.len() < 2 {
        return None;
    }
    let (ne_pairs, repls) = find_step_cse_loads(f, b_body, &ivs)?;
    Some(StepCsePlan {
        h,
        b_body,
        e,
        exit,
        pre_t,
        body,
        ne_pairs,
        repls,
    })
}

// TRLC-LINKS: REQ-TC-625
/// Returns `(b_body, exit)` when `h` is a small single-block loop with one argument-free exit.
fn single_body_and_exit(
    f: &Function,
    env: &VerEnv,
    (h, body): (usize, &BTreeSet<usize>),
) -> Option<(usize, usize)> {
    let (b_body, exit) = header_branch_targets(f, h)?;
    let valid_body = body.len() == 2 && body.contains(&b_body) && b_body != h;
    if !valid_body || body.contains(&exit) {
        return None;
    }
    let small = f.blocks[b_body].insts.len() <= 32;
    (small && single_header_exit(f, env, (h, exit, body))).then_some((b_body, exit))
}

// TRLC-LINKS: REQ-TC-625
fn header_branch_targets(f: &Function, h: usize) -> Option<(usize, usize)> {
    let Term::CondBr(_, t1, t2) = &f.blocks[h].term else {
        return None;
    };
    (t1.args.is_empty() && t2.args.is_empty()).then_some((t1.block.0 as usize, t2.block.0 as usize))
}

/// Guard pointer-inequality pairs and `(inst_idx, old_res, replacement_val)` CSE substitutions.
type StepCseLoads = (Vec<(Value, Value)>, Vec<(usize, Value, Value)>);

// TRLC-LINKS: REQ-TC-625
/// Scans `b_body` for repeated 1-word non-volatile loads of the same `(entry_ptr, step, ty)`
/// separated only by 1-word non-volatile stores through distinct same-step pointer IVs.
fn find_step_cse_loads(
    f: &Function,
    b_body: usize,
    ivs: &BTreeMap<Value, (Value, i64)>,
) -> Option<StepCseLoads> {
    let insts = &f.blocks[b_body].insts;
    if insts.iter().any(blocks_step_cse) {
        return None;
    }
    let mut prev: Vec<((Value, i64, Type), usize, Value)> = Vec::new();
    let mut ne_pairs: Vec<(Value, Value)> = Vec::new();
    let mut repls: Vec<(usize, Value, Value)> = Vec::new();
    for (idx, inst) in insts.iter().enumerate() {
        let Some((key, res)) = step_cse_load_key(inst, ivs) else {
            continue;
        };
        record_step_cse_load(
            (f, insts, ivs),
            (idx, res, key),
            (&mut prev, &mut ne_pairs, &mut repls),
        );
    }
    (!repls.is_empty() && ne_pairs.len() <= 2).then_some((ne_pairs, repls))
}

// TRLC-LINKS: REQ-TC-625
fn blocks_step_cse(inst: &Inst) -> bool {
    let vol_mem = matches!(inst.op, Opcode::Load | Opcode::Store) && inst.flags.vol;
    vol_mem || (inst.op == Opcode::Call && !inst.flags.nomem)
}

// TRLC-LINKS: REQ-TC-625
fn step_cse_load_key(
    inst: &Inst,
    ivs: &BTreeMap<Value, (Value, i64)>,
) -> Option<((Value, i64, Type), Value)> {
    if inst.op != Opcode::Load {
        return None;
    }
    let (res, ty) = (inst.result?, inst.ty?);
    if ty.words() != 1 {
        return None;
    }
    let &(ent, step) = ivs.get(&inst.args[0])?;
    Some(((ent, step, ty), res))
}

/// Output accumulators for [`record_step_cse_load`].
type StepCseAcc<'a> = (
    &'a mut Vec<((Value, i64, Type), usize, Value)>,
    &'a mut Vec<(Value, Value)>,
    &'a mut Vec<(usize, Value, Value)>,
);

// TRLC-LINKS: REQ-TC-625
fn record_step_cse_load(
    (f, insts, ivs): (&Function, &[Inst], &BTreeMap<Value, (Value, i64)>),
    (idx, res, key @ (ent, step, _)): (usize, Value, (Value, i64, Type)),
    (prev, ne_pairs, repls): StepCseAcc<'_>,
) {
    let Some(&(_, first_idx, first_val)) = prev.iter().find(|p| p.0 == key) else {
        prev.push((key, idx, res));
        return;
    };
    let Some(pairs) = intervening_step_stores((f, ivs), &insts[first_idx + 1..idx], (ent, step))
    else {
        return;
    };
    if pairs.is_empty() {
        return;
    }
    for p in pairs {
        if !ne_pairs.contains(&p) {
            ne_pairs.push(p);
        }
    }
    repls.push((idx, res, first_val));
}

// TRLC-LINKS: REQ-TC-625
/// Returns `(ent, store_ent)` pairs needed to prove every store in `mid` misses `ent` at step
/// `step`, or `None` if an intervening instruction may alias unconditionally.
fn intervening_step_stores(
    (f, ivs): (&Function, &BTreeMap<Value, (Value, i64)>),
    mid: &[Inst],
    target: (Value, i64),
) -> Option<Vec<(Value, Value)>> {
    let mut pairs = Vec::new();
    for inst in mid {
        let Some(pair) = check_mid_inst((f, ivs), inst, target)? else {
            continue;
        };
        if !pairs.contains(&pair) {
            pairs.push(pair);
        }
    }
    Some(pairs)
}

// TRLC-LINKS: REQ-TC-625
/// Returns `Ok(Some(pair))` for a guardable same-step store, `Ok(None)` for a harmless op,
/// or `None` when `inst` may unconditionally clobber `target`.
fn check_mid_inst(
    (f, ivs): (&Function, &BTreeMap<Value, (Value, i64)>),
    inst: &Inst,
    (ent, step): (Value, i64),
) -> Option<Option<(Value, Value)>> {
    match inst.op {
        Opcode::Store => guard_pair_for_store((f, ivs), inst, (ent, step)).map(Some),
        Opcode::Call if inst.flags.nomem => Some(None),
        op if op.has_side_effects() => None,
        _ => Some(None),
    }
}

// TRLC-LINKS: REQ-TC-625
fn guard_pair_for_store(
    (f, ivs): (&Function, &BTreeMap<Value, (Value, i64)>),
    inst: &Inst,
    (ent, step): (Value, i64),
) -> Option<(Value, Value)> {
    if inst.flags.vol || f.ty(inst.args[1]).words() != 1 {
        return None;
    }
    let &(q_ent, q_step) = ivs.get(&inst.args[0])?;
    if q_step != step || q_ent == ent {
        return None;
    }
    Some(if ent.0 < q_ent.0 {
        (ent, q_ent)
    } else {
        (q_ent, ent)
    })
}

// TRLC-LINKS: REQ-TC-625
/// Clones the loop of `plan`, removes the CSE'd loads in the copy, wires exit stubs, and
/// emits the `p_entry != q_entry` guard chain from `plan.e`.
fn apply_step_cse_plan(f: &mut Function, plan: StepCsePlan, done: &mut BTreeSet<usize>) {
    let used_out = header_used_outside(f, &plan.body, plan.h);
    let order: Vec<usize> = plan.body.iter().copied().collect();
    let base = f.blocks.len();
    let bmap: BTreeMap<usize, usize> = order
        .iter()
        .enumerate()
        .map(|(n, &b)| (b, base + n))
        .collect();
    let vmap = alloc_copy_vmap(f, &order);
    let mut copies: Vec<BlockData> = order
        .iter()
        .map(|&bi| clone_one_block(&f.blocks[bi], &bmap, &vmap))
        .collect();
    let body_ci = bmap[&plan.b_body] - base;
    let mut cse_map: BTreeMap<Value, Value> = BTreeMap::new();
    let mut drop_idx: BTreeSet<usize> = BTreeSet::new();
    for &(idx, old_r, first_v) in &plan.repls {
        drop_idx.insert(idx);
        cse_map.insert(vmap[&old_r], vmap[&first_v]);
    }
    let mut kept = Vec::with_capacity(copies[body_ci].insts.len());
    for (idx, inst) in copies[body_ci].insts.drain(..).enumerate() {
        if !drop_idx.contains(&idx) {
            kept.push(inst);
        }
    }
    copies[body_ci].insts = kept;
    subst_block(&mut copies[body_ci], &cse_map);
    let h_copy = bmap[&plan.h];
    wire_step_cse_exits(f, &plan, (&used_out, h_copy, &vmap, copies));
    done.insert(plan.h);
    done.insert(h_copy);
    emit_step_cse_guards(f, &plan, h_copy);
}

// TRLC-LINKS: REQ-TC-625
fn clone_one_block(
    orig: &BlockData,
    bmap: &BTreeMap<usize, usize>,
    vmap: &BTreeMap<Value, Value>,
) -> BlockData {
    let mut nb = orig.clone();
    nb.params = nb.params.iter().map(|p| vmap[p]).collect();
    for i in &mut nb.insts {
        i.result = i.result.map(|r| vmap[&r]);
    }
    subst_block(&mut nb, vmap);
    for t in nb.term.targets_mut() {
        if let Some(&m) = bmap.get(&(t.block.0 as usize)) {
            t.block = Block(m as u32);
        }
    }
    nb
}

// TRLC-LINKS: REQ-TC-625
fn wire_step_cse_exits(
    f: &mut Function,
    plan: &StepCsePlan,
    (used_out, h_copy, vmap, mut copies): (
        &[Value],
        usize,
        &BTreeMap<Value, Value>,
        Vec<BlockData>,
    ),
) {
    let base = f.blocks.len();
    let omap: BTreeMap<Value, Value> = used_out
        .iter()
        .map(|&v| (v, f.new_value(f.ty(v))))
        .collect();
    for (bi, b) in f.blocks.iter_mut().enumerate() {
        if !plan.body.contains(&bi) {
            subst_block(b, &omap);
        }
    }
    for v in used_out {
        f.blocks[plan.exit].params.push(omap[v]);
    }
    let stub_o = base + copies.len();
    let stub_c = stub_o + 1;
    retarget_exit(&mut f.blocks[plan.h], plan.exit, stub_o);
    retarget_exit(&mut copies[h_copy - base], plan.exit, stub_c);
    f.blocks.extend(copies);
    let copy_out: Vec<Value> = used_out.iter().map(|v| vmap[v]).collect();
    for vals in [used_out.to_vec(), copy_out] {
        f.blocks.push(bare_block(Term::Br(Target {
            block: Block(plan.exit as u32),
            args: vals,
        })));
    }
}

// TRLC-LINKS: REQ-TC-625
fn emit_step_cse_guards(f: &mut Function, plan: &StepCsePlan, h_copy: usize) {
    let c0 = f.blocks.len();
    let nchk = plan.ne_pairs.len();
    let fast = c0 + nchk;
    let slow = fast + 1;
    let tgt = |b: usize| Target {
        block: Block(b as u32),
        args: vec![],
    };
    f.blocks[plan.e].term = Term::Br(tgt(c0));
    f.blocks[plan.e].prob = None;
    for (k, &(a, b)) in plan.ne_pairs.iter().enumerate() {
        let (cmp, inst) = mk(f, (Type::I1, Opcode::Cmp, Imm::Cond(Cond::Ne)), vec![a, b]);
        let next = if k + 1 < nchk { c0 + k + 1 } else { fast };
        let mut bd = bare_block(Term::CondBr(cmp, tgt(next), tgt(slow)));
        bd.insts.push(inst);
        f.blocks.push(bd);
    }
    for to in [h_copy, plan.h] {
        f.blocks.push(bare_block(Term::Br(Target {
            block: Block(to as u32),
            args: plan.pre_t.args.clone(),
        })));
    }
    let tests: Vec<usize> = (c0..fast).collect();
    crate::guard::mark(f, (&tests, slow), crate::guard::GuardKind::Disjoint);
}
