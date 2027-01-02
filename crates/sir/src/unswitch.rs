// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Loop unswitching: a loop that tests a loop-invariant condition (Faust's bypass switch
//! `iSlowN ? a : b`) runs as two copies, one per value of the condition, chosen once before
//! the loop; and steady-state versioning: a header parameter whose every latch argument is
//! the same constant `K` (Faust's first-sample pulse `iVec0[1]`, which is 1 after the first
//! sample) gets a copy that is entered when the parameter's entry value is already `K` and
//! uses `K` for it. In each copy the selects and branches on the known value fold away.
//!
//! Both rewrites are exact: the condition is the same value in every iteration, and with
//! entry value `K` the parameter is `K` in every iteration. Size caps: at most
//! [`MAX_CONDITIONS`] conditions per loop and [`UNSWITCH_MAX`] instructions for all copies
//! of a loop together; never at `-Os` or with `-fno-version-loops`. The choice costs one
//! conditional jump per call (not taken 1 cycle, taken 4 with the aborted fetches, PGR 4-16,
//! 4-115) against a conditional move per select and iteration (PGR 4-91). Design:
//! research compiler-ideas/selects/DESIGN.md section 4.1; decision ADR-TC-UNSWITCH-SINK.
//!
//! Re-entry (`SIR_STEADY_REENTRY`, on by default on the adsp-2156x only; docs/perf.md): the original loop of a
//! steady-state copy branches back into the copy instead of to its own header, since every
//! latch passes `K`. The original then runs at most one iteration (Faust: the first sample of
//! the first call) and the rest of the trip runs in the copy.

use crate::ir::*;
use crate::loopcopy::{self, Loop, LoopCopy};
use std::collections::{BTreeMap, BTreeSet};

/// The share, in thousandths, of the runs that take a steady-state copy (`SIR_LOOP_TRIPS`):
/// the general copy runs until the state settles, which for a Faust DSP is its first call.
/// Seven of eight leaves the general copy above crate::freq::COLD, so the passes for cold
/// code leave it as it is.
pub(crate) const STEADY_PROB: u16 = 875;

/// Largest number of conditions one loop is unswitched on.
pub const MAX_CONDITIONS: usize = 2;
/// Largest number of SIR instructions of all copies of one loop together.
pub const UNSWITCH_MAX: usize = 600;

/// What a copy may assume.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cand {
    /// An `i1` defined before the loop that a select or branch in the loop tests.
    Cond(Value),
    /// Header parameter (index) whose latch arguments are all the constant.
    Steady(usize, i64),
}

/// One loop copy made by [`unswitch_loops`]: (original header, copy header, value map), so
/// the caller can carry per-loop facts (versioning assumptions) to the copy.
pub type Copied = (usize, usize, BTreeMap<Value, Value>);

/// Unswitches every innermost loop of `f` on its best invariant conditions and steady-state
/// parameters; returns the copies made. The caller folds the copies afterwards
/// ([`fold_selects`], `fold_constants`, `fold_branches`).
// TRLC-LINKS: REQ-TC-177
pub fn unswitch_loops(f: &mut Function) -> Vec<Copied> {
    if f.attrs.opt_size || f.attrs.no_version || off_by_env() {
        return Vec::new();
    }
    let mut copied = Vec::new();
    let loops: Vec<Loop> = loopcopy::innermost_loops(f)
        .into_iter()
        .filter(|l| !calls(f, l))
        .collect();
    for l in loops {
        let picked = pick(f, &l);
        copied.extend(apply(f, l, &picked));
    }
    copied
}

/// The loop calls a function that may touch memory: its time is the callee's, and such loops
/// (per-channel loops around block calls) run a few times, so the entry test does not pay
/// back (measured: +11 cycles on five WCET bounds of an application graph).
// TRLC-LINKS: REQ-TC-177
fn calls(f: &Function, l: &Loop) -> bool {
    l.body
        .iter()
        .flat_map(|b| f.blocks[*b].insts.iter())
        .any(|i| matches!(i.op, Opcode::Call | Opcode::CallInd) && !i.flags.nomem)
}

/// `SIR_UNSWITCH=0` turns the pass off (A/B measurements).
// TRLC-LINKS: REQ-TC-177
fn off_by_env() -> bool {
    std::env::var("SIR_UNSWITCH").is_ok_and(|v| v == "0")
}

/// The candidates of `l` worth a copy, best first, within the size caps.
// TRLC-LINKS: REQ-TC-177
fn pick(f: &Function, l: &Loop) -> Vec<Cand> {
    let mut cands: Vec<(usize, Cand)> = conds(f, l)
        .into_iter()
        .map(Cand::Cond)
        .chain(steady(f, l))
        .map(|c| (benefit(f, l, c), c))
        .filter(|(b, _)| *b > 0)
        .collect();
    cands.sort_by(|a, b| b.0.cmp(&a.0));
    let size = loopcopy::size(f, l).max(1);
    let fit = (0..=MAX_CONDITIONS)
        .take_while(|n| size << n <= UNSWITCH_MAX)
        .last()
        .unwrap_or(0);
    cands.into_iter().take(fit).map(|(_, c)| c).collect()
}

/// `i1` values defined outside the loop that a select (as condition) or a `cbr` in it tests.
// TRLC-LINKS: REQ-TC-177
fn conds(f: &Function, l: &Loop) -> Vec<Value> {
    let defs = loopcopy::defined_in(f, &l.body);
    let mut out: Vec<Value> = Vec::new();
    for c in l.body.iter().flat_map(|b| tested(&f.blocks[*b])) {
        if !defs.contains(&c) && f.ty(c) == Type::I1 && !out.contains(&c) {
            out.push(c);
        }
    }
    out
}

/// The conditions the selects and the `cbr` of block `bd` test.
// TRLC-LINKS: REQ-TC-177
fn tested(bd: &BlockData) -> Vec<Value> {
    let sel = bd
        .insts
        .iter()
        .filter(|i| i.op == Opcode::Select)
        .map(|i| i.args[0]);
    let br = match bd.term {
        Term::CondBr(c, ..) => Some(c),
        _ => None,
    };
    sel.chain(br).collect()
}

/// Integer constants of `f`.
// TRLC-LINKS: REQ-TC-177
pub(crate) fn int_consts(f: &Function) -> BTreeMap<Value, i64> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| match (i.op, i.result, &i.imm) {
            (Opcode::Const, Some(r), Imm::Int(n)) => Some((r, *n)),
            _ => None,
        })
        .collect()
}

/// Header parameters of integer type whose every latch passes the same constant.
// TRLC-LINKS: REQ-TC-177
fn steady(f: &Function, l: &Loop) -> Vec<Cand> {
    let consts = int_consts(f);
    let hp = &f.blocks[l.header].params;
    (0..hp.len())
        .filter(|k| f.ty(hp[*k]).is_int() && !f.ty(hp[*k]).is_64())
        .filter_map(|k| latch_const(f, (l, &consts), k).map(|n| Cand::Steady(k, n)))
        .collect()
}

/// The constant every latch of `l` passes for header parameter `k`, if they agree.
// TRLC-LINKS: REQ-TC-177
fn latch_const(f: &Function, (l, consts): (&Loop, &BTreeMap<Value, i64>), k: usize) -> Option<i64> {
    let h = Block(l.header as u32);
    let args: Vec<Value> = l
        .body
        .iter()
        .flat_map(|b| f.blocks[*b].term.targets())
        .filter(|t| t.block == h)
        .map(|t| t.args[k])
        .collect();
    let first = *consts.get(args.first()?)?;
    args.iter()
        .all(|a| consts.get(a) == Some(&first))
        .then_some(first)
}

/// The value a candidate makes known in a copy.
// TRLC-LINKS: REQ-TC-177
fn known_value(f: &Function, l: &Loop, c: Cand) -> Value {
    match c {
        Cand::Cond(v) => v,
        Cand::Steady(k, _) => f.blocks[l.header].params[k],
    }
}

/// Instructions of the loop that fold in a copy that knows `c`: pure instructions whose
/// operands become known, selects on a known condition, branches on one.
// TRLC-LINKS: REQ-TC-177
fn benefit(f: &Function, l: &Loop, c: Cand) -> usize {
    let mut known: BTreeSet<Value> = int_consts(f).into_keys().collect();
    known.insert(known_value(f, l, c));
    let mut n = 0;
    for b in f
        .rpo()
        .into_iter()
        .map(|b| b.0 as usize)
        .filter(|b| l.body.contains(b))
    {
        n += fold_count(&f.blocks[b], &mut known);
    }
    n
}

/// [`benefit`] of one block; extends `known` by the results that fold.
// TRLC-LINKS: REQ-TC-177
fn fold_count(bd: &BlockData, known: &mut BTreeSet<Value>) -> usize {
    let mut n = 0;
    for i in &bd.insts {
        let Some(r) = i.result else { continue };
        if i.op == Opcode::Select && known.contains(&i.args[0]) {
            n += 1;
        } else if foldable(i) && i.args.iter().all(|a| known.contains(a)) {
            known.insert(r);
            n += 1;
        }
    }
    let br = matches!(bd.term, Term::CondBr(c, ..) if known.contains(&c));
    n + 2 * usize::from(br)
}

/// Pure scalar instructions that `fold_constants` folds.
// TRLC-LINKS: REQ-TC-177
pub(crate) fn foldable(i: &Inst) -> bool {
    use Opcode::*;
    let scalar =
        i.ty.is_some_and(|t| !matches!(t, Type::Acc | Type::Circ(_) | Type::V2(_)));
    let op = matches!(
        i.op,
        Add | Sub | Mul | Neg | Abs | Min | Max | And | Or | Xor | Not | Shl | Shr | Cmp | Conv
    );
    scalar && op && !i.args.is_empty()
}

/// The blocks that can follow `block` once the values of `constants` are known.
// TRLC-LINKS: REQ-TC-177
fn successors(block: &BlockData, constants: &BTreeMap<Value, i64>) -> Vec<usize> {
    let targets = match &block.term {
        Term::CondBr(c, yes, no) => match constants.get(c) {
            Some(0) => vec![no],
            Some(_) => vec![yes],
            None => vec![yes, no],
        },
        t => t.targets(),
    };
    targets.into_iter().map(|t| t.block.0 as usize).collect()
}

/// A previous split can hide the only use of a nested switch. Follow
/// constant branches before deciding whether a second copy earns its test.
// TRLC-LINKS: REQ-TC-177
fn reaches_test(f: &Function, l: &Loop, v: Value) -> bool {
    let constants = int_consts(f);
    let mut pending = vec![l.header];
    let mut seen = BTreeSet::new();
    while let Some(b) = pending.pop() {
        if !l.body.contains(&b) || !seen.insert(b) {
            continue;
        }
        let block = &f.blocks[b];
        if tested(block).contains(&v) {
            return true;
        }
        pending.extend(successors(block, &constants));
    }
    false
}

/// A loop or a copy of it, with the names its values have there.
type Renamed = (Loop, BTreeMap<Value, Value>);

/// Unswitches `l` on `picked` in order, skipping unreachable tests.
// TRLC-LINKS: REQ-TC-177
fn apply(f: &mut Function, l: Loop, picked: &[Cand]) -> Vec<Copied> {
    let mut copied = Vec::new();
    let mut loops: Vec<Renamed> = vec![(l, BTreeMap::new())];
    for c in picked {
        let mut next = Vec::new();
        // Re-entry only for the last split: no copy of the original is made after it.
        let reenter = reentry_on() && matches!(c, Cand::Steady(..)) && Some(c) == picked.last();
        for (mut lp, vm) in loops {
            let cc = rename(*c, &vm);
            let split = copied.is_empty() || tests(f, &lp, cc);
            let copy = split.then(|| version(f, (&mut lp, reenter), cc));
            let copy = copy.map(|(copy, cl)| {
                copied.push((lp.header, cl.header, copy.vals.clone()));
                let mut cvm = vm.clone();
                cvm.extend(copy.vals);
                (cl, cvm)
            });
            next.push((lp, vm));
            next.extend(copy);
        }
        loops = next;
    }
    copied
}

/// Whether loop `l` still tests `c`: a condition by a branch that it can reach.
// TRLC-LINKS: REQ-TC-177
fn tests(f: &Function, l: &Loop, c: Cand) -> bool {
    match c {
        Cand::Cond(v) => reaches_test(f, l, v),
        Cand::Steady(..) => true,
    }
}

/// A candidate of the original loop for a copy whose values `vm` renamed.
// TRLC-LINKS: REQ-TC-177
fn rename(c: Cand, vm: &BTreeMap<Value, Value>) -> Cand {
    match c {
        Cand::Cond(v) => Cand::Cond(*vm.get(&v).unwrap_or(&v)),
        s => s,
    }
}

/// A new constant instruction at the end of block `b`'s instructions.
// TRLC-LINKS: REQ-TC-177
pub(crate) fn push_const(f: &mut Function, b: usize, (t, n): (Type, i64)) -> Value {
    let r = f.new_value(t);
    f.blocks[b].insts.push(Inst {
        result: Some(r),
        ty: Some(t),
        op: Opcode::Const,
        flags: Flags::default(),
        imm: Imm::Int(n),
        args: vec![],
    });
    r
}

/// Copies `l` and enters the copy when `c` holds; in the copy the known value is replaced
/// by its constant (and for a condition, the original gets `false`). Returns the copy and
/// its loop; `l` gets its new preheader.
// TRLC-LINKS: REQ-TC-177
fn version(f: &mut Function, (l, reenter): (&mut Loop, bool), c: Cand) -> (LoopCopy, Loop) {
    let copy = loopcopy::copy_loop(f, l);
    let pre = l.pre;
    let (test, known, in_copy) = match c {
        Cand::Cond(v) => (v, v, (Type::I1, 1)),
        Cand::Steady(k, n) => {
            let p = f.blocks[l.header].params[k];
            let t = f.ty(p);
            let entry = loopcopy::entry_args(f, l)[k];
            let kv = push_const(f, pre, (t, n));
            (push_cmp_eq(f, pre, (entry, kv)), p, (t, n))
        }
    };
    let kc = push_const(f, pre, in_copy);
    let renamed = *copy.vals.get(&known).unwrap_or(&known);
    replace_in(f, (&copy.as_loop(l, pre), renamed), kc);
    if let Cand::Cond(v) = c {
        let kf = push_const(f, pre, (Type::I1, 0));
        replace_in(f, (l, v), kf);
    }
    let (mut p1, p0) = loopcopy::branch_to_copy(f, (l, &copy), test);
    if matches!(c, Cand::Steady(..)) && crate::clock::settings::switch_on("SIR_LOOP_TRIPS") {
        f.blocks[pre].prob = Some(STEADY_PROB);
    }
    if reenter {
        // Every latch passes the constant (`latch_const`): from the second iteration on the
        // copy's assumption holds, so the original runs at most one iteration.
        p1 = loopcopy::copy_entry(f, p1, copy.blocks[&l.header]);
        loopcopy::retarget_back_edges(f, l, p1);
    }
    let cl = copy.as_loop(l, p1);
    l.pre = p0;
    (copy, cl)
}

/// `SIR_STEADY_REENTRY=1` sends the original loop of a steady copy to the copy once the
/// assumption holds (the original's back edges go to the copy's entry; for memory words,
/// crate::steadymem; on by default on the adsp-2156x only, REQ-TC-1335).
// TRLC-LINKS: REQ-TC-1283, REQ-TC-1335
pub(crate) fn reentry_on() -> bool {
    crate::clock::settings::switch_on("SIR_STEADY_REENTRY")
}

/// `cmp.eq a, b` at the end of block `b`.
// TRLC-LINKS: REQ-TC-177
pub(crate) fn push_cmp_eq(f: &mut Function, b: usize, (x, y): (Value, Value)) -> Value {
    let r = f.new_value(Type::I1);
    f.blocks[b].insts.push(Inst {
        result: Some(r),
        ty: Some(Type::I1),
        op: Opcode::Cmp,
        flags: Flags::default(),
        imm: Imm::Cond(Cond::Eq),
        args: vec![x, y],
    });
    r
}

/// Replaces the uses of `v` inside loop `l` by `by`.
// TRLC-LINKS: REQ-TC-177
fn replace_in(f: &mut Function, (l, v): (&Loop, Value), by: Value) {
    let map: BTreeMap<Value, Value> = [(v, by)].into_iter().collect();
    for b in &l.body {
        loopcopy::subst_in(&mut f.blocks[*b], &map);
    }
}

/// `select k, a, b` on a constant `k` becomes its chosen operand, `select c, a, a` becomes
/// `a`. Returns whether anything changed.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
pub fn fold_selects(f: &mut Function) -> bool {
    let consts = int_consts(f);
    let map: BTreeMap<Value, Value> = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .filter_map(|i| Some((i.result?, chosen(i, &consts)?)))
        .collect();
    if map.is_empty() {
        return false;
    }
    let resolved: BTreeMap<Value, Value> = map.keys().map(|k| (*k, chase(&map, *k))).collect();
    for b in &mut f.blocks {
        b.insts
            .retain(|i| !i.result.is_some_and(|r| resolved.contains_key(&r)));
        loopcopy::subst_in(b, &resolved);
    }
    true
}

/// The operand a select always picks: on a constant condition, or with equal operands.
// TRLC-LINKS: REQ-TC-177, REQ-TC-178
fn chosen(i: &Inst, consts: &BTreeMap<Value, i64>) -> Option<Value> {
    if i.op != Opcode::Select {
        return None;
    }
    match consts.get(&i.args[0]) {
        Some(n) if n & 1 == 1 => Some(i.args[1]),
        Some(_) => Some(i.args[2]),
        None => (i.args[1] == i.args[2]).then_some(i.args[1]),
    }
}

/// Follows `map` from `v` to a value it does not map.
// TRLC-LINKS: REQ-TC-177
fn chase(map: &BTreeMap<Value, Value>, mut v: Value) -> Value {
    while let Some(n) = map.get(&v) {
        v = *n;
    }
    v
}
