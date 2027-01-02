// ENGMODEL-OWNER-UNIT: FU-TC-SIR-CFOPT
//! If-conversion: small, speculation-safe if-diamonds and triangles become straight-line
//! code with `select`s.
//!
//! A block `H` ending `cbr c, T(..), F(..)` where
//!
//! * diamond: `T` and `F` each have `H` as their only predecessor, no parameters, and end in
//!   `br J(aT)` / `br J(aF)` to the same block `J`;
//! * triangle: one arm is such a block ending `br J(aT)` and the other edge goes straight to
//!   `J(aF)`;
//!
//! becomes `H: <T's instructions> <F's instructions> br J(select c, aT, aF)` (one `select`
//! per parameter of `J` whose two arguments differ). The arms are speculated, so they may
//! only hold instructions that are pure, cheap and cannot trap or touch memory in a way the
//! original did not:
//!
//! * no store, call, intrinsic, `stack`, volatile access;
//! * no division, remainder or square root (calls or long sequences on the SHARC) and no
//!   64-bit arithmetic (software);
//! * a load only from an address that `H` itself already loads from or stores to in the
//!   same space (so the word is accessed whenever the arm could run): a speculative read
//!   of a peripheral register, an unmapped address or external memory is never created;
//!   or ([`Spec::Wide`]) from an address inside a `noalias N` parameter's extent (the
//!   caller's object, ADR-TC-IFCONV-SPECLOAD) or between two words of one object that both
//!   paths access ([`Witnesses`]); such arms convert only where the selects
//!   are no slower than either path ([`never_slower`]), so a rare arm (the event side of a
//!   Faust select, research asm-ref/trk/GAP2.md row G) is never speculated on the common
//!   path;
//! * arms of at most [`ARM_MAX`] instructions always (a branch costs 2-5 cycles anyway), of
//!   at most [`ARM_MAX_LOOP`] when `H` lies on a cycle (converting a loop body to one block
//!   lets the backend pipeline it; [`crate::sink`] re-forms regions late where they pay);
//!   larger arms when the cost model says the selects are cheaper than the branch both on
//!   average (each arm taken half the time) and on the slowest path, so no WCET bound
//!   rises ([`pays`]; research compiler-ideas/selects/DESIGN.md section 3).
//!
//! Selects keep exact semantics (no min/max/clip matching here: their NaN and signed-zero
//! behaviour differs, see sharc-cc isel). `select` is in the SMT encoding, so sir-tv checks
//! every conversion. The speculation policy is decision ADR-TC-IFCONV in
//! model/decisions.yml.

use crate::ir::*;
use crate::opt::{address_keys, int_consts, Root};
use std::collections::BTreeMap;

/// Root and offset of the addresses of a function.
type Keys = BTreeMap<Value, (Root, i64)>;

/// Largest arm (instructions) always converted.
pub const ARM_MAX: usize = 4;
/// Largest arm always converted when the branch is inside a loop.
pub const ARM_MAX_LOOP: usize = 16;
/// Largest arm the cost model considers.
const ARM_CAP: usize = 64;
/// Cycles of a taken conditional jump with its flag stall (PGR 4-16, 4-115).
const TAKEN: u32 = 5;
/// Cycles of a not-taken conditional jump with its flag stall (PGR 4-115).
const NOT_TAKEN: u32 = 2;
/// Cycles of a taken unconditional jump (PGR 4-16).
const JUMP: u32 = 4;

// TRLC-LINKS: REQ-TC-179, REQ-TC-207
/// Converts until nothing changes; true if anything did.
pub fn if_convert(f: &mut Function) -> bool {
    let cyc = on_cycle(f);
    let mut any = false;
    let mut guard = 0;
    while convert_one(f, &cyc) {
        any = true;
        guard += 1;
        if guard > 10_000 {
            break;
        }
    }
    any
}

// TRLC-LINKS: REQ-TC-179
fn on_cycle(f: &Function) -> Vec<bool> {
    let n = f.blocks.len();
    let succ: Vec<Vec<usize>> = f
        .blocks
        .iter()
        .map(|b| {
            b.term
                .targets()
                .iter()
                .map(|t| t.block.0 as usize)
                .collect()
        })
        .collect();
    (0..n).map(|b| reaches(&succ, b)).collect()
}

// TRLC-LINKS: REQ-TC-179
/// Block `b` reaches itself through the successor lists `succ`.
fn reaches(succ: &[Vec<usize>], b: usize) -> bool {
    let mut seen = vec![false; succ.len()];
    let mut work = succ[b].clone();
    while let Some(x) = work.pop() {
        if x == b {
            return true;
        }
        if !std::mem::replace(&mut seen[x], true) {
            work.extend(succ[x].iter().copied());
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-207
fn wide(t: Type) -> bool {
    t.is_64() || matches!(t, Type::Acc | Type::Circ(_))
}

/// The word an address names, for comparing accesses: `ptradd base, index` by its operands,
/// `addr @sym+off` by symbol and offset, anything else by its value.
#[derive(Clone, PartialEq, Eq, Debug)]
enum AddrKey {
    Sum(Value, Value),
    Sym(String, i64),
    Val(Value),
}

// TRLC-LINKS: REQ-TC-207
/// The key of address `a`, defined in head `h` or arm `arm` (or an `addr` anywhere).
fn addr_key(f: &Function, (h, arm): (&BlockData, &BlockData), a: Value) -> AddrKey {
    let def = h
        .insts
        .iter()
        .chain(arm.insts.iter())
        .find(|i| i.result == Some(a))
        .or_else(|| {
            f.blocks
                .iter()
                .flat_map(|b| b.insts.iter())
                .find(|i| i.result == Some(a) && i.op == Opcode::Addr)
        });
    match def {
        Some(i) if i.op == Opcode::PtrAdd => AddrKey::Sum(i.args[0], i.args[1]),
        Some(Inst {
            op: Opcode::Addr,
            imm: Imm::Sym(s, o),
            ..
        }) => AddrKey::Sym(s.clone(), *o),
        _ => AddrKey::Val(a),
    }
}

// TRLC-LINKS: REQ-TC-207
/// Operations never speculated: stores, calls, intrinsics, stack slots, division, remainder,
/// square root and circular-buffer operations.
fn never_speculated(op: Opcode) -> bool {
    matches!(
        op,
        Opcode::Store
            | Opcode::Call
            | Opcode::CallInd
            | Opcode::Intrin
            | Opcode::Stack
            | Opcode::Div
            | Opcode::Rem
            | Opcode::Sqrt
            | Opcode::CircNew
            | Opcode::CircAdd
            | Opcode::CircPtr
    )
}

// TRLC-LINKS: REQ-TC-207
/// A 64-bit, accumulator or circular result or operand of `i`.
fn wide_operands(f: &Function, i: &Inst) -> bool {
    i.ty.is_some_and(wide) || i.args.iter().any(|a| wide(f.ty(*a)))
}

/// How an arm's instructions may run although the branch would not have taken it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Spec {
    /// Every load reads a word the head itself accesses (the original rule).
    Head,
    /// Some load needs [`known_word`] or [`Witnesses`]: a word that surely exists. Such arms
    /// convert only where the selects are no slower than either path ([`never_slower`]).
    Wide,
}

// TRLC-LINKS: REQ-TC-207
/// The non-volatile, single-word accesses of block `b`: address key and width.
fn accesses(
    f: &Function,
    (h, arm): (&BlockData, &BlockData),
    b: &BlockData,
) -> Vec<(AddrKey, Option<Type>)> {
    let key = |a: Value| addr_key(f, (h, arm), a);
    b.insts
        .iter()
        .filter_map(|i| match i.op {
            Opcode::Load if !i.flags.vol => Some((key(i.args[0]), i.ty)),
            Opcode::Store if !i.flags.vol => Some((key(i.args[0]), Some(f.ty(i.args[1])))),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-300
/// A word that exists whenever the function runs: the load's address is `ptradd %k, c` (or
/// `%k`) with parameter `k` a `noalias N` pointer and `0 <= c < N` (the extent is the caller's
/// object, ADR-TC-IFCONV-SPECLOAD). `SIR_IFCONV_SPEC=0` turns this off (A/B measurements).
fn known_word(f: &Function, i: &Inst) -> bool {
    let off = std::env::var("SIR_IFCONV_SPEC").is_ok_and(|v| v == "0");
    !off && in_noalias_extent(f, i.args[0])
}

// TRLC-LINKS: REQ-TC-300
/// Address `a` is `ptradd %k, c` (defined anywhere) or `%k`, a word inside parameter `k`'s
/// `noalias` extent.
pub(crate) fn in_noalias_extent(f: &Function, a: Value) -> bool {
    let def = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .find(|i| i.result == Some(a) && i.op == Opcode::PtrAdd);
    let (base, off) = match def {
        Some(i) => (i.args[0], const_int(f, i.args[1])),
        None => (a, Some(0)),
    };
    let Some(p) = f.blocks[0].params.iter().position(|x| *x == base) else {
        return false;
    };
    let n = f.attrs.noalias_of(p as u32).unwrap_or(0);
    off.is_some_and(|c| (0..i64::from(n)).contains(&c))
}

// TRLC-LINKS: REQ-TC-300
/// The integer a `const` defines `v` as, if any.
fn const_int(f: &Function, v: Value) -> Option<i64> {
    f.blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .find_map(|i| match (i.result, i.op, &i.imm) {
            (Some(r), Opcode::Const, Imm::Int(n)) if r == v => Some(*n),
            _ => None,
        })
}

/// The words that run on both paths of a branch access, by the root of their address: the least
/// and the greatest offset.
type Witnesses = BTreeMap<Root, (i64, i64)>;

// TRLC-LINKS: REQ-TC-300
/// The words that head `h` accesses, and those its join does before anything else can end the
/// path. A root with a volatile access anywhere may be a block of registers, and has none.
fn witnesses(f: &Function, keys: &Keys, (h, join): (usize, usize)) -> Witnesses {
    let key = |a: Value| keys.get(&a).cloned().unwrap_or((Root::Val(a), 0));
    let access = |i: &&Inst| matches!(i.op, Opcode::Load | Opcode::Store);
    let plain = |i: &&Inst| !matches!(i.op, Opcode::Call | Opcode::CallInd | Opcode::Intrin);
    let (head, after) = (f.blocks[h].insts.iter(), f.blocks[join].insts.iter());
    let mut out = Witnesses::new();
    for i in head.chain(after.take_while(plain)).filter(access) {
        let (root, at) = key(i.args[0]);
        let (lo, hi) = out.entry(root).or_insert((at, at));
        (*lo, *hi) = ((*lo).min(at), (*hi).max(at));
    }
    let all = f.blocks.iter().flat_map(|b| &b.insts).filter(access);
    for i in all.filter(|i| i.flags.vol) {
        out.remove(&key(i.args[0]).0);
    }
    out
}

// TRLC-LINKS: REQ-TC-300
/// The word of load `i` lies between two witnesses, so in one object with them: C has no pointer
/// from one object to another (ISO C11 6.5.6p8).
fn witnessed(f: &Function, (h, arm): (usize, &BlockData), i: &Inst) -> bool {
    let Term::Br(join) = &arm.term else {
        return false;
    };
    let keys = address_keys(f, &int_consts(f));
    let around = witnesses(f, &keys, (h, join.block.0 as usize));
    let word = keys.get(&i.args[0]);
    word.is_some_and(|(root, at)| {
        let found = around.get(root);
        found.is_some_and(|(lo, hi)| (lo..=hi).contains(&at))
    })
}

// TRLC-LINKS: REQ-TC-179, REQ-TC-300
/// Instructions of `arm` that may run although the branch would not have taken it, and by
/// which rule ([`Spec`]); `None` if some may not.
fn safe(f: &Function, (h, arm): (usize, &BlockData)) -> Option<Spec> {
    let touched = accesses(f, (&f.blocks[h], arm), &f.blocks[h]);
    arm.insts.iter().try_fold(Spec::Head, |need, i| {
        let s = inst_spec(f, (h, arm), (&touched, i))?;
        Some(need.max(s))
    })
}

// TRLC-LINKS: REQ-TC-179, REQ-TC-300
/// The rule under which arm instruction `i` may be speculated, if any: a load of the same
/// address and width as an access of the head (`touched`) needs nothing more (the word is
/// accessed anyway), another single-word load needs [`known_word`] or [`witnessed`].
fn inst_spec(
    f: &Function,
    (h, arm): (usize, &BlockData),
    (touched, i): (&[(AddrKey, Option<Type>)], &Inst),
) -> Option<Spec> {
    if i.flags.vol || wide_operands(f, i) || never_speculated(i.op) {
        return None;
    }
    if i.op != Opcode::Load {
        return Some(Spec::Head);
    }
    i.ty.is_some_and(|t| t.words() == 1).then_some(())?;
    let k = addr_key(f, (&f.blocks[h], arm), i.args[0]);
    if touched.contains(&(k, i.ty)) {
        return Some(Spec::Head);
    }
    (known_word(f, i) || witnessed(f, (h, arm), i)).then_some(Spec::Wide)
}

// TRLC-LINKS: REQ-TC-179
/// A select-able parameter type (the backend's conditional move works on these).
fn selectable(t: Type) -> bool {
    !wide(t)
}

/// A head block under examination: the predecessor lists of the function, the head, and the
/// largest arm considered.
struct Head<'a> {
    preds: &'a [Vec<Block>],
    h: usize,
    limit: usize,
}

// TRLC-LINKS: REQ-TC-179, REQ-TC-300
/// An arm of head `hd.h`: block `b` (reached by `tgt`) only the head reaches, without
/// parameters or branch arguments, of at most `hd.limit` speculation-safe instructions,
/// ending in a plain branch elsewhere; returns that branch and the speculation rule it needs.
fn arm(f: &Function, hd: &Head, tgt: &Target) -> Option<(Target, Spec)> {
    let (b, h) = (tgt.block, hd.h);
    let bd = &f.blocks[b.0 as usize];
    if !(lone_arm(hd.preds, (h, b), (bd, tgt)) && small(bd, hd.limit)) {
        return None;
    }
    let spec = safe(f, (h, bd))?;
    match &bd.term {
        Term::Br(j) if j.block != b && j.block.0 as usize != h => Some((j.clone(), spec)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-179
/// Block `b` is reached only from head `h`, has no parameters and gets no arguments.
fn lone_arm(
    preds: &[Vec<Block>],
    (h, b): (usize, Block),
    (bd, tgt): (&BlockData, &Target),
) -> bool {
    let only_h = b.0 as usize != h && preds[b.0 as usize].len() == 1;
    only_h && bd.params.is_empty() && tgt.args.is_empty()
}

// TRLC-LINKS: REQ-TC-179
/// At most `limit` instructions and no hardware-loop count.
fn small(bd: &BlockData, limit: usize) -> bool {
    bd.insts.len() <= limit && bd.loop_count.is_none()
}

/// A recognised diamond or triangle: the arms whose instructions move into the head, the
/// join, and the join arguments on the true and on the false path.
struct Shape {
    arms: [Option<Block>; 2],
    join: Block,
    ta: Vec<Value>,
    xa: Vec<Value>,
    /// The speculation rule the arms need together.
    spec: Spec,
}

// TRLC-LINKS: REQ-TC-179, REQ-TC-300
/// The diamond or triangle below head `hd.h` (`cbr c, t, x`).
fn shape(f: &Function, hd: &Head) -> Option<Shape> {
    let Term::CondBr(_, t, x) = &f.blocks[hd.h].term else {
        return None;
    };
    if t.block == x.block {
        return None;
    }
    let at = arm(f, hd, t);
    let ax = arm(f, hd, x);
    let s = match (at, ax) {
        (Some((jt, st)), Some((jx, sx))) if jt.block == jx.block => Shape {
            arms: [Some(t.block), Some(x.block)],
            join: jt.block,
            ta: jt.args,
            xa: jx.args,
            spec: st.max(sx),
        },
        (Some((jt, st)), _) if jt.block == x.block => Shape {
            arms: [Some(t.block), None],
            join: x.block,
            ta: jt.args,
            xa: x.args.clone(),
            spec: st,
        },
        (_, Some((jx, sx))) if jx.block == t.block => Shape {
            arms: [None, Some(x.block)],
            join: t.block,
            ta: t.args.clone(),
            xa: jx.args,
            spec: sx,
        },
        _ => return None,
    };
    joins(f, hd.h, &s).then_some(s)
}

// TRLC-LINKS: REQ-TC-179
/// The join of `s` is not head `h`, takes both paths' arguments, and every argument that
/// differs between the paths can be selected.
fn joins(f: &Function, h: usize, s: &Shape) -> bool {
    let jp = &f.blocks[s.join.0 as usize].params;
    let fits = s.join.0 as usize != h && jp.len() == s.ta.len() && jp.len() == s.xa.len();
    fits && s
        .ta
        .iter()
        .zip(&s.xa)
        .all(|(a, b)| a == b || selectable(f.ty(*a)))
}

// TRLC-LINKS: REQ-TC-179
/// Moves the arms into head `h` and branches to the join through selects on `c`.
fn rewrite(f: &mut Function, (h, c): (usize, Value), s: Shape) {
    let mut moved: Vec<Inst> = Vec::new();
    for b in s.arms.into_iter().flatten() {
        let bd = &mut f.blocks[b.0 as usize];
        moved.append(&mut bd.insts);
        bd.term = Term::Open;
        bd.prob = None;
    }
    let mut args = Vec::new();
    for (a, b) in s.ta.iter().zip(&s.xa) {
        if a == b {
            args.push(*a);
            continue;
        }
        let ty = f.ty(*a);
        let r = f.new_value(ty);
        moved.push(Inst {
            result: Some(r),
            ty: Some(ty),
            op: Opcode::Select,
            flags: Flags::default(),
            imm: Imm::None,
            args: vec![c, *a, *b],
        });
        args.push(r);
    }
    let hb = &mut f.blocks[h];
    hb.insts.extend(moved);
    // the `cbr` is gone, and with it its probability (crate::facts)
    hb.prob = None;
    hb.term = Term::Br(Target {
        block: s.join,
        args,
    });
}

// TRLC-LINKS: REQ-TC-300, REQ-TC-612
/// The longest arm of fork `s` at block `h` that is always converted.
fn arm_limit(f: &Function, cyc: &[bool], (h, s): (usize, &Shape)) -> usize {
    if !cyc[h] {
        return ARM_MAX;
    }
    // A second in-loop fork still prevents straight-line pipelining.
    // Don't speculate a long one-sided chain just to remove the first.
    let fork = matches!(&f.blocks[s.join.0 as usize].term, Term::CondBr(_, a, b)
        if cyc[a.block.0 as usize] && cyc[b.block.0 as usize]);
    if fork && s.arms.contains(&None) {
        // A skipped arm no longer than the taken jump cannot save
        // issue cycles, even before pairing loads with arithmetic.
        TAKEN as usize
    } else {
        ARM_MAX_LOOP
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-179, REQ-TC-300, REQ-TC-612
/// `cyc`: blocks on a cycle (unchanged by conversions, which only remove blocks).
fn convert_one(f: &mut Function, cyc: &[bool]) -> bool {
    let preds = f.preds();
    let cold = crate::freq::cold_blocks(f);
    for h in 0..cyc.len() {
        let Term::CondBr(c, ..) = f.blocks[h].term else {
            continue;
        };
        let hd = Head {
            preds: &preds,
            h,
            limit: ARM_CAP,
        };
        let Some(s) = shape(f, &hd) else {
            continue;
        };
        if keeps_cold_event_arm(f, &cold, (h, &s)) {
            continue;
        }
        let always = arm_limit(f, cyc, (h, &s));
        let fits = match s.spec {
            Spec::Head => arm_lens(f, &s).iter().all(|n| *n <= always) || pays(f, &s),
            Spec::Wide => never_slower(f, &s),
        };
        if fits {
            rewrite(f, (h, c), s);
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-612
/// Leaves a hot block's cold event arm unconverted when it performs real work (>= 2
/// instructions) so the common path skips it and `evchain` can fold the guard.
fn keeps_cold_event_arm(f: &Function, cold: &[bool], (h, s): (usize, &Shape)) -> bool {
    if cold[h] {
        return false;
    }
    let cold_arm = |a: Option<Block>| a.is_some_and(|b| cold[b.0 as usize]);
    match (cold_arm(s.arms[0]), cold_arm(s.arms[1])) {
        (true, false) => f.blocks[s.arms[0].unwrap().0 as usize].insts.len() >= 2,
        (false, true) => f.blocks[s.arms[1].unwrap().0 as usize].insts.len() >= 2,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-179
/// Instructions of each arm (0 for the missing arm of a triangle).
fn arm_lens(f: &Function, s: &Shape) -> [usize; 2] {
    s.arms
        .map(|a| a.map_or(0, |b| f.blocks[b.0 as usize].insts.len()))
}

// TRLC-LINKS: REQ-TC-179
/// Cycles of an arm instruction: constants count (outside loops they are not hoisted).
fn arm_cost(i: &Inst) -> u32 {
    crate::sink::cost(i).max(1)
}

// TRLC-LINKS: REQ-TC-179
/// Estimated cycles of the selects and of the branch's two paths: diamond `IF c JUMP T; F;
/// JUMP J; T: ...`, triangle `IF !c JUMP J; arm`.
fn costs(f: &Function, s: &Shape) -> (u32, [u32; 2]) {
    let cyc = |a: Option<Block>| -> u32 {
        a.map_or(0, |b| {
            f.blocks[b.0 as usize].insts.iter().map(arm_cost).sum()
        })
    };
    let (t, x) = (cyc(s.arms[0]), cyc(s.arms[1]));
    let k = s.ta.iter().zip(&s.xa).filter(|(a, b)| a != b).count() as u32;
    // A select costs its conditional move and keeps both operands live (measured: one more
    // live register forced a save/restore call in `__sharc_fpclassifyd`).
    let selects = t + x + 2 * k;
    // An empty arm is a jump straight to the join: a triangle.
    let lens = arm_lens(f, s);
    let paths = if lens[0] > 0 && lens[1] > 0 {
        [TAKEN + t, NOT_TAKEN + x + JUMP]
    } else {
        [TAKEN, NOT_TAKEN + t + x]
    };
    (selects, paths)
}

// TRLC-LINKS: REQ-TC-179
/// The selects cost fewer cycles than the branch, both on average (each arm half the time)
/// and on the slower path. Ties stay branches.
fn pays(f: &Function, s: &Shape) -> bool {
    let (selects, paths) = costs(f, s);
    let worst = paths[0].max(paths[1]);
    2 * selects < paths[0] + paths[1] && selects < worst
}

// TRLC-LINKS: REQ-TC-300
/// The selects take no more cycles than either path of the branch: converting is no slower
/// whichever way the branch would have gone, so it pays without knowing how often each arm
/// runs (an arm that needs [`Spec::Wide`] may be the rare one of a Faust event).
fn never_slower(f: &Function, s: &Shape) -> bool {
    let (selects, paths) = costs(f, s);
    selects <= paths[0].min(paths[1])
}
