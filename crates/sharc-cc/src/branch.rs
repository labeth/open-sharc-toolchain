// ENGMODEL-OWNER-UNIT: FU-TC-CC-FINISH
//! Branch layout on allocated machine IR (docs/perf.md "Branches"): conditional jumps that
//! only skip an unconditional one are inverted, jumps to jumps go straight to the final
//! target, and unconditional jumps that found nothing before them for their delay slots take
//! the first instructions of their target.
//!
//! Costs (PGR 4-16, 4-20, 4-115): a taken jump costs 1 + 3 aborted fetch/decode cycles (1 +
//! 1 with `(DB)`, whose two slot instructions execute on both sides), a not-taken
//! conditional jump 1 (+1 when the previous instruction set the flags). Every rewrite here
//! lowers the cost of each path through the changed jumps or leaves it equal: no execution
//! takes more cycles than before, so no WCET bound rises.

use crate::mir::{Cc, MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-133
/// Whether the branch layout passes run: on unless `SHARC_CC_BRANCH_LAYOUT=0`.
pub fn enabled() -> bool {
    std::env::var_os("SHARC_CC_BRANCH_LAYOUT").is_none_or(|v| v != "0")
}

// TRLC-LINKS: REQ-TC-133
/// Labels and line markers: no code, no cycle.
fn pseudo(mi: &MI) -> bool {
    matches!(mi, MI::Label(_) | MI::Loc(..))
}

// TRLC-LINKS: REQ-TC-133
/// The index of the first instruction at or after `k` that is neither a label nor a line
/// marker, and whether label `l` lies on the way.
fn next_real(insts: &[MI], k: usize, l: u32) -> (usize, bool) {
    let mut hit = false;
    let mut j = k;
    while j < insts.len() && pseudo(&insts[j]) {
        hit |= matches!(insts[j], MI::Label(x) if x == l);
        j += 1;
    }
    (j, hit)
}

// TRLC-LINKS: REQ-TC-133
/// The instruction index each label stands before.
fn label_positions(insts: &[MI]) -> BTreeMap<u32, usize> {
    insts
        .iter()
        .enumerate()
        .filter_map(|(k, mi)| match mi {
            MI::Label(l) => Some((*l, k)),
            _ => None,
        })
        .collect()
}

// ENGMODEL-LINKS: IF-TC-MIR-STAGE, FLOW-TC-COMPILE-PASSES, DO-TC-ALLOCATED-MIR
// TRLC-LINKS: REQ-TC-133
/// The layout clean-ups (after allocation and `peep::run`, before packing and delay-slot
/// filling), repeated until nothing changes:
/// 1. inversion: `IF cc JUMP L1; JUMP L2; L1:` becomes `IF NOT cc JUMP L2; L1:` (the
///    conditions are complementary flag tests, PGR table 4-37, so this is exact also for
///    unordered float compares);
/// 2. threading: a jump to a label whose next instruction is a plain `JUMP M` goes to `M`
///    (never through a hardware-loop end: `LoopEnd` is not skipped);
/// 3. jumps to the next instruction disappear, and so do labels nothing refers to (they
///    split the straight-line runs the packer works on);
/// 4. loop exits move out of line ([`rotate`]).
pub fn layout(mf: &mut MFunc) {
    if !enabled() {
        return;
    }
    layout_core(mf);
}

// TRLC-LINKS: REQ-TC-133
/// Pure core of [`layout`] without the environment toggle.
pub(crate) fn layout_core(mf: &mut MFunc) {
    for _ in 0..8 {
        if !layout_round(mf) {
            break;
        }
    }
    drop_unused_labels(mf);
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-984
/// One round of the rules of [`layout`]; whether any changed something.
fn layout_round(mf: &mut MFunc) -> bool {
    let a = invert(mf);
    let b = thread(mf);
    let c = drop_jumps_to_next(mf);
    let d = !mf.cold_out_of_line && rotate_all(mf);
    let e = orient_diamonds(mf);
    [a, b, c, d, e].contains(&true)
}

// TRLC-LINKS: REQ-TC-133
/// Rule 1 of [`layout`]. Returns whether it changed anything.
pub(crate) fn invert(mf: &mut MFunc) -> bool {
    let mut changed = false;
    let mut k = 0;
    while k + 1 < mf.insts.len() {
        if let Some(new) = inverted(&mf.insts, k) {
            mf.insts[k] = new;
            mf.insts.remove(k + 1);
            changed = true;
        }
        k += 1;
    }
    changed
}

// TRLC-LINKS: REQ-TC-133
/// `IF NOT cc JUMP L2` for `IF cc JUMP L1; JUMP L2; L1:` at `k`.
fn inverted(insts: &[MI], k: usize) -> Option<MI> {
    let (MI::Jump(Some(cc), l1, false), MI::Jump(None, l2, false)) = (&insts[k], &insts[k + 1])
    else {
        return None;
    };
    let (_, hit) = next_real(insts, k + 2, *l1);
    hit.then_some(MI::Jump(Some(cc.invert()), *l2, false))
}

// TRLC-LINKS: REQ-TC-133
/// Builds the dense label table and single-hop array for [`thread`].
fn hop_table(
    insts: &[MI],
    pos: &BTreeMap<u32, usize>,
) -> (Vec<u32>, BTreeMap<u32, usize>, Vec<Option<usize>>) {
    let mut all: BTreeSet<u32> = pos.keys().copied().collect();
    all.extend(pos.keys().filter_map(|&l| hop(insts, pos, l)));
    let labels: Vec<u32> = all.into_iter().collect();
    let idx: BTreeMap<u32, usize> = labels.iter().enumerate().map(|(i, &l)| (l, i)).collect();
    let hops = labels
        .iter()
        .map(|&l| hop(insts, pos, l).and_then(|m| idx.get(&m).copied()))
        .collect();
    (labels, idx, hops)
}

// TRLC-LINKS: REQ-TC-133
/// Rule 2 of [`layout`]: the final target of a chain of plain jumps (cycles stay put).
pub(crate) fn thread(mf: &mut MFunc) -> bool {
    let pos = label_positions(&mf.insts);
    let (labels, idx, hops) = hop_table(&mf.insts, &pos);
    let mut seen = vec![false; labels.len()];
    let mut changed = false;
    for mi in &mut mf.insts {
        let MI::Jump(_, l, false) = mi else { continue };
        let Some(&start) = idx.get(l) else { continue };
        seen.fill(false);
        let t = labels[resolve_hop_chain(&hops, start, &mut seen)];
        if t != *l {
            *l = t;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-133
/// The target of the plain jump label `l` stands before, if it does.
fn hop(insts: &[MI], pos: &BTreeMap<u32, usize>, l: u32) -> Option<u32> {
    let (j, _) = next_real(insts, *pos.get(&l)?, u32::MAX);
    match insts.get(j) {
        Some(MI::Jump(None, m, false)) if *m != l => Some(*m),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-133
/// Rule 3 of [`layout`]: a jump (conditional or not, without delay slots) whose target is
/// the next instruction does nothing.
pub(crate) fn drop_jumps_to_next(mf: &mut MFunc) -> bool {
    let before = mf.insts.len();
    let mut k = 0;
    while k < mf.insts.len() {
        if jumps_to_next(&mf.insts, k) {
            mf.insts.remove(k);
        } else {
            k += 1;
        }
    }
    mf.insts.len() != before
}

// TRLC-LINKS: REQ-TC-133
/// Whether the instruction at `k` is a jump to the next instruction.
fn jumps_to_next(insts: &[MI], k: usize) -> bool {
    matches!(insts[k], MI::Jump(_, l, false) if next_real(insts, k + 1, l).1)
}

// TRLC-LINKS: REQ-TC-133
/// Rule 5 of [`layout`]: inside a hardware DO loop, an imbalanced straight-line diamond
/// `IF cc JUMP L_long; <short>; JUMP L_join; L_long: <long>; L_join:` with `long` much
/// larger than `short` (`len(long) >= len(short) + 6`, `len(short) <= 10`) is flipped so
/// `long` is the fall-through arm. Strictly reduces worst-case cycles (`L + 4 -> L + 2`)
/// while eliminating a taken conditional branch on the larger arm.
fn orient_diamonds(mf: &mut MFunc) -> bool {
    let mut changed = false;
    for _ in 0..16 {
        let Some((k, cc, j, p_long, p_join, l_join)) = find_diamond(&mf.insts) else {
            break;
        };
        let l_short = mf.new_label();
        let short_arm: Vec<MI> = mf.insts[k + 1..j].to_vec();
        let long_arm: Vec<MI> = mf.insts[p_long + 1..p_join].to_vec();
        let mut repl = Vec::with_capacity(long_arm.len() + short_arm.len() + 3);
        repl.push(MI::Jump(Some(cc.invert()), l_short, false));
        repl.extend(long_arm);
        repl.push(MI::Jump(None, l_join, false));
        repl.push(MI::Label(l_short));
        repl.extend(short_arm);
        mf.insts.splice(k..p_join, repl);
        changed = true;
    }
    changed
}

// TRLC-LINKS: REQ-TC-133
fn find_diamond(insts: &[MI]) -> Option<(usize, Cc, usize, usize, usize, u32)> {
    let pos = label_positions(insts);
    let depth = do_depth(insts);
    let refs = label_ref_counts(insts);
    insts
        .iter()
        .enumerate()
        .find_map(|(k, _)| diamond_at(insts, k, (&pos, &depth, &refs)))
}

// TRLC-LINKS: REQ-TC-133
fn label_ref_counts(insts: &[MI]) -> BTreeMap<u32, usize> {
    let mut refs: BTreeMap<u32, usize> = BTreeMap::new();
    for mi in insts {
        if let MI::Jump(_, l, _) | MI::Do(_, l) | MI::LoopEnd(l) = mi {
            *refs.entry(*l).or_default() += 1;
        }
    }
    refs
}

// TRLC-LINKS: REQ-TC-133
fn diamond_at(
    insts: &[MI],
    k: usize,
    (pos, depth, refs): (&BTreeMap<u32, usize>, &[i32], &BTreeMap<u32, usize>),
) -> Option<(usize, Cc, usize, usize, usize, u32)> {
    let MI::Jump(Some(cc), l_long, false) = insts[k] else {
        return None;
    };
    let ok = depth[k] > 0 && refs.get(&l_long) == Some(&1);
    let &p_long = ok.then(|| pos.get(&l_long)).flatten()?;
    let (j, p_join, l_join) = diamond_join(insts, (k, p_long), pos)?;
    diamond_imbalanced(&insts[k + 1..j], &insts[p_long + 1..p_join])
        .then_some((k, cc, j, p_long, p_join, l_join))
}

// TRLC-LINKS: REQ-TC-133
fn diamond_join(
    insts: &[MI],
    (k, p_long): (usize, usize),
    pos: &BTreeMap<u32, usize>,
) -> Option<(usize, usize, u32)> {
    if p_long <= k + 2 {
        return None;
    }
    let j = p_long - 1;
    let MI::Jump(None, l_join, false) = insts[j] else {
        return None;
    };
    let &p_join = pos.get(&l_join)?;
    (p_join > p_long + 1).then_some((j, p_join, l_join))
}

// TRLC-LINKS: REQ-TC-133
fn diamond_imbalanced(short_arm: &[MI], long_arm: &[MI]) -> bool {
    let s_len = real_len(short_arm);
    let sized = (1..=10).contains(&s_len) && real_len(long_arm) >= s_len + 6;
    sized && is_plain_arm(short_arm) && is_plain_arm(long_arm)
}

// TRLC-LINKS: REQ-TC-133
fn real_len(slice: &[MI]) -> usize {
    slice.iter().filter(|m| !pseudo(m)).count()
}

// TRLC-LINKS: REQ-TC-133
fn is_plain_arm(slice: &[MI]) -> bool {
    slice.iter().all(|m| {
        !matches!(
            m,
            MI::Label(_)
                | MI::Jump(..)
                | MI::JumpInd(..)
                | MI::Do(..)
                | MI::LoopEnd(_)
                | MI::Ret
                | MI::Rti
                | MI::RestoreRet(_)
        )
    })
}

// TRLC-LINKS: REQ-TC-133
/// [`rotate`] until nothing is left to move (at most 64 loops).
fn rotate_all(mf: &mut MFunc) -> bool {
    let mut any = false;
    for _ in 0..64 {
        if !rotate(mf) {
            break;
        }
        any = true;
    }
    any
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-429
/// Rule 4 of [`layout`], loops: `L: ...; IF cc JUMP B; X; B: ...; JUMP L` where `X` leaves
/// the loop for good (it ends with a return or a jump to a label outside `L..` the last jump
/// back to `L`) becomes `IF NOT cc JUMP LX; B: ...` with `LX: X` moved to the end of the
/// function. The body is entered by falling through once per iteration; the exit takes the
/// jump once per loop. Only outside hardware loops (`X` must not leave a DO range; whole
/// hardware loops inside `X` move with it).
pub(crate) fn rotate(mf: &mut MFunc) -> bool {
    // The moved code goes after the last instruction, which must not fall through.
    if leaves(&mf.insts).is_none() {
        return false;
    }
    let Some((k, cc, pb)) = rotation(&mf.insts) else {
        return false;
    };
    let lx = mf.new_label();
    let moved: Vec<MI> = mf.insts.drain(k + 1..pb).collect();
    mf.insts[k] = MI::Jump(Some(cc.invert()), lx, false);
    mf.insts.push(MI::Label(lx));
    mf.insts.extend(moved);
    true
}

// TRLC-LINKS: REQ-TC-133
/// The DO nesting depth before each instruction.
fn do_depth(insts: &[MI]) -> Vec<i32> {
    let mut depth = Vec::with_capacity(insts.len());
    let mut d = 0i32;
    for mi in insts {
        depth.push(d);
        d += i32::from(matches!(mi, MI::Do(..))) - i32::from(matches!(mi, MI::LoopEnd(_)));
    }
    depth
}

// TRLC-LINKS: REQ-TC-133
/// Loops: label position -> the last backward jump to it.
fn back_jumps(insts: &[MI], pos: &BTreeMap<u32, usize>) -> BTreeMap<usize, usize> {
    let mut back = BTreeMap::new();
    for (k, mi) in insts.iter().enumerate() {
        let target = match mi {
            MI::Jump(_, l, _) => pos.get(l).filter(|p| **p < k),
            _ => None,
        };
        if let Some(p) = target {
            back.insert(*p, k);
        }
    }
    back
}

/// What [`rotation`] looks at: the label positions, the DO depths and the loops.
struct Shape {
    pos: BTreeMap<u32, usize>,
    depth: Vec<i32>,
    back: BTreeMap<usize, usize>,
}

// TRLC-LINKS: REQ-TC-133
/// The first loop exit [`rotate`] moves: the conditional jump's index, its condition and the
/// index of its target label.
fn rotation(insts: &[MI]) -> Option<(usize, Cc, usize)> {
    let pos = label_positions(insts);
    let shape = Shape {
        depth: do_depth(insts),
        back: back_jumps(insts, &pos),
        pos,
    };
    insts
        .iter()
        .enumerate()
        .find_map(|(k, mi)| rotation_at(insts, &shape, (k, mi)))
}

// TRLC-LINKS: REQ-TC-133
/// [`rotation`] for the instruction `mi` at `k`.
fn rotation_at(insts: &[MI], shape: &Shape, (k, mi): (usize, &MI)) -> Option<(usize, Cc, usize)> {
    let MI::Jump(Some(cc), b, false) = *mi else {
        return None;
    };
    let pb = *shape.pos.get(&b)?;
    if pb <= k + 1 || shape.depth[k] != 0 {
        return None;
    }
    // The loops around k that B is inside of: (head, last back jump).
    let around: Vec<(usize, usize)> = shape
        .back
        .iter()
        .filter(|(h, j)| **h <= k && **j > pb)
        .map(|(h, j)| (*h, *j))
        .collect();
    let ok = !around.is_empty() && exit_run(insts, (k, pb), (&shape.pos, &around));
    ok.then_some((k, cc, pb))
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-429
/// Whether `insts[k + 1..pb]` is a loop exit [`rotate`] may move: only whole hardware loops
/// ([`whole_loops`]), and ending in a return or a jump to a label outside every loop of
/// `around`. Jumps from elsewhere into it (the exit shared by a versioned loop's copies)
/// still reach their labels where it moves, and cost what they did.
fn exit_run(
    insts: &[MI],
    (k, pb): (usize, usize),
    (pos, around): (&BTreeMap<u32, usize>, &[(usize, usize)]),
) -> bool {
    let x = &insts[k + 1..pb];
    if !whole_loops(x) {
        return false;
    }
    match leaves(x) {
        None => false,
        Some(None) => true,
        Some(Some(t)) => pos.get(&t).is_none_or(|p| outside(*p, around)),
    }
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-429
/// Whether every hardware loop of `x` lies wholly inside it: each loop end follows its own
/// DO there (a function's exit path with history shifts after an outer loop moves with
/// them; the loops keep their bodies, so their DO ranges stay exact).
fn whole_loops(x: &[MI]) -> bool {
    let evs: Vec<Option<(bool, u32)>> = x
        .iter()
        .map(|m| match m {
            MI::Do(_, l) => Some((true, *l)),
            MI::LoopEnd(l) => Some((false, *l)),
            _ => None,
        })
        .collect();
    whole_loop_events(&evs)
}

// TRLC-LINKS: REQ-TC-133
/// Pure cycle-stopping hop resolution of [`thread`] over a fixed jump table: follows
/// `next_hop[t]` until `None` or a repeated node, using caller-provided `seen` scratch.
pub(crate) fn resolve_hop_chain(
    next_hop: &[Option<usize>],
    start: usize,
    seen: &mut [bool],
) -> usize {
    let mut t = start;
    seen[start] = true;
    for _ in 0..next_hop.len() {
        let Some(m) = next_hop[t] else { break };
        if m == t || seen[m] {
            break;
        }
        seen[m] = true;
        t = m;
    }
    t
}

// TRLC-LINKS: REQ-TC-133
/// Trailing free delay-slot count of a jump (`2` for a plain jump, or the number of trailing
/// NOPs in the two delay slots of a `(DB)` jump).
pub(crate) fn count_free_slots(db: bool, slot0_nop: bool, slot1_nop: bool) -> usize {
    if !db {
        return 2;
    }
    match (slot0_nop, slot1_nop) {
        (true, true) => 2,
        (false, true) => 1,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-133
/// Whether a hardware-loop event sequence (`Some((true, id))` = `DO`, `Some((false, id))` =
/// `LoopEnd`, `None` = other) has every loop wholly balanced inside it (SHARC supports up to
/// 6 nested hardware loops, PGR 4-32).
pub(crate) fn whole_loop_events(events: &[Option<(bool, u32)>]) -> bool {
    let mut open = [0u32; 8];
    let mut sp = 0usize;
    for ev in events {
        match *ev {
            Some((true, _)) if sp >= open.len() => return false,
            Some((true, l)) => {
                open[sp] = l;
                sp += 1;
            }
            Some((false, l)) if sp > 0 && open[sp - 1] == l => sp -= 1,
            Some((false, _)) => return false,
            None => {}
        }
    }
    sp == 0
}

// TRLC-LINKS: REQ-TC-133
/// Whether position `p` lies outside every loop `(head, last back jump)` of `around`.
pub(crate) fn outside(p: usize, around: &[(usize, usize)]) -> bool {
    around.iter().all(|(h, j)| p < *h || p > *j)
}

// TRLC-LINKS: REQ-TC-133
/// How a run of instructions ends if it never falls through: `Some(None)` for a return,
/// `Some(Some(l))` for a plain jump to `l`; `None` if it may fall through.
fn leaves(x: &[MI]) -> Option<Option<u32>> {
    let k = x.iter().rposition(|m| !matches!(m, MI::Loc(..)))?;
    match &x[k] {
        MI::Jump(None, l, false) => Some(Some(*l)),
        MI::Ret | MI::Rti | MI::RestoreRet(_) => Some(None),
        // The return sequence after the frame pass: `JUMP (M14, I12) (DB); slot; slot`
        // (not an indirect call, `JUMP (M13, Ix) (DB)`, which comes back).
        _ if k >= 2 && matches!(x[k - 2], MI::JumpInd(Reg::M(14), Reg::I(12), true)) => Some(None),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-496
/// Labels no jump, DO or loop end names, and that mark no guard's fallback.
fn drop_unused_labels(mf: &mut MFunc) {
    let used: BTreeSet<u32> = mf
        .insts
        .iter()
        .filter_map(|mi| match mi {
            MI::Jump(_, l, _) | MI::Do(_, l) | MI::LoopEnd(l) => Some(*l),
            _ => None,
        })
        .chain(crate::wcet::fallback_labels(mf))
        .collect();
    mf.insts
        .retain(|mi| !matches!(mi, MI::Label(l) if !used.contains(l)));
}

// TRLC-LINKS: REQ-TC-133
/// Delay slots from the target (after `peep::fill_delay_slots`, before `finish_loops`): an
/// unconditional jump whose slots hold NOPs (or that has none) takes copies of the
/// instructions its target starts with and jumps past them (`JUMP L; ... L: a; b;` becomes
/// `JUMP L2 (DB); a; b; ... L: a; b; L2:`). Taken, it then costs 2 cycles instead of 4 for
/// the same work (PGR 4-20). The copies must be allowed in a delay slot (no control flow,
/// mode or stack change; `peep::slot_ok`), and the new target must not be the end of a DO
/// body (a label there would cost the loop a NOP, `peep::finish_loops`). Not at `-Os` (the
/// copies are extra words).
pub fn fill_from_target(mf: &mut MFunc) {
    if !enabled() || mf.opt_size {
        return;
    }
    fill_from_target_core(mf);
}

// TRLC-LINKS: REQ-TC-133
/// Pure core of [`fill_from_target`] without the environment toggle.
pub(crate) fn fill_from_target_core(mf: &mut MFunc) {
    let mut k = 0;
    while k < mf.insts.len() {
        k = fill_one(mf, k);
    }
    inline_return_jumps(mf);
}

/// Most plain instructions (register restores) a copied return tail may start with.
const RETURN_PREFIX: usize = 4;

// TRLC-LINKS: REQ-TC-133
/// Returns the delayed return sequence at label `l` (up to [`RETURN_PREFIX`] plain
/// instructions such as register restores, then `JUMP (M14, I12) (DB); r0; r1`) when it starts
/// directly at `l` without intervening labels, loop ends or other control flow.
fn return_tail_at(insts: &[MI], pos: &BTreeMap<u32, usize>, l: u32) -> Option<Vec<MI>> {
    let p = *pos.get(&l)?;
    let (start, _) = next_real(insts, p, u32::MAX);
    let ret = (start..=start + RETURN_PREFIX).find(|&j| {
        matches!(
            insts.get(j),
            Some(MI::JumpInd(Reg::M(14), Reg::I(12), true))
        )
    })?;
    let tail = insts.get(start..ret + 3)?;
    let plain = |m: &MI| {
        !matches!(
            m,
            MI::Label(_)
                | MI::LoopEnd(_)
                | MI::Do(..)
                | MI::Jump(..)
                | MI::JumpInd(..)
                | MI::Call(..)
                | MI::CallInd(..)
                | MI::Ret
                | MI::Rti
        )
    };
    let prefix_ok = tail[..ret - start].iter().all(plain);
    let slots_ok = tail[ret - start + 1..]
        .iter()
        .all(|m| !matches!(m, MI::Label(_) | MI::LoopEnd(_)));
    (prefix_ok && slots_ok).then(|| tail.to_vec())
}

// TRLC-LINKS: REQ-TC-133
/// Replaces unconditional jumps targeting a delayed return tail (`JUMP L (DB); s0; s1` ->
/// `s0; s1; JUMP (M14, I12) (DB); r0; r1`) so the return executes without an extra branch
/// and `frame::hoist_return_address` can separate `I12 = DM(-1, I6)` from `JUMP (M14, I12)`.
fn inline_return_jumps(mf: &mut MFunc) {
    let mut pos = label_positions(&mf.insts);
    let mut changed = false;
    let mut k = 0;
    while k < mf.insts.len() {
        let MI::Jump(None, l, db) = mf.insts[k] else {
            k += 1;
            continue;
        };
        let Some(tail) = return_tail_at(&mf.insts, &pos, l) else {
            k += 1;
            continue;
        };
        let end = if db { k + 3 } else { k + 1 };
        if end > mf.insts.len()
            || mf
                .insts
                .get(end)
                .is_some_and(|m| matches!(m, MI::LoopEnd(_)))
        {
            k += 1;
            continue;
        }
        let mut repl: Vec<MI> = if db {
            mf.insts[k + 1..k + 3]
                .iter()
                .filter(|m| !matches!(m, MI::Nop))
                .cloned()
                .collect()
        } else {
            Vec::new()
        };
        repl.extend(tail);
        let step = repl.len();
        mf.insts.splice(k..end, repl);
        pos = label_positions(&mf.insts);
        changed = true;
        k += step;
    }
    if changed {
        drop_unused_labels(mf);
    }
}

// TRLC-LINKS: REQ-TC-133
/// The free delay slots of an unconditional jump at `k`: both for a plain jump, the
/// trailing NOPs of a delayed one; with the target label and whether it is delayed.
fn free_slots(insts: &[MI], k: usize) -> Option<(u32, bool, usize)> {
    let MI::Jump(None, l, db) = insts[k] else {
        return None;
    };
    if !db {
        return Some((l, db, count_free_slots(false, false, false)));
    }
    let s = insts.get(k + 1..k + 3)?;
    let free = count_free_slots(true, matches!(s[0], MI::Nop), matches!(s[1], MI::Nop));
    (free > 0).then_some((l, db, free))
}

// TRLC-LINKS: REQ-TC-133
/// [`fill_from_target`] for the instruction at `k`; the index to continue at.
fn fill_one(mf: &mut MFunc, k: usize) -> usize {
    let Some((l, db, free)) = free_slots(&mf.insts, k) else {
        return k + 1;
    };
    let Some((copies, new, insert_at)) = target_prefix(mf, l, free) else {
        return k + 1;
    };
    if db {
        let filled = 2 - free;
        for (j, c) in copies.into_iter().enumerate() {
            mf.insts[k + 1 + filled + j] = c;
        }
    } else {
        let mut slots = copies;
        slots.resize(2, MI::Nop);
        mf.insts.splice(k + 1..k + 1, slots);
    }
    mf.insts[k] = MI::Jump(None, new, true);
    let Some(at) = insert_at else {
        return k + 3;
    };
    // Positions after the jump moved by the two new slots of a plain jump.
    let at = if !db && at > k { at + 2 } else { at };
    mf.insts.insert(at, MI::Label(new));
    if at <= k {
        k + 4
    } else {
        k + 3
    }
}

// TRLC-LINKS: REQ-TC-133
/// Up to `max` instructions at label `l` that may sit in a delay slot, and the label after
/// them: an existing one, or a new one to insert at the returned index. `None` if there is
/// none or the new label would close a DO body.
fn target_prefix(mf: &mut MFunc, l: u32, max: usize) -> Option<(Vec<MI>, u32, Option<usize>)> {
    let p = *label_positions(&mf.insts).get(&l)?;
    // Past the labels at the target, then the copied instructions (no label between them,
    // so nothing else jumps into the middle of the copied run).
    let (start, _) = next_real(&mf.insts, p, u32::MAX);
    let (copies, j) = slot_copies(&mf.insts, start, max);
    if copies.is_empty() {
        return None;
    }
    // The new target: an existing label right here, or a new one, unless the next
    // instruction is a DO body end.
    let q = j + mf.insts[j..]
        .iter()
        .take_while(|m| matches!(m, MI::Loc(..)))
        .count();
    match mf.insts.get(q) {
        Some(MI::Label(x)) => Some((copies, *x, None)),
        Some(MI::LoopEnd(_)) | None => None,
        Some(_) => Some((copies, mf.new_label(), Some(j))),
    }
}

// TRLC-LINKS: REQ-TC-133
/// Up to `max` delay-slot instructions from `start` on (skipping line markers), and the
/// index after them.
fn slot_copies(insts: &[MI], start: usize, max: usize) -> (Vec<MI>, usize) {
    let mut copies = Vec::new();
    let mut j = start;
    while j < insts.len() && copies.len() < max {
        let mi = &insts[j];
        let marker = matches!(mi, MI::Loc(..));
        if !marker && !crate::peep::slot_ok(mi, false) {
            break;
        }
        if !marker {
            copies.push(mi.clone());
        }
        j += 1;
    }
    (copies, j)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Comp, Op1};

    fn f(insts: Vec<MI>) -> MFunc {
        MFunc {
            name: "t".into(),
            insts,
            next_label: 100,
            ..Default::default()
        }
    }
    fn inc(r: u8) -> MI {
        MI::Comp(None, Comp::Op1(Op1::Inc, Reg::R(r), Reg::R(r)))
    }

    // TRLC-LINKS: REQ-TC-133
    #[test]
    fn inverts_a_jump_over_a_jump() {
        let mut m = f(vec![
            inc(0),
            MI::Jump(Some(Cc::Lt), 1, false),
            MI::Jump(None, 2, false),
            MI::Label(1),
            inc(1),
            MI::Label(2),
            MI::Ret,
        ]);
        layout(&mut m);
        assert_eq!(
            m.insts,
            vec![
                inc(0),
                MI::Jump(Some(Cc::Ge), 2, false),
                inc(1),
                MI::Label(2),
                MI::Ret,
            ]
        );
    }

    // TRLC-LINKS: REQ-TC-133
    #[test]
    fn threads_jump_chains_but_not_through_a_loop_end() {
        let mut m = f(vec![
            MI::Jump(Some(Cc::Eq), 1, false),
            inc(0),
            MI::Jump(None, 3, false),
            MI::Label(1),
            MI::Jump(None, 2, false),
            MI::Label(3),
            MI::LoopEnd(9),
            MI::Jump(None, 2, false),
            MI::Label(2),
            MI::Ret,
        ]);
        layout(&mut m);
        assert_eq!(m.insts[0], MI::Jump(Some(Cc::Eq), 2, false));
        assert_eq!(m.insts[2], MI::Jump(None, 3, false));
    }

    // TRLC-LINKS: REQ-TC-133
    #[test]
    fn fills_slots_from_the_target() {
        let mut m = f(vec![
            MI::Jump(None, 1, false),
            MI::Label(5),
            inc(3),
            MI::Label(1),
            inc(0),
            inc(1),
            inc(2),
            MI::Ret,
        ]);
        fill_from_target(&mut m);
        assert_eq!(
            m.insts,
            vec![
                MI::Jump(None, 101, true),
                inc(0),
                inc(1),
                MI::Label(5),
                inc(3),
                MI::Label(1),
                inc(0),
                inc(1),
                MI::Label(101),
                inc(2),
                MI::Ret,
            ]
        );
    }

    // TRLC-LINKS: REQ-TC-133
    #[test]
    fn fills_a_nop_slot_and_stops_at_labels_and_loop_ends() {
        let mut m = f(vec![
            MI::Jump(None, 1, true),
            inc(4),
            MI::Nop,
            MI::Label(1),
            inc(0),
            MI::Label(2),
            inc(1),
            MI::Jump(None, 3, false),
            MI::Label(3),
            inc(5),
            MI::LoopEnd(7),
            MI::Ret,
        ]);
        fill_from_target(&mut m);
        assert_eq!(m.insts[0], MI::Jump(None, 2, true));
        assert_eq!(m.insts[1..3], [inc(4), inc(0)]);
        // The second jump's target is a DO body end: unchanged.
        assert!(m.insts.contains(&MI::Jump(None, 3, false)));
    }

    // TRLC-LINKS: REQ-TC-133
    #[test]
    fn inlines_jump_to_delayed_return_tail() {
        let mut m = f(vec![
            MI::Jump(None, 1, true),
            inc(4),
            MI::Nop,
            MI::Label(1),
            inc(0),
            MI::JumpInd(Reg::M(14), Reg::I(12), true),
            MI::Nop,
            MI::Rframe,
        ]);
        fill_from_target(&mut m);
        assert_eq!(
            m.insts[..5],
            [
                inc(4),
                inc(0),
                MI::JumpInd(Reg::M(14), Reg::I(12), true),
                MI::Nop,
                MI::Rframe,
            ]
        );
    }
    // TRLC-LINKS: REQ-TC-133
    #[test]
    fn rotates_a_loop_exit_out_of_line() {
        // L1: inc0; IF LT JUMP 2; inc1; JUMP 9; L2: inc2; JUMP 1; L9: RET
        let mut m = f(vec![
            MI::Label(1),
            inc(0),
            MI::Jump(Some(Cc::Lt), 2, false),
            inc(1),
            MI::Jump(None, 9, false),
            MI::Label(2),
            inc(2),
            MI::Jump(None, 1, false),
            MI::Label(9),
            MI::Ret,
        ]);
        layout(&mut m);
        assert_eq!(
            m.insts,
            vec![
                MI::Label(1),
                inc(0),
                MI::Jump(Some(Cc::Ge), 101, false),
                inc(2),
                MI::Jump(None, 1, false),
                MI::Label(9),
                MI::Ret,
                MI::Label(101),
                inc(1),
                MI::Jump(None, 9, false),
            ]
        );
    }

    // TRLC-LINKS: REQ-TC-429
    #[test]
    fn rotates_an_exit_with_a_hardware_loop_that_others_enter() {
        // L1: inc0; IF LT JUMP 2; L5: DO 6 (inc1); JUMP 9; L2: inc2; JUMP 1;
        // L3: inc3; JUMP 5; L9: RET -- the exit holds a DO loop and L3 also jumps into it.
        let exit = vec![
            MI::Label(5),
            MI::Do(Reg::R(4), 6),
            inc(1),
            MI::LoopEnd(6),
            MI::Jump(None, 9, false),
        ];
        let mut insts = vec![MI::Label(1), inc(0), MI::Jump(Some(Cc::Lt), 2, false)];
        insts.extend(exit.clone());
        insts.extend([
            MI::Label(2),
            inc(2),
            MI::Jump(None, 1, false),
            MI::Label(3),
            inc(3),
            MI::Jump(None, 5, false),
            MI::Label(9),
            MI::Ret,
        ]);
        let mut m = f(insts);
        layout(&mut m);
        let MI::Jump(Some(Cc::Ge), lx, false) = m.insts[2] else {
            panic!("{:?}", m.insts);
        };
        assert_eq!(m.insts[3..5], [inc(2), MI::Jump(None, 1, false)]);
        let k = m.insts.iter().position(|x| *x == MI::Label(lx)).unwrap();
        assert_eq!(m.insts[k + 1..], exit[..]);
    }

    // TRLC-LINKS: REQ-TC-429
    #[test]
    fn keeps_an_exit_that_ends_inside_a_hardware_loop() {
        // The exit run would hold the end of a DO loop it does not start.
        assert!(!whole_loops(&[inc(1), MI::LoopEnd(6)]));
        assert!(!whole_loops(&[MI::Do(Reg::R(4), 6), inc(1)]));
        assert!(whole_loops(&[MI::Do(Reg::R(4), 6), inc(1), MI::LoopEnd(6)]));
    }
}
