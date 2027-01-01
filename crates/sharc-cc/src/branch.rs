// ENGMODEL-OWNER-UNIT: FU-TC-CC-FINISH
//! Branch layout on allocated machine IR (docs/perf.md "Branches"): conditional jumps that
//! only skip an unconditional one are inverted, jumps to jumps go straight to the final
//! target, and unconditional jumps that found nothing before them for their delay slots take
//! the first instructions of their target.
//!
//! Costs (PGR 4-16, 4-20, 4-115): a taken jump costs 1 + 3 aborted fetch/decode cycles (1 +
//! 1 with `(DB)`, whose two slot instructions execute on both sides), a not-taken
//! conditional jump 1 (+1 when the previous instruction set the flags). Layout of
//! asymmetric branches can trade time on one arm for time on the other. Trace versioning
//! trades code space and a one-time fallback cost for cheaper loop iterations.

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

// TRLC-LINKS: REQ-TC-133
/// Move entry constants used only on a branch past an early return into
/// that branch. Its label must have no other incoming edge. Limit this to
/// the first branch so no load can be a delay slot or inside a DO loop.
pub(crate) fn sink_entry_constants(mf: &mut MFunc) {
    let ins = &mut mf.insts;
    let Some(j) = ins
        .iter()
        .position(|m| m.is_branch() || matches!(m, MI::Do(..) | MI::SimdOn(..)))
    else {
        return;
    };
    let MI::Jump(Some(_), l, true) = ins[j] else {
        return;
    };
    let Some(t) = ins.iter().position(|m| *m == MI::Label(l)) else {
        return;
    };
    if t <= j + 3 || leaves(&ins[..t]) != Some(None) || label_ref_counts(ins).get(&l) != Some(&1) {
        return;
    }
    if !ins[j + 1..j + 3]
        .iter()
        .all(|m| matches!(m, MI::Li(Reg::I(_), _)))
    {
        return;
    }
    let mut branch = j;
    let mut target = t;
    for k in (j.saturating_sub(8)..j).rev() {
        let MI::Li(r @ Reg::R(_), _) = ins[k] else {
            break;
        };
        if !ins[k + 1..branch]
            .iter()
            .all(|m| matches!(m,MI::Li(s,_) if *s!=r))
        {
            break;
        }
        let overwritten = ins[branch + 3..target]
            .iter()
            .take_while(|m| crate::dagdist::simple(m))
            .find(|m| {
                let (d, u) = m.defs_uses();
                d.contains(&r) || u.contains(&r)
            })
            .is_some_and(|m| !m.defs_uses().1.contains(&r));
        if overwritten {
            let li = ins.remove(k);
            ins.insert(target, li);
            branch -= 1;
            target -= 1;
        }
    }
}

// TRLC-LINKS: REQ-TC-133
/// Both arms of a split transfer often set up the same two pointers and
/// stride. Move the first copy into the flag latency and the other two
/// into unconditional delay slots. Keep other entries to the target intact.
pub(crate) fn share_dag_setup(mf: &mut MFunc) {
    let ins = &mf.insts;
    let pos = label_positions(ins);
    let depth = do_depth(ins);
    for (k, mi) in ins.iter().enumerate() {
        let MI::Jump(Some(cc), label, false) = mi else {
            continue;
        };
        let Some(&t) = pos.get(label) else { continue };
        // Inside a hardware loop the two paths can share just
        // one cursor. A data-register copy on either arm is independent
        // of the index registers. Keep the jump out of delayed mode.
        if depth[k] > 0
            && depth[k] == depth[t]
            && t > k + 5
            && matches!(ins[t - 3], MI::Jump(None, _, true))
            && label_ref_counts(ins).get(label) == Some(&1)
        {
            let cursor = |i: usize| {
                let skip = matches!(ins.get(i), Some(MI::Mov(None, Reg::R(_), Reg::R(_))));
                let j = i + usize::from(skip);
                matches!(
                    ins.get(j),
                    Some(MI::Mov(None, Reg::I(0..=5 | 8..=15), Reg::I(_)))
                )
                .then_some(j)
            };
            if let (Some(a), Some(b)) = (cursor(k + 1), cursor(t + 1)) {
                if ins[a] == ins[b] {
                    mf.insts.remove(b);
                    mf.insts[k..=a].rotate_right(1);
                    return;
                }
            }
        }
        if t <= k + 3 || depth[k] != 0 || depth[t] != 0 || t + 4 >= ins.len() {
            continue;
        }
        let copies = &ins[k + 1..k + 4];
        if copies != &ins[t + 1..t + 4]
            || !copies.iter().all(|m| {
                matches!(
                    m,
                    MI::Mov(None, Reg::I(0..=5 | 8..=15) | Reg::M(_), Reg::I(_) | Reg::R(_))
                )
            })
        {
            continue;
        }
        if label_ref_counts(ins).get(label) != Some(&1)
            || !matches!(ins[t - 3], MI::Jump(None, _, true))
        {
            continue;
        }
        let jump = MI::Jump(Some(*cc), *label, true);
        mf.insts.drain(t + 1..t + 4);
        mf.insts.swap(k, k + 1);
        mf.insts[k + 1] = jump;
        return;
    }
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-1280
/// Version the straight-line prefix of a counted loop with a guarded SIMD
/// copy and a call on the other arm. Keep the original loop for all rows
/// after the first failed guard. Never speculate a load across a row.
pub(crate) fn copy_prefix(mf: &mut MFunc) {
    if !mf
        .insts
        .iter()
        .any(|m| matches!(m, MI::SimdOn(v, 0) if v.is_empty()))
        || leaves(&mf.insts).is_none()
    {
        return;
    }
    let pos = label_positions(&mf.insts);
    let depth = do_depth(&mf.insts);
    for entry in 0..mf.insts.len() {
        let MI::Jump(Some(Cc::Lt), l, _) = mf.insts[entry] else {
            continue;
        };
        let Some(&h) = pos.get(&l) else { continue };
        if entry < h
            && depth[entry] == 0
            && depth[h] == 0
            && copy_trace(mf, &pos, entry, h).is_some()
        {
            break;
        }
    }
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-1280
fn copy_trace(mf: &mut MFunc, pos: &BTreeMap<u32, usize>, entry: usize, h: usize) -> Option<()> {
    use crate::mir::{Addr, Comp, Imm, Op1, Op2};
    use crate::modefill::FILLED;
    let ins = &mf.insts;
    // Scheduling may put the initial DAG copies before the bound, after
    // the comparison, or in the two always-executed branch slots.
    let db = matches!(ins[entry], MI::Jump(_, _, true));
    let dag_copy = |m: &MI| matches!(m, MI::Mov(None, Reg::I(_), Reg::I(_)));
    if db && !ins.get(entry + 1..entry + 3)?.iter().all(dag_copy) {
        return None;
    }
    let mut setup = ins[..entry].iter().rev().take(12).filter(|m| !dag_copy(m));
    let (MI::Multi(check), MI::Li(limit, Imm::Num(n)), MI::Li(i, Imm::Num(0))) =
        (setup.next()?, setup.next()?, setup.next()?)
    else {
        return None;
    };
    if *n < 16
        || *n > i32::MAX as u32
        || !n.is_multiple_of(2)
        || !mf.circ.is_empty()
        || i == limit
        || !matches!(&check[..], [MI::St(_,_,Addr::Off(..)), MI::Comp(None,Comp::Comp(x,y))] if (x,y)==(i,limit))
    {
        return None;
    }
    let [MI::Label(head), MI::Ld(ptr, pm, Addr::Off(table, 0)), MI::Ld(flag, sm, Addr::Off(state, 0)), test, MI::Jump(Some(Cc::Eq), copy, false)] =
        ins.get(h..h + 5)?
    else {
        return None;
    };
    let src = match test {
        MI::Multi(v) => match &v[..] {
            [MI::Mov(None, s, p), MI::Comp(None, Comp::Op1(Op1::Pass, _, x))]
                if p == ptr && x == flag =>
            {
                *s
            }
            _ => return None,
        },
        MI::Comp(None, Comp::Op1(Op1::Pass, _, x)) if x == flag => *ptr,
        _ => return None,
    };
    let j = *pos.get(copy)?;
    if j <= h + 5 || !ins[h + 5..j].iter().any(|m| matches!(m, MI::Call(_))) {
        return None;
    }
    let [MI::Label(_), MI::St(value, bus, Addr::Off(base, 1)), MI::Mov(None, tmp, dst), MI::SimdOn(v, 0)] =
        ins.get(j..j + 4)?
    else {
        return None;
    };
    if !v.is_empty() || base != state || bus != sm {
        return None;
    }
    let end = j
        + 4
        + ins[j + 4..]
            .iter()
            .position(|m| matches!(m, MI::SimdOff(0)))?;
    let body = &ins[j + 4..end];
    if !(4..=8).contains(&body.len()) || !body.chunks(2).all(|pair| matches!(pair,
        [MI::Ld(x,_,Addr::PostImm(s,2)),MI::St(y,_,Addr::PostImm(t,2))] if x==y && *s==src && t==tmp && matches!(x,Reg::R(_)))) {return None;}
    let [_, MI::Label(_), inc, step, MI::Label(_), cmp, advance, back, stride, other @ MI::Modify(z, w, _)] =
        ins.get(end..end + 10)?
    else {
        return None;
    };
    if *inc != MI::Comp(None, Comp::Op1(Op1::Inc, *i, *i))
        || *step != MI::Modify(*table, *table, 1)
        || *cmp != MI::Comp(None, Comp::Comp(*i, *limit))
        || *advance != MI::Modify(*dst, *dst, body.len() as i32)
        || *back != MI::Jump(Some(Cc::Lt), *head, true)
        || *stride != MI::Modify(*state, *state, 2)
        || z != w
    {
        return None;
    }
    // All streams advance independently; the copy must leave both the
    // induction variable and its bound untouched until the increment.
    let streams = [*table, *state, src, *tmp, *dst, *z];
    if streams
        .iter()
        .enumerate()
        .any(|(k, r)| !matches!(r, Reg::I(0..=5 | 8..=15)) || streams[..k].contains(r))
        || !matches!(flag, Reg::R(_))
        || !matches!(value, Reg::R(_))
        || value == i
        || !matches!((i, limit), (Reg::R(_), Reg::R(_)))
        || !matches!(ptr, Reg::R(_)) && *ptr != src
        || ins[h + 1..h + 4]
            .iter()
            .chain(body)
            .flat_map(|m| m.defs_uses().0)
            .any(|r| r == *i || r == *limit)
    {
        return None;
    }
    // The cold call must kill the speculative destination copy before use.
    let cold = &ins[h + 5..j];
    let call = cold.iter().position(|m| matches!(m, MI::Call(_)))?;
    if !crate::regalloc::clobbered_by(mf, &cold[call], *tmp)
        || cold[..call]
            .iter()
            .any(|m| !crate::dagdist::simple(m) || m.defs_uses().1.contains(tmp))
        || cold
            .get(call + 1..call + 3)?
            .iter()
            .any(|m| m.defs_uses().1.contains(tmp))
    {
        return None;
    }
    // A pointer loaded straight into an I register needs the universal
    // register form (type 3). Immediate post-modify only encodes R loads.
    let source = Addr::Post(*table, crate::bundle::const_m(*pm, 1)?);
    let store = MI::St(*value, *bus, Addr::PostImm(*state, 1));
    let packet = crate::bundle::realize(mf, &[store, inc.clone()])?;
    let [init, fast, fail, slow, done] = std::array::from_fn(|k| mf.next_label + 1 + k as u32);
    // Count from -n to zero. The pure copy leaves the increment's AZ intact.
    let mut code = vec![
        MI::Label(init),
        MI::Li(*i, Imm::Num(n.wrapping_neg())),
        MI::Label(fast),
    ];
    // Two rows fit the PM conflict cache. Hide the condition-code latency
    // with the destination copy, leaving both toggle slots for DAG updates.
    for _ in 0..2 {
        code.extend([
            MI::Ld(*ptr, *pm, source.clone()),
            MI::Ld(*flag, *sm, Addr::PostImm(*state, 1)),
            test.clone(),
            ins[j + 2].clone(),
            MI::Jump(Some(Cc::Ne), fail, false),
            MI::Multi(packet.clone()),
            MI::SimdOn(vec![], FILLED),
            advance.clone(),
        ]);
        code.extend_from_slice(body);
        code.extend([MI::SimdOff(FILLED), other.clone()]);
    }
    // Restore the original induction variable and flags on both edges.
    let pass = match test {
        MI::Multi(v) => v.last()?,
        _ => test,
    };
    code.extend([
        MI::Jump(Some(Cc::Ne), fast, false),
        MI::Jump(None, done, true),
        MI::Li(*i, Imm::Num(*n)),
        cmp.clone(),
        MI::Label(fail),
        MI::Comp(None, Comp::Op2(Op2::Add, *i, *i, *limit)),
        pass.clone(),
        MI::Jump(None, slow, true),
        MI::Modify(*table, *table, -1),
        MI::Modify(*state, *state, -1),
    ]);
    mf.next_label += 5;
    mf.insts[entry] = MI::Jump(Some(Cc::Lt), init, db);
    mf.insts.insert(end + 10, MI::Label(done));
    mf.insts.insert(h + 5, MI::Label(slow));
    mf.insts.extend(code);
    Some(())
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
/// Share calls at the ends of switch arms with the same continuation. The
/// linkage stores come from frame::push_call. Share identical argument loads
/// too, but never transfer across a hardware-loop boundary.
fn share_call_tails(mf: &mut MFunc) {
    let mut groups = BTreeMap::new();
    let depth = do_depth(&mf.insts);
    for (i, tail) in mf.insts.windows(4).enumerate() {
        if depth[i] != 0 {
            continue;
        }
        if let [MI::Call(name), MI::St(..), MI::St(..), MI::Jump(None, dest, false)] = tail {
            groups
                .entry((name.clone(), *dest))
                .or_insert_with(Vec::new)
                .push(i);
        }
    }
    let mut edits = BTreeMap::new();
    for sites in groups.into_values().filter(|v| v.len() > 1) {
        let first = sites[0];
        for &i in &sites[1..] {
            if mf.insts[first..first + 4] != mf.insts[i..i + 4] {
                continue;
            }
            let prefix = mf.insts[..first]
                .iter()
                .rev()
                .zip(mf.insts[..i].iter().rev())
                .take_while(|(a, b)| {
                    a == b && matches!(a, MI::Li(..) | MI::Ld(..) | MI::Mov(None, ..))
                })
                .count();
            let entry = first - prefix;
            let label = match edits.get(&entry) {
                Some((_, MI::Label(l))) => *l,
                _ => mf.new_label(),
            };
            edits.insert(i - prefix, (4 + prefix, MI::Jump(None, label, false)));
            edits.insert(entry, (0, MI::Label(label)));
        }
    }
    for (i, (len, mi)) in edits.into_iter().rev() {
        mf.insts.splice(i..i + len, [mi]);
    }
}

// TRLC-LINKS: REQ-TC-133
/// A failed pointer check already has the null result in the saved register.
/// Bypass its isolated zero assignment, preserving the PASS flags (PGR 4-37).
fn thread_zero_exits(mf: &mut MFunc) {
    use crate::mir::{Comp, Imm, Op1};
    if mf.insts.iter().any(|m| matches!(m, MI::SimdOn(..))) {
        return;
    }
    let refs = label_ref_counts(&mf.insts);
    let depth = do_depth(&mf.insts);
    let pos = label_positions(&mf.insts);
    let mut remove = Vec::new();
    for i in 2..mf.insts.len() {
        let [MI::Mov(None, saved @ Reg::R(_), Reg::R(_)), MI::Comp(None, Comp::Op1(Op1::Pass, _, x)), MI::Jump(Some(Cc::Eq), l, false)] =
            mf.insts[i - 2..=i]
        else {
            continue;
        };
        let Some(&j) = pos.get(&l) else { continue };
        if saved != x
            || j <= i
            || depth[i] != 0
            || depth[j] != 0
            || refs[&l] != 1
            || crate::wcet::fallback_labels(mf).any(|id| id == l)
        {
            continue;
        }
        if let [MI::Jump(None, _, false), MI::Label(_), MI::Li(r, Imm::Num(0)), MI::Jump(None, dest, false), ..] =
            &mf.insts[j - 1..]
        {
            if *r == saved {
                mf.insts[i] = MI::Jump(Some(Cc::Eq), *dest, false);
                remove.push(j);
            }
        }
    }
    remove.sort_unstable();
    for j in remove.into_iter().rev() {
        mf.insts.drain(j..j + 3);
    }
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
    if mf.opt_size && crate::target::five_stage() {
        thread_zero_exits(mf);
        share_call_tails(mf);
    }
    if crate::target::five_stage() {
        predicate_loads(mf);
        drop_unused_labels(mf);
        fold_skip_defaults(mf);
        fold_countdown(mf);
        test_at_latch(mf);
        if leaves(&mf.insts).is_some() {
            use crate::mir::Comp;
            let depth = do_depth(&mf.insts);
            // A short arm reached only if both comparisons hold (e.g. saturation)
            // should not force a taken branch on every ordinary sample. Move it
            // after rotation: its jump back to the join is not a loop latch.
            for k in (1..mf.insts.len()).rev() {
                if depth[k] != 0 {
                    continue;
                }
                match &mf.insts[k - 1..] {
                    [MI::Comp(Some(guard), Comp::FComp(..)), MI::Jump(Some(cc), next, false), MI::Ld(..) | MI::Li(..), MI::Jump(None, _, false), MI::Label(l), ..]
                        if next == l && guard.invert() == *cc =>
                    {
                        move_arm(mf, k, *cc, k + 3)
                    }
                    // Prefer the first interval of a piecewise curve over the
                    // nested range checks when both other arms jump to the join.
                    [MI::Comp(None, Comp::FComp(x, _)), MI::Jump(Some(Cc::Le), arm, false), MI::Ld(..), MI::Comp(None, Comp::FComp(y, _)), MI::Jump(Some(Cc::Lt), _, false), ..]
                        if x == y =>
                    {
                        let Some(n) = mf.insts[k + 1..]
                            .iter()
                            .take(32)
                            .position(|m| m == &MI::Label(*arm))
                        else {
                            continue;
                        };
                        let body = &mf.insts[k + 1..k + 1 + n];
                        if matches!(body.last(), Some(MI::Jump(None, _, false)))
                            && !body
                                .iter()
                                .any(|m| matches!(m, MI::Do(..) | MI::SimdOn(..) | MI::SimdOff(..)))
                        {
                            move_arm(mf, k, Cc::Le, k + 1 + n);
                        }
                    }
                    _ => (),
                }
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-133
/// Keep the zero-trip check, but repeat its unsigned compare at the latch
/// so the last iteration falls through instead of taking two jumps.
fn test_at_latch(mf: &mut MFunc) {
    use crate::mir::Comp;
    let pos = label_positions(&mf.insts);
    for (h, end) in back_jumps(&mf.insts, &pos).into_iter().rev() {
        let [MI::Label(head), cmp @ MI::Comp(None, Comp::CompU(..)), MI::Jump(Some(Cc::Ge), exit, false), ..] =
            &mf.insts[h..end]
        else {
            continue;
        };
        if mf.insts[end] != MI::Jump(None, *head, false)
            || mf.insts.get(end + 1) != Some(&MI::Label(*exit))
            || end <= h + 3
            || mf.insts[h + 3..end].iter().any(|i| {
                i.is_branch()
                    || matches!(
                        i,
                        MI::Label(_) | MI::Do(..) | MI::LoopEnd(_) | MI::SimdOn(..)
                    )
            })
        {
            continue;
        }
        let cmp = cmp.clone();
        let body = mf.new_label();
        // Issue the modifier alongside the compare (PGR 4-111). Both
        // zero-trip and final exits must overwrite it before its next use.
        let early = match mf.insts[h + 3] {
            MI::Mov(None, m @ Reg::M(_), Reg::R(_)) => mf.insts[end + 2..]
                .iter()
                .take_while(|i| matches!(i, MI::Comp(None, _) | MI::Mov(None, _, _)))
                .take_while(|i| !i.defs_uses().1.contains(&m))
                .any(|i| matches!(i, MI::Mov(None, d, _) if *d == m)),
            _ => false,
        };
        mf.insts
            .splice(end..=end, [cmp, MI::Jump(Some(Cc::Lt), body, false)]);
        if early {
            mf.insts.insert(end, mf.insts[h + 3].clone());
            mf.insts[h + 1..=h + 3].rotate_right(1);
        }
        mf.insts.insert(h + 3 + usize::from(early), MI::Label(body));
    }
}

// TRLC-LINKS: REQ-TC-133
/// In a reload/countdown diamond, keep the two reloads on the direct path.
/// Put the other arm after an existing jump inside the same hardware loop.
/// A predicated load and decrement there replace the second branch. Neither
/// the default move nor the load changes the PASS flags (PGR 4-37, 9-22).
fn fold_countdown(mf: &mut MFunc) {
    use crate::mir::{Addr, Comp, Op1};
    let refs = label_ref_counts(&mf.insts);
    let mut gap = None;
    let mut loops = Vec::new();
    let mut simd = false;
    let mut k = 0;
    while k < mf.insts.len() {
        let start = k;
        k += 1;
        match &mf.insts[start] {
            MI::Do(..) => loops.push(gap.take()),
            MI::LoopEnd(_) => gap = loops.pop().flatten(),
            MI::SimdOn(..) => simd = true,
            MI::SimdOff(_) => simd = false,
            MI::Jump(None, _, false) if !simd && !loops.is_empty() => gap = Some(k),
            MI::Jump(Some(_), _, false) if !simd && gap.is_some() => (),
            _ => continue,
        }
        let [MI::Jump(Some(cc), fast, false), test @ MI::Comp(None, Comp::Op1(Op1::Pass, _, count)), MI::Jump(Some(Cc::Gt), more, false), rest @ ..] =
            &mf.insts[start..]
        else {
            continue;
        };
        let [MI::Ld(dst @ Reg::R(_), pm, addr @ Addr::Off(Reg::I(_), -32..=31)), MI::Jump(None, exit, false), MI::Label(inner), rest @ ..] =
            rest
        else {
            continue;
        };
        let [MI::Comp(None, dec @ Comp::Op1(Op1::Dec, d, s)), mov @ MI::Mov(None, out, src @ Reg::R(_)), MI::Jump(None, end, false), rest @ ..] =
            rest
        else {
            continue;
        };
        let [MI::Label(arm), first @ MI::Ld(..), second @ MI::Ld(..), MI::Label(join), ..] = rest
        else {
            continue;
        };
        if fast != arm
            || more != inner
            || end != join
            || exit != join
            || refs.get(arm) != Some(&1)
            || refs.get(inner) != Some(&1)
            || dst != out
            || count != d
            || count != s
            || count == src
            || count == out
        {
            continue;
        }
        let mut cold = vec![
            MI::Label(*inner),
            test.clone(),
            mov.clone(),
            MI::LdIf(Cc::Le, *dst, *pm, addr.clone()),
            MI::Comp(Some(Cc::Gt), dec.clone()),
            MI::Jump(None, *join, false),
        ];
        let branch = MI::Jump(Some(cc.invert()), *inner, false);
        let at = gap.take().unwrap();
        // A reload replaces the previous count without using it. Sink its
        // nonvolatile read past independent reads into the countdown arm.
        let mut old = None;
        if matches!(first, MI::Ld(Reg::R(_), _, Addr::Off(..)))
            && matches!(second, MI::Ld(r, _, Addr::Off(..)) if r == count)
        {
            for i in (at..start).rev() {
                match &mf.insts[i] {
                    MI::Ld(r @ Reg::R(_), _, Addr::Off(Reg::I(_), _)) if r == count => {
                        old = Some(i);
                        break;
                    }
                    MI::Ld(Reg::R(_), _, Addr::Off(..))
                    | MI::LdIf(_, Reg::R(_), _, Addr::Off(..))
                    | MI::Comp(None, Comp::FComp(..) | Comp::Comp(..))
                    | MI::Mov(_, Reg::R(_), Reg::R(_)) => (),
                    _ => break,
                }
                let (defs, uses) = mf.insts[i].defs_uses();
                if defs.contains(count) || uses.contains(count) {
                    break;
                }
            }
        }
        mf.insts.splice(start..start + 10, [branch]);
        if let Some(i) = old {
            cold.insert(1, mf.insts.remove(i));
        }
        mf.insts.splice(at..at, cold);
        k = start + 7;
    }
}

// TRLC-LINKS: REQ-TC-133
/// A guarded calculation that ends in a jump over a single default move
/// can fall through instead. Keep the default conditional: the calculation
/// may use the old destination value before overwriting it.
fn fold_skip_defaults(mf: &mut MFunc) {
    let refs = label_ref_counts(&mf.insts);
    let mut simd = false;
    for k in (0..mf.insts.len()).rev() {
        let (cc, arm) = match mf.insts[k] {
            MI::SimdOff(_) => {
                simd = true;
                continue;
            }
            MI::SimdOn(..) => {
                simd = false;
                continue;
            }
            MI::Jump(Some(cc), arm, false) if !simd && refs.get(&arm) == Some(&1) => (cc, arm),
            _ => continue,
        };
        let Some(n) = mf.insts[k + 1..]
            .iter()
            .take(32)
            .position(|mi| *mi == MI::Label(arm))
        else {
            continue;
        };
        let j = k + n;
        let [MI::Jump(None, exit, false), _, MI::Mov(None, d @ Reg::R(_), src @ Reg::R(_)), MI::Label(join), ..] =
            &mf.insts[j..]
        else {
            continue;
        };
        if exit == join
            && mf.insts[k + 1..j].iter().any(|mi| matches!(mi, MI::Ld(..)))
            && !mf.insts[k + 1..j].iter().any(|mi| {
                matches!(
                    mi,
                    MI::Do(..) | MI::LoopEnd(_) | MI::SimdOn(..) | MI::SimdOff(_)
                )
            })
        {
            let default = MI::Mov(Some(cc), *d, *src);
            mf.insts[k] = MI::Jump(Some(cc), *exit, false);
            mf.insts.drain(j..j + 3);
            mf.insts.insert(k, default);
        }
    }
}

// TRLC-LINKS: REQ-TC-133
/// Select between a register or memory and a load without speculative reads.
/// The default move preserves ASTAT and cannot change the address (PGR 9-22).
fn predicate_loads(mf: &mut MFunc) {
    use crate::mir::{Addr, Comp, Op1};
    let refs = label_ref_counts(&mf.insts);
    let mut simd = false;
    for k in (0..mf.insts.len()).rev() {
        let (load, default, pred) = match &mf.insts[k..] {
            [MI::SimdOff(_), ..] => {
                simd = true;
                continue;
            }
            [MI::SimdOn(..), ..] => {
                simd = false;
                continue;
            }
            // Both arms choose a load and then execute the same straight-line
            // suffix. Keep the suffix once, after both complementary guards.
            [MI::Jump(Some(cc), arm, false), MI::Ld(d @ Reg::R(_), pm, addr @ Addr::Off(Reg::I(_), -32..=31)), rest @ ..]
                if !simd
                    && refs.get(arm) == Some(&1)
                    && matches!(rest.first(), Some(MI::Ld(..) | MI::Comp(..))) =>
            {
                for n in 1..=3 {
                    let Some(
                        [MI::Jump(None, exit, false), MI::Label(l), MI::Ld(r, bus, other @ Addr::Off(Reg::I(_), -32..=31)), tail @ ..],
                    ) = rest.get(n..)
                    else {
                        continue;
                    };
                    if arm == l
                        && d == r
                        && matches!(tail.get(n), Some(MI::Label(join)) if join == exit)
                        && rest[..n] == tail[..n]
                        && rest[..n]
                            .iter()
                            .all(|m| matches!(m, MI::Ld(..) | MI::Comp(..)))
                    {
                        let loads = [
                            MI::LdIf(cc.invert(), *d, *pm, addr.clone()),
                            MI::LdIf(*cc, *r, *bus, other.clone()),
                        ];
                        mf.insts.splice(k..k + 5 + n, loads);
                        break;
                    }
                }
                continue;
            }
            [MI::Jump(Some(cc), arm, false), load, MI::Label(l), ..] if !simd && arm == l => {
                (load, None, cc.invert())
            }
            // Both arms read the same word. Only its sign depends on the test.
            [MI::Jump(Some(cc), arm, false), a @ MI::Ld(d @ Reg::R(_), _, Addr::Off(..)), MI::Comp(None, neg @ Comp::Op1(Op1::FNeg, dst, src)), MI::Jump(None, exit, false), MI::Label(l), b, MI::Label(join), ..]
                if !simd
                    && arm == l
                    && exit == join
                    && refs.get(l) == Some(&1)
                    && a == b
                    && d == dst
                    && d == src =>
            {
                let flip = MI::Comp(Some(cc.invert()), neg.clone());
                mf.insts.splice(k..k + 6, [a.clone(), flip]);
                continue;
            }
            [MI::Jump(Some(cc), arm, false), a, MI::Jump(None, exit, false), MI::Label(l), b, MI::Label(join), ..]
                if !simd && arm == l && exit == join && refs.get(l) == Some(&1) =>
            {
                if matches!(a, MI::Ld(..)) {
                    (a, Some(b), cc.invert())
                } else {
                    (b, Some(a), *cc)
                }
            }
            // A longer load arm can fall through when its first instruction
            // overwrites the default before any use. Keep the load guarded.
            [MI::Jump(Some(cc), arm, false), mov @ MI::Mov(None, d @ Reg::R(_), Reg::R(_)), MI::Jump(None, exit, false), MI::Label(l), MI::Ld(dst, _, Addr::Off(Reg::I(_), _)), ..]
                if !simd && arm == l && dst == d && refs.get(l) == Some(&1) =>
            {
                let skip = MI::Jump(Some(cc.invert()), *exit, false);
                mf.insts.splice(k..k + 4, [mov.clone(), skip]);
                continue;
            }
            // The address calculation may still need the old destination.
            // Predicate the default on the skip edge; MOV preserves the flags
            // for the following branch and no load becomes speculative.
            [MI::Jump(Some(cc), arm, false), MI::Mov(None, d @ Reg::R(_), src @ Reg::R(_)), MI::Jump(None, exit, false), MI::Label(l), rest @ ..]
                if !simd
                    && arm == l
                    && refs.get(l) == Some(&1)
                    && rest
                        .iter()
                        .take(10)
                        .position(|i| matches!(i, MI::Ld(dst, ..) if dst == d))
                        .is_some_and(|n| is_plain_arm(&rest[..n])) =>
            {
                let skip = cc.invert();
                let default = MI::Mov(Some(skip), *d, *src);
                let branch = MI::Jump(Some(skip), *exit, false);
                mf.insts.splice(k..k + 4, [default, branch]);
                continue;
            }
            _ => continue,
        };
        if let MI::Ld(dst @ Reg::R(_), pm, addr @ Addr::Off(Reg::I(_), -32..=31)) = load {
            let sel = MI::LdIf(pred, *dst, *pm, addr.clone());
            match default {
                Some(MI::Ld(d, bus, other @ Addr::Off(Reg::I(_), -32..=31))) if dst == d => {
                    let alt = MI::LdIf(pred.invert(), *d, *bus, other.clone());
                    mf.insts.splice(k..k + 5, [sel, alt]);
                }
                Some(mov @ MI::Mov(None, d, Reg::R(_))) if dst == d => {
                    mf.insts.splice(k..k + 5, [mov.clone(), sel]);
                }
                Some(MI::Ld(d, bus, other @ Addr::Off(Reg::I(_), -32..=31))) if dst == d => {
                    // Neither transfer writes ASTAT, so exactly one address is read.
                    let alt = MI::LdIf(pred.invert(), *d, *bus, other.clone());
                    mf.insts.splice(k..k + 5, [sel, alt]);
                }
                None => {
                    mf.insts.splice(k..k + 2, [sel]);
                }
                _ => {}
            }
        }
    }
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
pub(crate) fn label_ref_counts(insts: &[MI]) -> BTreeMap<u32, usize> {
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
    move_arm(mf, k, cc, pb);
    true
}

// TRLC-LINKS: REQ-TC-133
fn move_arm(mf: &mut MFunc, k: usize, cc: Cc, pb: usize) {
    let lx = mf.new_label();
    let moved: Vec<MI> = mf.insts.drain(k + 1..pb).collect();
    mf.insts[k] = MI::Jump(Some(cc.invert()), lx, false);
    mf.insts.push(MI::Label(lx));
    mf.insts.extend(moved);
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
/// body (a label there would cost the loop a NOP, `peep::finish_loops`). At `-Os`
/// only replace NOPs already reserved for delayed jumps.
pub fn fill_from_target(mf: &mut MFunc) {
    if !enabled() || (mf.opt_size && !crate::target::five_stage()) {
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
    if mf.opt_size {
        return;
    }
    inline_return_jumps(mf);
    if crate::target::five_stage() {
        fold_copy_slots(mf);
    }
}

// TRLC-LINKS: REQ-TC-133
/// Invert a jump over a delayed jump. Both slots execute on the exit path,
/// so guard the register copies too. MOV preserves ASTAT (PGR 9-22).
fn fold_copy_slots(mf: &mut MFunc) {
    if mf.insts.iter().any(|m| matches!(m, MI::SimdOn(..))) {
        return;
    }
    for k in (0..mf.insts.len().saturating_sub(4)).rev() {
        let [MI::Jump(Some(cc), exit, false), MI::Jump(None, target, true), MI::Mov(None, a @ Reg::R(_), x @ Reg::R(_)), MI::Mov(None, b @ Reg::R(_), y @ Reg::R(_)), MI::Label(l), ..] =
            mf.insts[k..]
        else {
            continue;
        };
        if exit == l {
            let pred = Some(cc.invert());
            mf.insts.splice(
                k..k + 4,
                [
                    MI::Jump(pred, target, true),
                    MI::Mov(pred, a, x),
                    MI::Mov(pred, b, y),
                ],
            );
        }
    }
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
    if mf.opt_size && !db {
        return k + 1;
    }
    let Some((copies, new, insert_at)) = target_prefix(mf, l, free) else {
        return k + 1;
    };
    // Keep frame setup together: the ABI checker must see each copy of I6
    // followed by the adjustment into the frame on the same linear path.
    if mf.opt_size && copies.iter().any(|i| i.defs_uses().1.contains(&Reg::I(6))) {
        return k + 1;
    }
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
    fn null_exit_needs_an_exclusive_zero_edge() {
        use Reg::R;
        let mut m = f(vec![
            MI::Mov(None, R(5), R(0)),
            MI::Comp(None, Comp::Op1(Op1::Pass, R(0), R(5))),
            MI::Jump(Some(Cc::Eq), 1, false),
            inc(5),
            MI::Jump(None, 2, false),
            MI::Label(1),
            MI::Li(R(5), crate::mir::Imm::Num(0)),
            MI::Jump(None, 2, false),
            MI::Label(2),
            MI::Ret,
        ]);
        let mut shared = m.clone();
        shared.insts.insert(0, MI::Jump(Some(Cc::Lt), 1, false));
        let before = shared.insts.clone();
        thread_zero_exits(&mut shared);
        assert_eq!(shared.insts, before);
        thread_zero_exits(&mut m);
        assert_eq!(m.insts[2], MI::Jump(Some(Cc::Eq), 2, false));
        assert!(!m.insts.contains(&MI::Label(1)));
    }

    // TRLC-LINKS: REQ-TC-133
    #[test]
    fn skip_default_preserves_the_old_index_on_the_load_path() {
        use crate::mir::Addr;
        use Reg::{I, R};
        let mut m = f(vec![
            MI::Jump(Some(Cc::Gt), 1, false),
            MI::Mov(None, I(0), R(1)),
            MI::Ld(R(1), false, Addr::Off(I(0), 0)),
            MI::Jump(None, 2, false),
            MI::Label(1),
            MI::Mov(None, R(1), R(2)),
            MI::Label(2),
            MI::Ret,
        ]);
        let mut shared = m.clone();
        shared.insts.push(MI::Jump(None, 1, false));
        fold_skip_defaults(&mut shared);
        assert_eq!(&shared.insts[..m.insts.len()], m.insts);
        fold_skip_defaults(&mut m);
        assert_eq!(m.insts[0], MI::Mov(Some(Cc::Gt), R(1), R(2)));
        assert_eq!(m.insts[1], MI::Jump(Some(Cc::Gt), 2, false));
        assert_eq!(m.insts[2], MI::Mov(None, I(0), R(1)));
    }

    // TRLC-LINKS: REQ-TC-133
    #[test]
    fn load_diamond_keeps_each_address_guarded() {
        use crate::mir::Addr;
        use Reg::{I, R};
        let a = Addr::Off(I(9), 31);
        let b = Addr::Off(I(2), -32);
        let mut m = f(vec![
            MI::Jump(Some(Cc::Lt), 1, false),
            MI::Ld(R(3), true, a.clone()),
            MI::Jump(None, 2, false),
            MI::Label(1),
            MI::Ld(R(3), false, b.clone()),
            MI::Label(2),
            MI::Ret,
        ]);
        predicate_loads(&mut m);
        assert_eq!(m.insts[0], MI::LdIf(Cc::Ge, R(3), true, a));
        assert_eq!(m.insts[1], MI::LdIf(Cc::Lt, R(3), false, b));
    }

    // TRLC-LINKS: REQ-TC-133
    #[test]
    fn guarded_load_uses_original_address_on_taken_edge() {
        use crate::mir::Addr;
        use Reg::{I, R};
        let mut m = f(vec![
            MI::Jump(Some(Cc::Eq), 1, false),
            MI::Mov(None, R(1), R(2)),
            MI::Jump(None, 2, false),
            MI::Label(1),
            MI::Mov(None, I(0), R(1)),
            MI::Ld(R(1), false, Addr::Off(I(0), 0)),
            MI::Label(2),
            MI::Ret,
        ]);
        predicate_loads(&mut m);
        assert_eq!(m.insts[0], MI::Mov(Some(Cc::Ne), R(1), R(2)));
        assert_eq!(m.insts[1], MI::Jump(Some(Cc::Ne), 2, false));
        assert_eq!(m.insts[2], MI::Mov(None, I(0), R(1)));
    }

    // TRLC-LINKS: REQ-TC-133
    #[test]
    fn zero_trip_preserves_a_live_modifier() {
        use Reg::{M, R};
        let setup = MI::Mov(None, M(4), R(0));
        for live in [false, true] {
            let mut m = f(vec![
                MI::Label(1),
                MI::Comp(None, Comp::CompU(R(0), R(1))),
                MI::Jump(Some(Cc::Ge), 2, false),
                setup.clone(),
                inc(0),
                MI::Jump(None, 1, false),
                MI::Label(2),
                if live {
                    MI::Mov(None, R(2), M(4))
                } else {
                    inc(2)
                },
                MI::Mov(None, M(4), R(3)),
                MI::Ret,
            ]);
            test_at_latch(&mut m);
            let guard = m.insts.iter().position(MI::is_branch).unwrap();
            assert_eq!(m.insts[..guard].contains(&setup), !live);
            assert_eq!(
                m.insts.iter().filter(|i| **i == setup).count(),
                if live { 1 } else { 2 }
            );
        }
    }

    // TRLC-LINKS: REQ-TC-133
    #[test]
    fn shared_cursor_cannot_cross_an_index_read_on_either_arm() {
        use Reg::{I, R};
        let cursor = MI::Mov(None, I(14), I(4));
        let mut m = f(vec![
            MI::Do(R(7), 3),
            inc(0),
            MI::Jump(Some(Cc::Eq), 1, false),
            MI::Mov(None, R(1), R(2)),
            cursor.clone(),
            MI::Jump(None, 2, true),
            inc(3),
            inc(4),
            MI::Label(1),
            MI::Mov(None, R(5), R(6)),
            cursor.clone(),
            MI::Label(2),
            inc(7),
            MI::LoopEnd(3),
        ]);
        for arm in [3, 9] {
            let mut blocked = m.clone();
            blocked.insts[arm] = MI::Mov(None, R(1), I(14));
            let before = blocked.insts.clone();
            share_dag_setup(&mut blocked);
            assert_eq!(blocked.insts, before);
        }
        share_dag_setup(&mut m);
        assert_eq!(m.insts[2], cursor);
        assert_eq!(m.insts.iter().filter(|mi| **mi == cursor).count(), 1);
    }

    // TRLC-LINKS: REQ-TC-133, REQ-TC-1280
    #[test]
    fn guarded_copy_resumes_on_the_first_exceptional_row() {
        use crate::mir::{Addr::*, Imm::Num, Reg::*, Sys};
        use MI::*;
        let mut m = f(vec![
            Li(I(0), Num(1000)),
            Li(I(1), Num(2000)),
            Li(I(2), Num(3000)),
            Li(I(3), Num(4000)),
            Li(R(6), Num(99)),
            Li(R(1), Num(0)),
            Li(R(11), Num(16)),
            Multi(vec![
                St(R(6), false, Off(I(6), -2)),
                Comp(None, crate::mir::Comp::Comp(R(1), R(11))),
            ]),
            Mov(None, I(8), I(0)),
            Mov(None, I(9), I(1)),
            Jump(Some(Cc::Lt), 1, true),
            Mov(None, I(10), I(2)),
            Mov(None, I(11), I(3)),
            RestoreRet(0),
            Label(1),
            Ld(I(4), true, Off(I(8), 0)),
            Ld(R(4), true, Off(I(10), 0)),
            Comp(None, crate::mir::Comp::Op1(Op1::Pass, R(0), R(4))),
            Jump(Some(Cc::Eq), 2, false),
            Call("slow".into()),
            St(R(2), false, Post(I(7), M(7))),
            St(Sys(Sys::Pc), false, Post(I(7), M(7))),
            Jump(None, 3, false),
            Label(2),
            St(R(6), true, Off(I(10), 1)),
            Mov(None, I(13), I(9)),
            SimdOn(vec![], 0),
            Ld(R(0), false, PostImm(I(4), 2)),
            St(R(0), true, PostImm(I(13), 2)),
            Ld(R(4), false, PostImm(I(4), 2)),
            St(R(4), true, PostImm(I(13), 2)),
            SimdOff(0),
            Label(3),
            inc(1),
            Modify(I(8), I(8), 1),
            Label(4),
            Comp(None, crate::mir::Comp::Comp(R(1), R(11))),
            Modify(I(9), I(9), 4),
            Jump(Some(Cc::Lt), 1, true),
            Modify(I(10), I(10), 2),
            Modify(I(11), I(11), 9),
            RestoreRet(0),
        ]);
        let mut slow = f(vec![
            St(I(8), true, Off(I(9), 0)),
            St(I(10), true, Off(I(9), 1)),
            St(I(11), true, Off(I(9), 2)),
            RestoreRet(0),
        ]);
        slow.name = "slow".into();
        copy_prefix(&mut m);
        assert!(m.next_label > 100);
        let module = sir::Module::default();
        for stop in [0, 1, 7, 8, 15, 16] {
            let mut sim = crate::mirsim::Sim::new(&module, &[m.clone(), slow.clone()]);
            for row in 0..16 {
                sim.dm.write(1000 + row, 5000 + 4 * row);
                sim.dm.write(3000 + 2 * row, u32::from(row == stop));
                for j in 0..4 {
                    sim.dm.write(5000 + 4 * row + j, 1 + 4 * row + j);
                }
            }
            sim.call("t", &[], &[]).unwrap();
            for row in 0..16 {
                let expected = if row == stop {
                    [1000 + row, 3000 + 2 * row, 4000 + 9 * row, 0]
                } else {
                    [1, 2, 3, 4].map(|x| 4 * row + x)
                };
                assert_eq!(
                    expected,
                    std::array::from_fn(|j| sim.dm.read(2000 + 4 * row + j as u32))
                );
                assert_eq!(
                    sim.dm.read(3001 + 2 * row),
                    if row == stop { 0 } else { 99 }
                );
            }
        }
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
        let mut small = m.clone();
        small.opt_size = true;
        small.insts[7] = MI::Jump(None, 1, false);
        crate::target::with(sharc_isa::target::Cpu::Adsp2137x, || {
            fill_from_target(&mut small);
        });
        assert_eq!(small.insts.len(), m.insts.len());
        assert_eq!(small.insts[..3], [MI::Jump(None, 2, true), inc(4), inc(0)]);
        assert_eq!(small.insts[7], MI::Jump(None, 1, false));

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
