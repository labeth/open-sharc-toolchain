// ENGMODEL-OWNER-UNIT: FU-TC-CC-FINISH
//! Guarded SIMD copy of a counted loop's straight-line prefix: the rows before the first
//! failed guard run in a loop of their own, the original loop takes over at that row.

use super::{do_depth, label_positions, leaves};
use crate::mir::{Addr, Cc, Comp, Imm, MFunc, Op1, Op2, Reg, MI};
use crate::modefill::FILLED;
use std::collections::BTreeMap;

// TRLC-LINKS: REQ-TC-133, REQ-TC-1280
/// Version the straight-line prefix of a counted loop with a guarded SIMD
/// copy and a call on the other arm. Keep the original loop for all rows
/// after the first failed guard. Never speculate a load across a row.
pub(crate) fn copy_prefix(mf: &mut MFunc) {
    let simd_copy = |m: &MI| matches!(m, MI::SimdOn(v, 0) if v.is_empty());
    if !mf.insts.iter().any(simd_copy) || leaves(&mf.insts).is_none() {
        return;
    }
    let pos = label_positions(&mf.insts);
    for entry in loop_entries(&mf.insts, &pos) {
        if version(mf, &pos, entry).is_some() {
            break;
        }
    }
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-1280
/// The jumps ahead that enter a loop if its bound is not reached, outside hardware loops:
/// index and target.
fn loop_entries(ins: &[MI], pos: &BTreeMap<u32, usize>) -> Vec<(usize, usize)> {
    let depth = do_depth(ins);
    let entry = |(k, mi): (usize, &MI)| {
        let MI::Jump(Some(Cc::Lt), l, _) = mi else {
            return None;
        };
        let h = *pos.get(l)?;
        (k < h && (depth[k], depth[h]) == (0, 0)).then_some((k, h))
    };
    ins.iter().enumerate().filter_map(entry).collect()
}

/// The loop's counter as the code before its entry check sets it up: `i` from 0 to `n`, the
/// value of `limit`.
struct Count {
    i: Reg,
    limit: Reg,
    n: u32,
    /// The entry jump is delayed.
    delayed: bool,
}

/// The guard that starts each row: `ptr = *table; flag = *state; IF flag == 0 JUMP copy`.
struct Guard<'a> {
    head: u32,
    copy: u32,
    /// The pointer as loaded, and as the copy reads through it.
    ptr: Reg,
    src: Reg,
    table: Reg,
    table_pm: bool,
    flag: Reg,
    state: Reg,
    state_pm: bool,
    test: &'a MI,
}

/// The copying arm: a store of `value` into the state, then the SIMD copy from `src` to `dst`
/// (through its copy `tmp`), which ends at index `end`.
struct CopyArm<'a> {
    value: Reg,
    tmp: Reg,
    dst: Reg,
    /// The move `tmp = dst`.
    start: &'a MI,
    body: &'a [MI],
    end: usize,
}

/// What both arms run after the row: the increment, the compare and the pointer steps.
struct Latch<'a> {
    inc: &'a MI,
    cmp: &'a MI,
    advance: &'a MI,
    /// The step of a stream that only the other arm uses, and its register.
    other: &'a MI,
    other_reg: Reg,
}

/// The matched loop.
struct Trace<'a> {
    count: Count,
    guard: Guard<'a>,
    arm: CopyArm<'a>,
    latch: Latch<'a>,
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-1280
fn dag_copy(m: &MI) -> bool {
    matches!(m, MI::Mov(None, Reg::I(_), Reg::I(_)))
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-1280
/// The counter of the loop entered by the jump at `entry`. Scheduling may put the initial DAG
/// copies before the bound, after the comparison, or in the two always-executed branch slots.
fn count_at(mf: &MFunc, entry: usize) -> Option<Count> {
    let ins = &mf.insts;
    let delayed = matches!(ins[entry], MI::Jump(_, _, true));
    if delayed && !ins.get(entry + 1..entry + 3)?.iter().all(dag_copy) {
        return None;
    }
    let mut setup = ins[..entry].iter().rev().take(12).filter(|m| !dag_copy(m));
    let (MI::Multi(check), MI::Li(limit, Imm::Num(n)), MI::Li(i, Imm::Num(0))) =
        (setup.next()?, setup.next()?, setup.next()?)
    else {
        return None;
    };
    let whole_pairs = (16..=i32::MAX as u32).contains(n) && n.is_multiple_of(2);
    let compared = i != limit
        && matches!(&check[..], [MI::St(_, _, Addr::Off(..)), MI::Comp(None, Comp::Comp(x, y))]
            if (x, y) == (i, limit));
    (whole_pairs && compared && mf.circ.is_empty()).then_some(Count {
        i: *i,
        limit: *limit,
        n: *n,
        delayed,
    })
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-1280
/// The guard at the loop head `h`.
fn guard_at(ins: &[MI], h: usize) -> Option<Guard<'_>> {
    let [MI::Label(head), MI::Ld(ptr, table_pm, Addr::Off(table, 0)), MI::Ld(flag, state_pm, Addr::Off(state, 0)), test, MI::Jump(Some(Cc::Eq), copy, false)] =
        ins.get(h..h + 5)?
    else {
        return None;
    };
    Some(Guard {
        head: *head,
        copy: *copy,
        ptr: *ptr,
        src: copy_source(test, *ptr, *flag)?,
        table: *table,
        table_pm: *table_pm,
        flag: *flag,
        state: *state,
        state_pm: *state_pm,
        test,
    })
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-1280
/// The register the copy reads through: `ptr`, or the one the test of `flag` moves it to.
fn copy_source(test: &MI, ptr: Reg, flag: Reg) -> Option<Reg> {
    let (src, tested) = match test {
        MI::Multi(v) => match &v[..] {
            [MI::Mov(None, s, p), MI::Comp(None, Comp::Op1(Op1::Pass, _, x))] if *p == ptr => {
                (*s, *x)
            }
            _ => return None,
        },
        MI::Comp(None, Comp::Op1(Op1::Pass, _, x)) => (ptr, *x),
        _ => return None,
    };
    (tested == flag).then_some(src)
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-1280
/// The copying arm at index `j`.
fn copy_arm<'a>(ins: &'a [MI], guard: &Guard, j: usize) -> Option<CopyArm<'a>> {
    let [MI::Label(_), MI::St(value, bus, Addr::Off(base, 1)), start @ MI::Mov(None, tmp, dst), MI::SimdOn(v, 0)] =
        ins.get(j..j + 4)?
    else {
        return None;
    };
    if !v.is_empty() || (*base, *bus) != (guard.state, guard.state_pm) {
        return None;
    }
    let len = ins[j + 4..]
        .iter()
        .position(|m| matches!(m, MI::SimdOff(0)))?;
    let body = &ins[j + 4..j + 4 + len];
    let copies_pair = |pair: &[MI]| {
        matches!(pair,
            [MI::Ld(x @ Reg::R(_), _, Addr::PostImm(s, 2)), MI::St(y, _, Addr::PostImm(t, 2))]
                if x == y && *s == guard.src && t == tmp)
    };
    ((4..=8).contains(&len) && body.chunks(2).all(copies_pair)).then_some(CopyArm {
        value: *value,
        tmp: *tmp,
        dst: *dst,
        start,
        body,
        end: j + 4 + len,
    })
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-1280
/// The latch after the copying arm, if it steps the matched streams and nothing else.
fn latch_after<'a>(
    ins: &'a [MI],
    count: &Count,
    (guard, arm): (&Guard, &CopyArm),
) -> Option<Latch<'a>> {
    let [_, MI::Label(_), inc, step, MI::Label(_), cmp, advance, back, stride, other @ MI::Modify(z, w, _)] =
        ins.get(arm.end..arm.end + 10)?
    else {
        return None;
    };
    let Count { i, limit, .. } = *count;
    let expected = [
        (inc, MI::Comp(None, Comp::Op1(Op1::Inc, i, i))),
        (step, MI::Modify(guard.table, guard.table, 1)),
        (cmp, MI::Comp(None, Comp::Comp(i, limit))),
        (advance, MI::Modify(arm.dst, arm.dst, arm.body.len() as i32)),
        (back, MI::Jump(Some(Cc::Lt), guard.head, true)),
        (stride, MI::Modify(guard.state, guard.state, 2)),
    ];
    (z == w && expected.iter().all(|(got, want)| *got == want)).then_some(Latch {
        inc,
        cmp,
        advance,
        other,
        other_reg: *z,
    })
}

impl Trace<'_> {
    // TRLC-LINKS: REQ-TC-133, REQ-TC-1280
    /// All streams advance independently, each in an index register of its own.
    fn streams_apart(&self) -> bool {
        let Trace {
            guard, arm, latch, ..
        } = self;
        let streams = [
            guard.table,
            guard.state,
            guard.src,
            arm.tmp,
            arm.dst,
            latch.other_reg,
        ];
        streams
            .iter()
            .enumerate()
            .all(|(k, r)| matches!(r, Reg::I(0..=5 | 8..=15)) && !streams[..k].contains(r))
    }

    // TRLC-LINKS: REQ-TC-133, REQ-TC-1280
    /// The scalars of the loop are data registers that the copy can use as it does.
    fn scalars_fit(&self) -> bool {
        let Trace {
            count, guard, arm, ..
        } = self;
        let data = [guard.flag, arm.value, count.i, count.limit];
        let pointer_fits = matches!(guard.ptr, Reg::R(_)) || guard.ptr == guard.src;
        data.iter().all(|r| matches!(r, Reg::R(_))) && arm.value != count.i && pointer_fits
    }

    // TRLC-LINKS: REQ-TC-133, REQ-TC-1280
    /// The copy must leave both the induction variable and its bound untouched until the
    /// increment. `head` holds the guard's loads and test.
    fn keeps_count(&self, head: &[MI]) -> bool {
        let counter = [self.count.i, self.count.limit];
        !head
            .iter()
            .chain(self.arm.body)
            .flat_map(|m| m.defs_uses().0)
            .any(|r| counter.contains(&r))
    }

    // TRLC-LINKS: REQ-TC-133, REQ-TC-1280
    /// The loop over the rows that pass the guard, and its two ways out.
    fn fast_loop(&self, mf: &MFunc, labels: &Labels) -> Option<Vec<MI>> {
        let Trace {
            count,
            guard,
            arm,
            latch,
        } = self;
        let Count { i, limit, n, .. } = *count;
        // A pointer loaded straight into an I register needs the universal
        // register form (type 3). Immediate post-modify only encodes R loads.
        let source = Addr::Post(guard.table, crate::bundle::const_m(guard.table_pm, 1)?);
        let next_state = Addr::PostImm(guard.state, 1);
        let store = MI::St(arm.value, guard.state_pm, next_state.clone());
        let packet = crate::bundle::realize(mf, &[store, latch.inc.clone()])?;
        // Count from -n to zero. The pure copy leaves the increment's AZ intact.
        let mut code = vec![
            MI::Label(labels.init),
            MI::Li(i, Imm::Num(n.wrapping_neg())),
            MI::Label(labels.fast),
        ];
        // Two rows fit the PM conflict cache. Hide the condition-code latency
        // with the destination copy, leaving both toggle slots for DAG updates.
        for _ in 0..2 {
            code.extend([
                MI::Ld(guard.ptr, guard.table_pm, source.clone()),
                MI::Ld(guard.flag, guard.state_pm, next_state.clone()),
                guard.test.clone(),
                arm.start.clone(),
                MI::Jump(Some(Cc::Ne), labels.fail, false),
                MI::Multi(packet.clone()),
                MI::SimdOn(vec![], FILLED),
                latch.advance.clone(),
            ]);
            code.extend_from_slice(arm.body);
            code.extend([MI::SimdOff(FILLED), latch.other.clone()]);
        }
        // Restore the original induction variable and flags on both edges.
        let pass = match guard.test {
            MI::Multi(v) => v.last()?,
            _ => guard.test,
        };
        code.extend([
            MI::Jump(Some(Cc::Ne), labels.fast, false),
            MI::Jump(None, labels.done, true),
            MI::Li(i, Imm::Num(n)),
            latch.cmp.clone(),
            MI::Label(labels.fail),
            MI::Comp(None, Comp::Op2(Op2::Add, i, i, limit)),
            pass.clone(),
            MI::Jump(None, labels.slow, true),
            MI::Modify(guard.table, guard.table, -1),
            MI::Modify(guard.state, guard.state, -1),
        ]);
        Some(code)
    }
}

/// The labels of the copy: its entry and head, the way out at a failed guard, and where the
/// original loop goes on and ends.
struct Labels {
    init: u32,
    fast: u32,
    fail: u32,
    slow: u32,
    done: u32,
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-1280
/// The cold call must kill the speculative destination copy `tmp` before use.
fn cold_kills(mf: &MFunc, cold: &[MI], tmp: Reg) -> bool {
    let Some(call) = cold.iter().position(|m| matches!(m, MI::Call(_))) else {
        return false;
    };
    let unread = |m: &MI| !m.defs_uses().1.contains(&tmp);
    let linkage = cold.get(call + 1..call + 3);
    crate::regalloc::clobbered_by(mf, &cold[call], tmp)
        && cold[..call]
            .iter()
            .all(|m| crate::dagdist::simple(m) && unread(m))
        && linkage.is_some_and(|slots| slots.iter().all(unread))
}

// TRLC-LINKS: REQ-TC-133, REQ-TC-1280
/// Give the loop with its entry jump and head at `(entry, h)` the guarded copy, if it has the
/// shape of a [`Trace`].
fn version(mf: &mut MFunc, pos: &BTreeMap<u32, usize>, (entry, h): (usize, usize)) -> Option<()> {
    let ins = &mf.insts;
    let count = count_at(mf, entry)?;
    let guard = guard_at(ins, h)?;
    let j = *pos.get(&guard.copy)?;
    if j <= h + 5 {
        return None;
    }
    let arm = copy_arm(ins, &guard, j)?;
    let latch = latch_after(ins, &count, (&guard, &arm))?;
    let trace = Trace {
        count,
        guard,
        arm,
        latch,
    };
    let fits =
        trace.streams_apart() && trace.scalars_fit() && trace.keeps_count(&ins[h + 1..h + 4]);
    if !fits || !cold_kills(mf, &ins[h + 5..j], trace.arm.tmp) {
        return None;
    }
    let first = mf.next_label + 1;
    let labels = Labels {
        init: first,
        fast: first + 1,
        fail: first + 2,
        slow: first + 3,
        done: first + 4,
    };
    let code = trace.fast_loop(mf, &labels)?;
    let (end, delayed) = (trace.arm.end, trace.count.delayed);
    mf.next_label = labels.done;
    mf.insts[entry] = MI::Jump(Some(Cc::Lt), labels.init, delayed);
    mf.insts.insert(end + 10, MI::Label(labels.done));
    mf.insts.insert(h + 5, MI::Label(labels.slow));
    mf.insts.extend(code);
    Some(())
}
