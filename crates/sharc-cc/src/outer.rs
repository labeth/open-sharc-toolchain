// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Pair independent rows after allocating the scalar path. A pair with a
//! different tag or an exceptional arithmetic operand replays both rows.

use crate::mir::{Addr, Cc, Comp, Imm, MFunc, Op1, Op2, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};
use Reg::{I, M, R};
mod lanes;

struct Rows {
    start: usize,
    end: usize,
    count: u16,
    tags: Reg,
    expected: Reg,
    active: Vec<MI>,
}

// TRLC-LINKS: REQ-TC-054
fn rows(mf: &MFunc, start: usize) -> Option<Rows> {
    let code = &mf.insts;
    let MI::Do(n, end_label) = code[start] else {
        return None;
    };
    let MI::Li(r, Imm::Num(count @ 16..=65535)) = code[start.checked_sub(1)?] else {
        return None;
    };
    if n != r || count % 2 != 0 || mf.no_pipeline.contains(&end_label) {
        return None;
    }
    let end = start
        + code[start..]
            .iter()
            .position(|m| *m == MI::LoopEnd(end_label))?;
    let body = &code[start + 1..end];
    let labels: BTreeSet<_> = body
        .iter()
        .filter_map(|m| match m {
            MI::Label(l) => Some(*l),
            _ => None,
        })
        .collect();
    if code[..start]
        .iter()
        .chain(&code[end..])
        .any(|m| matches!(m, MI::Jump(_, l, _) if labels.contains(l)))
    {
        return None;
    }
    let mut head = body;
    while let [MI::Label(_), MI::Jump(None, t, false), MI::Label(l), ..] = head {
        if t != l {
            return None;
        }
        head = &head[2..];
    }
    let [MI::Label(_), MI::Ld(tag, false, Addr::Off(tags, 0)), MI::Comp(None, Comp::CompU(a, expected)), MI::Jump(Some(Cc::Ne), cold, false), MI::Jump(None, hot, false), MI::Label(l), ..] =
        head
    else {
        return None;
    };
    if tag != a
        || hot != l
        || tag == expected
        || !mf
            .data_syms
            .contains_key(&crate::ptr_roots::root(mf, *tags)?)
    {
        return None;
    }
    let split = head.iter().position(|m| m == &MI::Label(*cold))?;
    let MI::Jump(None, latch, false) = *head.get(split.checked_sub(1)?)? else {
        return None;
    };
    let join = head.iter().position(|m| m == &MI::Label(latch))?;
    if split <= 5 || join <= split {
        return None;
    }
    let tail = &head[join..];
    if !tail[1..]
        .iter()
        .all(|m| matches!(m, MI::Modify(d, s, _) if d == s))
        || !tail.contains(&MI::Modify(*tags, *tags, 1))
    {
        return None;
    }
    // The cold arm must be a forward skip. In particular, a loop with two
    // different reductions selected by the tag is not a single hot trace.
    for (k, m) in head[split..join].iter().enumerate() {
        match m {
            MI::Label(_) | MI::Comp(None, Comp::CompU(..)) => (),
            // An unsigned bypass test against zero uses PASS instead of COMPU.
            // The liveness check below also covers its result register.
            MI::Comp(None, Comp::Op1(Op1::Pass, Reg::V(_), _)) => (),
            MI::Ld(_, _, Addr::Off(p, 0)) if p == tags => (),
            MI::Jump(_, t, false) if head[split + k + 1..=join].contains(&MI::Label(*t)) => (),
            _ => return None,
        }
    }
    let cursors: BTreeSet<_> = tail[1..].iter().flat_map(|m| m.defs_uses().0).collect();
    if cursors.len() != tail.len() - 1 {
        return None;
    }
    let live = crate::slp_tv::live_after(mf, start);
    let after = crate::slp_tv::live_after(mf, end);
    // Only cursor increments cross iterations or escape the loop.
    if head[..join]
        .iter()
        .flat_map(|m| m.defs_uses().0)
        .any(|r| cursors.contains(&r) || live.contains(&r) || after.contains(&r))
    {
        return None;
    }
    // Each tag is read before any branch on that row. No write may alias
    // a future tag, and no path may change the stride or comparison value.
    for m in body {
        match m {
            MI::St(_, _, Addr::Off(p, _)) if crate::ptr_roots::apart(mf, *p, *tags) => {}
            MI::Jump(_, t, false) if labels.contains(t) => {}
            MI::Li(..)
            | MI::Ld(..)
            | MI::Mov(..)
            | MI::Comp(..)
            | MI::Do(..)
            | MI::LoopEnd(..)
            | MI::Label(_)
            | MI::Nop
            | MI::Loc(..)
            | MI::Modify(..)
            | MI::Bit("CLR" | "SET", crate::mir::Sys::Mode1, 0x10000) => {}
            _ => return None,
        }
        let defs = m.defs_uses().0;
        if defs.contains(expected) || defs.contains(&n) {
            return None;
        }
    }
    let active: Vec<_> = head[5..split].iter().chain(tail).cloned().collect();
    if !active.iter().any(|m| matches!(m, MI::Do(..)))
        || active.iter().any(|m| m.defs_uses().1.contains(tag))
    {
        return None;
    }
    Some(Rows {
        start,
        end,
        count: count as u16,
        tags: *tags,
        expected: *expected,
        active,
    })
}

// TRLC-LINKS: REQ-TC-054
fn constant(mf: &MFunc, r: Reg) -> Option<u32> {
    let mut defs = mf.insts.iter().filter(|m| m.defs_uses().0.contains(&r));
    let MI::Li(_, Imm::Num(n)) = defs.next()? else {
        return None;
    };
    defs.next().is_none().then_some(*n)
}

// TRLC-LINKS: REQ-TC-054
fn bus(p: Reg) -> bool {
    matches!(p, I(8..=15))
}

// TRLC-LINKS: REQ-TC-054
// Only pay for per-pair dispatch where the producer fills the tag array
// uniformly. This is a cost hint, never a substitute for the runtime test.
fn uniform_fill(base: &MFunc, rows: &Rows) -> Option<()> {
    let root = crate::ptr_roots::root(base, rows.tags)?;
    let mut found = false;
    for (k, m) in base.insts.iter().enumerate() {
        let MI::St(value, _, Addr::Off(p, off)) = *m else {
            continue;
        };
        if crate::ptr_roots::root(base, p).as_ref() != Some(&root) {
            continue;
        }
        if found
            || k >= rows.start
            || off != 0
            || constant(base, value)? != constant(base, rows.expected)?
        {
            return None;
        }
        let h = base.insts[..k]
            .iter()
            .rposition(|m| matches!(m, MI::Do(..)))?;
        let MI::Do(r, l) = base.insts[h] else {
            return None;
        };
        if constant(base, r)? != u32::from(rows.count) {
            return None;
        }
        let end = k + base.insts[k..rows.start]
            .iter()
            .position(|m| *m == MI::LoopEnd(l))?;
        if !base.insts[k..end].contains(&MI::Modify(p, p, 1))
            || base.insts[k..end]
                .iter()
                .any(|m| matches!(m, MI::Jump(..) | MI::Label(_) | MI::LoopEnd(_)))
        {
            return None;
        }
        found = true;
    }
    found.then_some(())
}

// TRLC-LINKS: REQ-TC-054
// Compare the shortest active scalar path (skip the initial tag branch)
// against both lane guards and the complete unbundled paired schedule.
fn scalar_cost(body: &[MI], restore: &[MI]) -> Option<usize> {
    let mut costs = vec![0usize; body.len() + 1];
    let mut labels = BTreeMap::new();
    let first = body
        .iter()
        .position(|m| matches!(m, MI::Jump(Some(_), ..)))?;
    for (k, m) in body.iter().enumerate().rev() {
        let next = costs[k + 1];
        costs[k] = match *m {
            MI::Label(l) | MI::LoopEnd(l) => {
                labels.insert(l, k);
                next
            }
            MI::Loc(..) => next,
            MI::Jump(None, l, false) => costs[*labels.get(&l)?],
            MI::Jump(Some(_), l, false) if k != first => next.min(costs[*labels.get(&l)?]),
            MI::Do(r, l) => {
                let n = match r {
                    Reg::LoopImm(n) => usize::from(n),
                    _ => body[..k]
                        .iter()
                        .rev()
                        .take_while(|m| !matches!(m, MI::Label(_)))
                        .chain(restore)
                        .find(|m| m.defs_uses().0.contains(&r))
                        .and_then(|m| match m {
                            MI::Li(_, Imm::Num(n @ 1..=65535)) => Some(*n as usize),
                            _ => None,
                        })?,
                };
                let tail = costs[*labels.get(&l)?];
                tail + next.checked_sub(tail)?.checked_mul(n)? + 1
            }
            _ => next + 1,
        };
    }
    Some(costs[0])
}

// TRLC-LINKS: REQ-TC-054
fn versioned(module: &sir::Module, base: &MFunc, mf: &mut MFunc, rows: Rows) -> Option<()> {
    uniform_fill(base, &rows)?;
    let MI::LoopEnd(label) = base.insts[rows.end] else {
        return None;
    };
    let start = mf
        .insts
        .iter()
        .position(|m| matches!(m,MI::Do(_,l) if *l==label))?;
    let end = mf.insts.iter().position(|m| *m == MI::LoopEnd(label))?;
    let mut streams = BTreeMap::new();
    let mut roots = BTreeSet::new();
    let mut advance = vec![];
    let mut strides = BTreeSet::new();
    for m in rows.active.iter().rev() {
        let MI::Modify(v, _, step) = *m else { break };
        let MI::Modify(p, q, n) = mf.insts[end.checked_sub(1 + advance.len())?] else {
            return None;
        };
        if p != q
            || n != step
            || !(1..=32767).contains(&n)
            || !strides.insert(n)
            || !matches!(p, I(0..=5 | 8..=15))
        {
            return None;
        }
        let root = crate::ptr_roots::root(base, v)?;
        let g = module.globals.iter().find(|g| g.name == root)?;
        if !base.data_syms.contains_key(&root)
            || g.wide
            || g.words < n as u32 * rows.count as u32
            || !roots.insert(root.clone())
        {
            return None;
        }
        // A fresh base for each execution, not an offset into a larger array.
        let mut defs = base
            .insts
            .iter()
            .filter(|m| m.defs_uses().0.contains(&v) && **m != MI::Modify(v, v, n));
        let MI::Mov(None, _, s) = defs.next()? else {
            return None;
        };
        if !base.insts[..rows.start]
            .iter()
            .rev()
            .take_while(|m| {
                matches!(
                    m,
                    MI::Li(..) | MI::Mov(None, ..) | MI::Jump(None, ..) | MI::Label(_)
                )
            })
            .any(|m| *m == MI::Mov(None, v, *s))
        {
            return None;
        }
        if defs.next().is_some()
            || base
                .insts
                .iter()
                .filter(|m| m.defs_uses().0.contains(s))
                .any(|m| *m != MI::Li(*s, Imm::Sym(root.clone(), 0)))
        {
            return None;
        }
        streams.insert(v, (p, n));
        advance.push(MI::Modify(p, p, 2 * n));
    }
    let body = mf.insts.get(start + 1..end.checked_sub(advance.len())?)?;
    if streams.values().map(|s| s.0).collect::<BTreeSet<_>>().len() != advance.len() {
        return None;
    }
    if body.iter().any(|m| {
        m.defs_uses()
            .0
            .iter()
            .any(|d| streams.values().any(|(p, _)| d == p))
    }) {
        return None;
    }
    let live = crate::slp_tv::live_after(mf, start);
    // LoopEnd itself has two successors. Inspect just the exit edge.
    mf.insts.insert(end + 1, MI::Nop);
    let after = crate::slp_tv::live_after(mf, end + 1);
    mf.insts.remove(end + 1);
    if crate::regalloc::loop_depths(mf)[start] > 1 {
        return None;
    }
    let scalar = mf.insts[start + 1..=end].to_vec();
    let mut free = (8..16)
        .rev()
        .map(I)
        .filter(|r| !streams.values().any(|(p, _)| p == r))
        .collect::<Vec<_>>();
    free.sort_by_key(|r| live.contains(r));
    let scratch: [Reg; 4] = free.get(..4)?.try_into().ok()?;
    let mut restore = vec![];
    let mut save = vec![];
    let mut reload = vec![];
    for &r in live.union(&after) {
        if !matches!(r, R(_) | M(12)) && !scratch.contains(&r) {
            continue;
        }
        if after.contains(&r) && scalar.iter().any(|m| m.defs_uses().0.contains(&r)) {
            return None;
        }
        let init = mf.insts[..start]
            .iter()
            .rev()
            .take_while(|m| matches!(m, MI::Li(..)))
            .find(|m| m.defs_uses().0.contains(&r));
        let recover = if let Some(init) = init {
            init.clone()
        } else {
            if scalar.iter().any(|m| m.defs_uses().0.contains(&r)) {
                return None;
            }
            let addr = Addr::Slot(mf.slot(1), 0);
            save.push(MI::St(r, false, addr.clone()));
            MI::Ld(r, false, addr)
        };
        if scalar.iter().any(|m| m.defs_uses().1.contains(&r)) {
            restore.push(recover.clone());
        }
        if after.contains(&r) {
            reload.push(recover)
        }
    }
    let (tags, _) = *streams.get(&rows.tags)?;
    let expected = constant(base, rows.expected)?;
    let fail = mf.new_label();
    let done = mf.new_label();
    let fast = mf.new_label();
    let skip = mf.new_label();
    let finish = mf.new_label();
    let mut out = save;
    out.extend([
        MI::Do(Reg::LoopImm(rows.count / 2), finish),
        MI::SimdOn(vec![], 0),
        MI::Ld(R(0), bus(tags), Addr::Off(tags, 0)),
        MI::Li(R(1), Imm::Num(expected)),
        MI::Comp(None, Comp::CompU(R(0), R(1))),
        // SIMD jumps require both lanes. Neither branch fires for a mixed
        // pair. Only those pairs and arithmetic fixups need scalar replay.
        MI::Jump(Some(Cc::Eq), fast, false),
        MI::Jump(Some(Cc::Ne), skip, false),
        MI::Label(fail),
        MI::SimdOff(0),
    ]);
    let cost = scalar_cost(&scalar, &restore)?;
    out.extend(restore);
    out.push(MI::Do(Reg::LoopImm(2), label));
    out.extend(scalar);
    let latch = mf.new_label();
    out.extend([
        MI::Jump(None, done, false),
        MI::Label(skip),
        MI::SimdOff(0),
        MI::Jump(None, latch, false),
        MI::Label(fast),
        MI::Li(M(12), Imm::Num(2)),
    ]);
    let hot = out.len();
    lanes::emit(base, mf, &rows, &streams, scratch, fail, &mut out)?;
    out.push(MI::Label(latch));
    out.extend(advance);
    // Include mode latency, tag test, taken jumps and latch padding.
    let mut paired = out.len() - hot + 24;
    for (i, m) in out.iter().enumerate().skip(hot) {
        if let MI::Do(Reg::LoopImm(n), l) = *m {
            let size = out[i + 1..].iter().position(|m| *m == MI::LoopEnd(l))?;
            paired += size * (usize::from(n) - 1);
        }
    }
    // Leave headroom for DAG stalls and the extra frame saves.
    if paired * 10 >= 18 * cost {
        return None;
    }
    out.extend([
        MI::Label(done),
        MI::Nop,
        MI::Nop,
        MI::Nop,
        MI::LoopEnd(finish),
    ]);
    out.extend(reload);
    mf.insts.splice(start..=end, out);
    Some(())
}

// TRLC-LINKS: REQ-TC-054
pub(super) fn version(
    module: &sir::Module,
    base: &MFunc,
    mf: &mut MFunc,
    used: &mut BTreeSet<Reg>,
) {
    if mf.opt_size
        || mf.external_code
        || mf.interrupt
        || !crate::target::five_stage()
        || !mf.circ.is_empty()
    {
        return;
    }
    if !module.funcs.iter().any(|f| {
        f.name == base.name
            && f.attrs.simd()
            && !f.attrs.no_version
            && !f.attrs.no_unroll
            && !f.attrs.no_pipeline
            && !f.attrs.wcet_safe
            && !f.values.contains(&sir::Type::F40)
    }) {
        return;
    }
    for start in (0..base.insts.len()).rev() {
        let Some(plan) = rows(base, start) else {
            continue;
        };
        let mut trial = mf.clone();
        if versioned(module, base, &mut trial, plan).is_some() {
            used.extend(trial.insts.iter().flat_map(|m| m.defs_uses().0));
            *mf = trial;
            return;
        }
    }
}
