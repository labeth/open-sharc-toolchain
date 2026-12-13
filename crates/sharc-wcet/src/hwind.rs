// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! Index registers that a straight-line hardware counter loop steps by a constant (pointer
//! walks such as `PM(I12, 1) = R1` filling a local array).
//!
//! Widening alone sends such a pointer to an open offset range after a few iterations, and a
//! store through an open range into the frame clears every tracked word above the array's
//! base (`State::store_frame`): spill slots placed above the array (sharc-cc's hot-first frame
//! layout) lose the loop counts and pointers they hold. The loop count bounds the walk
//! instead: with LCNTR in `c0..=c1` (`c0 >= 1`) at the DO, the top of iteration `k`
//! (`0 <= k < c`) sees `I = I0 + k * d`, so every top value lies in `I0 + [0, (c1 - 1) * d]`
//! and the entry of the body instruction at `top + j` in `I0 + [0, (c1 - 1) * d] + off_j`.
//!
//! The step `d` and the offsets `off_j` come from a symbolic run of the body (every I
//! register a placeholder for its value at the top) from a loop-carried state that one more
//! iteration does not change, so they hold in every iteration. Only bodies without control
//! flow qualify (no branch, call, return, DO, sequencer register write or PC/loop stack
//! operation): each instruction then runs exactly once per iteration, in order, and the top
//! is reached only from the DO and the loop end.

use crate::explore::{decode_at, HwLoop, Key};
use crate::state::State;
use crate::val::{Base, Val};
use crate::Analyzer;
use sharc_isa::{Insn, Kind, MoveReg, Ureg};
use std::sync::Arc;

/// Call depth of the symbolic run's placeholders (real call depths stop at 251).
const PROBE: u8 = u8::MAX;
/// Longest loop body examined (instructions).
const MAX_BODY: u32 = 256;
/// Symbolic runs before the loop-carried state must be stable.
const MAX_PASSES: usize = 4;

/// An induction register of a loop body: (I register, offsets per instruction and the step).
type Walk = (u8, Arc<[i64]>);

/// An index register a hardware loop steps by a constant, while that loop runs.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct HwInd {
    /// The loop's DO.
    pub do_pc: u32,
    /// The I register (0-15).
    pub reg: u8,
    /// Its values at the loop top over all iterations.
    pub top: Val,
    /// Its offset from the iteration's top value at the entry of each body instruction
    /// (index `pc - top`; the last entry is the step per iteration).
    pub offs: Arc<[i64]>,
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-116
/// The facts of two states joined: those both have for the same loop and register (`f`
/// joins the top values).
pub fn join(a: &[HwInd], b: &[HwInd], f: &dyn Fn(Val, Val) -> Val) -> Vec<HwInd> {
    a.iter()
        .filter_map(|x| {
            let y = b
                .iter()
                .find(|y| (y.do_pc, y.reg) == (x.do_pc, x.reg) && y.offs == x.offs)?;
            Some(HwInd {
                top: f(x.top, y.top),
                ..x.clone()
            })
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-116
/// The state `s` entering the top of the loop a DO pushed (`key`): the loop's induction
/// registers recorded from their values at the first top and the loop count.
pub fn enter(an: &Analyzer, key: &Key, s: &mut State) {
    let Key::Insn(_, ctx) = key else { return };
    let Some(l) = ctx.loops.last() else { return };
    s.hw.retain(|f| f.do_pc != l.do_pc);
    let Val::Int(c0, c1) = s.lcntr else { return };
    if !l.counter || c0 < 1 {
        return;
    }
    let Some(walks) = probe(an, l, s) else { return };
    for (reg, offs) in walks {
        let d = offs[offs.len() - 1];
        let Some(span) = d.checked_mul(c1 - 1).filter(|_| d != 0) else {
            continue;
        };
        let top = s.i[reg as usize].plus(Val::range(span.min(0), span.max(0)));
        if top != Val::Top {
            s.hw.push(HwInd {
                do_pc: l.do_pc,
                reg,
                top,
                offs,
            });
        }
    }
    s.hw.sort();
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-116
/// State `s` arriving at node `key`: facts of loops that are no longer active dropped, and
/// in a loop body every induction register narrowed to its values at that instruction (the
/// widening of a join cannot take it past them).
pub fn fit(key: &Key, s: &mut State) {
    let (pc, loops): (u32, &[HwLoop]) = match key {
        Key::Insn(pc, c) => (*pc, &c.loops),
        Key::Call(_, _, c) => (u32::MAX, &c.loops),
        Key::Exit => (u32::MAX, &[]),
    };
    s.hw.retain(|f| loops.iter().any(|l| l.do_pc == f.do_pc));
    for f in s.hw.clone() {
        let Some(l) = loops.iter().find(|l| l.do_pc == f.do_pc) else {
            continue;
        };
        if (l.top..=l.end).contains(&pc) {
            let at = f.top.plus(Val::int(f.offs[(pc - l.top) as usize]));
            s.i[f.reg as usize] = narrow(s.i[f.reg as usize], at);
        }
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-116
/// `v` narrowed by the invariant `h` (both over-approximate the register): their
/// intersection when comparable, else `h`.
fn narrow(v: Val, h: Val) -> Val {
    let cut = |(a, b): (i64, i64), (c, d): (i64, i64)| {
        let (lo, hi) = (a.max(c), b.min(d));
        (lo <= hi).then_some((lo, hi))
    };
    match (v, h) {
        (Val::Int(a, b), Val::Int(c, d)) => cut((a, b), (c, d)).map(|(lo, hi)| Val::Int(lo, hi)),
        (Val::Rel(x, a, b), Val::Rel(y, c, d)) if x == y => {
            cut((a, b), (c, d)).map(|(lo, hi)| Val::Rel(x, lo, hi))
        }
        _ => None,
    }
    .unwrap_or(h)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-116
/// The induction registers of loop `l` entered with state `s`: (register, offsets per body
/// instruction and the step). None: the body does not qualify or the run does not settle.
fn probe(an: &Analyzer, l: &HwLoop, s: &State) -> Option<Vec<Walk>> {
    let len = l.end.checked_sub(l.top)? + 1;
    if len > MAX_BODY {
        return None;
    }
    let body = (l.top..=l.end)
        .map(|pc| decode_at(an, pc).ok().filter(straight))
        .collect::<Option<Vec<Insn>>>()?;
    let mut start = scrub(s);
    for _ in 0..MAX_PASSES {
        let (offs, end) = run(an, (&body, l.top), &start);
        let next = settle(&start, &end);
        if next == start {
            return Some(offs);
        }
        start = next;
    }
    None
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-116
/// One symbolic iteration from `start` (I registers replaced by placeholders): the registers
/// whose offset from their top value is a known constant at every instruction, and the state
/// at the end.
fn run(an: &Analyzer, (body, top): (&[Insn], u32), start: &State) -> (Vec<Walk>, State) {
    let mut p = start.clone();
    for r in 0..16u8 {
        p.i[r as usize] = Val::Rel(Base::EntryR(PROBE, 16 + r), 0, 0);
    }
    let mut offs: Vec<Option<Vec<i64>>> = vec![Some(vec![]); 16];
    for (k, insn) in body.iter().enumerate() {
        record(&p, &mut offs);
        let pc = top + k as u32;
        let mut x = p.clone();
        let acc = x.exec(insn, pc, &an.facts);
        // a store through a placeholder may hit any frame word
        if acc
            .iter()
            .any(|a| a.write && !matches!(a.addr, Val::Rel(Base::Stack, ..)))
        {
            x.stack.clear();
        }
        p = if insn.cond.is_true() {
            x
        } else {
            x.join(&p, false)
        };
    }
    record(&p, &mut offs);
    let walks = offs
        .into_iter()
        .enumerate()
        .filter_map(|(r, o)| Some((r as u8, Arc::from(o?))))
        .collect();
    (walks, p)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-116
/// Appends each I register's offset from its placeholder (None once it is not one).
fn record(p: &State, offs: &mut [Option<Vec<i64>>]) {
    for (r, o) in offs.iter_mut().enumerate() {
        let off = match p.i[r] {
            Val::Rel(Base::EntryR(PROBE, x), a, b) if x as usize == 16 + r && a == b => Some(a),
            _ => None,
        };
        *o = o.take().zip(off).map(|(mut v, a)| {
            v.push(a);
            v
        });
    }
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-116
/// The loop-carried state for the next symbolic run: `start` joined with the `end` of a run,
/// every value an iteration changed unknown (so the runs settle after a few passes).
fn settle(start: &State, end: &State) -> State {
    let mut t = scrub(&start.join(end, false));
    let keep = |v: &mut Val, old: Val| {
        if *v != old {
            *v = Val::Top;
        }
    };
    for (a, b) in [
        (&mut t.r, &start.r),
        (&mut t.i, &start.i),
        (&mut t.m, &start.m),
        (&mut t.l, &start.l),
        (&mut t.b, &start.b),
    ] {
        a.iter_mut().zip(b.iter()).for_each(|(v, o)| keep(v, *o));
    }
    keep(&mut t.lcntr, start.lcntr);
    t.stack.retain(|k, v| start.stack.get(k) == Some(v));
    t
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-116
/// `s` without facts and without placeholders of the symbolic run (a value from the previous
/// iteration's top is not one of this iteration's).
fn scrub(s: &State) -> State {
    let mut t = s.clone();
    t.hw.clear();
    let clean = |v: &mut Val| {
        if matches!(v, Val::Rel(Base::EntryR(PROBE, _), ..)) {
            *v = Val::Top;
        }
    };
    for a in [&mut t.r, &mut t.i, &mut t.m, &mut t.l, &mut t.b] {
        a.iter_mut().for_each(clean);
    }
    clean(&mut t.lcntr);
    t.stack
        .retain(|_, v| !matches!(v, Val::Rel(Base::EntryR(PROBE, _), ..)));
    t.flags = None;
    t
}

/// Sequencer registers whose write changes the control flow.
const SEQ: [Ureg; 5] = [
    Ureg::PC,
    Ureg::PCSTK,
    Ureg::PCSTKP,
    Ureg::LADDR,
    Ureg::CURLCNTR,
];

// TRLC-LINKS: REQ-TC-110, REQ-TC-116
/// An instruction that continues with the next one: no branch, call, return, DO, IDLE,
/// RFRAME, PC/loop stack operation or sequencer register write.
fn straight(insn: &Insn) -> bool {
    let ok = match insn.kind {
        Kind::Plain | Kind::Swap { .. } | Kind::Modify { .. } | Kind::Nop | Kind::Bit { .. } => {
            true
        }
        Kind::UregMove { dst, .. } | Kind::LoadImm { dst, .. } => !SEQ.contains(&dst),
        Kind::Stack(st) => !flow_stack(st),
        _ => false,
    };
    ok && !loads_seq(insn)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-116
/// A push or pop of the PC or loop stack.
fn flow_stack(st: sharc_isa::insn::StackOps) -> bool {
    [st.push_loop, st.pop_loop, st.push_pc, st.pop_pc].contains(&true)
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-116
/// A data move that loads a sequencer register.
fn loads_seq(insn: &Insn) -> bool {
    let seq = |m: &sharc_isa::Move| matches!(m.reg, MoveReg::Reg(u) if SEQ.contains(&u));
    insn.mv.iter().flatten().any(|m| !m.write && seq(m))
}
