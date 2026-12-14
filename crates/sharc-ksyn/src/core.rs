// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The constructive core (docs/design/ksyn.md 5.5): times ([`crate::ims`]), registers
//! ([`crate::color`]), the judges (emitter and evaluator) and the repairs between them; the
//! serial schedule that needs none is the engine's guarantee.

use crate::color::{color, Full, Why};
use crate::desc::Desc;
use crate::ims::{Carry, Ims};
use crate::prep::Ctx;
use crate::rows::{Params, Rows};
use crate::sched::Schedule;
use crate::spill::Spill;

/// A schedule of the core: the settings that give it at its II on the description with
/// the spill rounds applied.
#[derive(Clone, Debug)]
pub struct Hit {
    pub sched: Schedule,
    pub params: Params,
    pub spills: Vec<Vec<Spill>>,
}

/// Why one run gave no schedule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Miss {
    /// No times at this II within the budget (the scheduler's note).
    Times(String),
    Registers(Why),
    /// The addressing ran out of index or modify registers.
    Address(String),
    /// The emitter refused it, or the evaluator timed the loop above the II.
    Judge(String),
    /// A SAT solve hit the wall-clock safety cap: the run fails loudly, no other result
    /// stands in for it (the note).
    Capped(String),
}

/// The note of a run stopped by the wall-clock safety cap; the search fails with it
/// (written to standard error as well) rather than give a result that depends on the
/// machine's speed or load.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Capped(pub String);

impl Capped {
    // TRLC-LINKS: REQ-TC-898
    /// The cap's note, also written to standard error.
    fn loud(note: String) -> Capped {
        eprintln!(
            "sharc-ksyn: error: {note}; the search stops (no result may depend on the machine)"
        );
        Capped(note)
    }
}

impl std::fmt::Display for Capped {
    // TRLC-LINKS: REQ-TC-898
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

/// Repairs tried at one II.
const REPAIRS: usize = 40;
/// Registers of the file the exact times may keep free, one more per register miss.
const HEADROOM: usize = 6;
/// Readers this far apart share a load at first.
const GAP: i32 = 6;

// TRLC-LINKS: REQ-TC-874, REQ-TC-876, REQ-TC-891
/// One run: times, loads, registers, without the judges. The times are tried with the
/// guard's call fixed before the loop end of the second pass, of the first, then free;
/// each with the backward pass first, then by iterative scheduling alone. The first
/// registers miss is the one repaired.
pub fn build(cx: &Ctx, ii: i32, p: &Params) -> Result<Schedule, Miss> {
    build_from(cx, ii, (p, &mut None))
}

// TRLC-LINKS: REQ-TC-874, REQ-TC-876, REQ-TC-891, REQ-TC-906
/// [`build`] with the exact times of the run before a repair (`carry`, with
/// [`Params::warm`]), replaced by this run's.
fn build_from(cx: &Ctx, ii: i32, (p, carry): Run) -> Result<Schedule, Miss> {
    let mut notes = String::new();
    let mut first: Option<Miss> = None;
    if let Some(got) = exact_first(cx, ii, (p, carry)) {
        return got;
    }
    let tries = anchors(cx, ii, p)
        .into_iter()
        .flat_map(|a| [(a, true), (a, false)]);
    for (anchor, backward) in tries {
        match times(Rows::new(cx, p, ii), (anchor, backward)).map(|s| color(&s)) {
            Ok(Ok(sched)) => {
                // iterative times: nothing carried stands for them
                *carry = None;
                return Ok(sched);
            }
            Ok(Err(Why::Capped(note))) => return Err(Miss::Capped(note)),
            Ok(Err(why)) => first = first.or(Some(Miss::Registers(why))),
            Err(note) => notes.push_str(&format!("; {anchor:?}: {note}")),
        }
    }
    Err(first.unwrap_or(Miss::Times(notes)))
}

// TRLC-LINKS: REQ-TC-895, REQ-TC-898
/// The exact times first when the settings give them an effort ([`Params::exact`], SAT
/// conflicts): their run unless it found no times (logged).
fn exact_first(cx: &Ctx, ii: i32, (p, carry): Run) -> Option<Result<Schedule, Miss>> {
    if p.serial || p.exact == 0 {
        return None;
    }
    let got = build_exact_from(cx, ii, (p, carry));
    if let Err(Miss::Times(note)) = &got {
        eprintln!("exact {ii}: {note}");
        return None;
    }
    Some(got)
}

// TRLC-LINKS: REQ-TC-895, REQ-TC-896, REQ-TC-898
/// One run with the exact times (the SAT model of [`crate::ims`] within the run's effort
/// [`Params::exact`], shared by its solves), loads and registers, without the judges.
pub fn build_exact(cx: &Ctx, ii: i32, p: &Params) -> Result<Schedule, Miss> {
    build_exact_from(cx, ii, (p, &mut None))
}

// TRLC-LINKS: REQ-TC-895, REQ-TC-906
/// [`build_exact`] from the times `carry` holds (with [`Params::warm`]); `carry` then holds
/// this run's times.
fn build_exact_from(cx: &Ctx, ii: i32, (p, carry): Run) -> Result<Schedule, Miss> {
    let Some(mut s) = Ims::new(Rows::new(cx, p, ii), None) else {
        return Err(Miss::Times("a recurrence leaves a node no time".into()));
    };
    let warm = carry.take().filter(|_| p.warm);
    let got = exact_runs(&mut s, p, warm.as_ref());
    if p.warm {
        *carry = s.carry();
    }
    got
}

/// The settings of a run and the exact times carried into it and out of it (REQ-TC-906).
type Run<'r> = (&'r Params, &'r mut Option<Carry>);

// TRLC-LINKS: REQ-TC-895, REQ-TC-898
/// The miss of an exact run that found no times, `spent` of its `effort` conflicts spent:
/// the safety cap's, else the last register miss, else the times' note.
fn unsolved(s: &Ims, (spent, effort): (u64, u64), last: Option<Miss>) -> Miss {
    if s.capped {
        return Miss::Capped(s.note.clone());
    }
    let note = format!("{} ({spent} of {effort} conflicts spent)", s.note);
    last.unwrap_or(Miss::Times(note))
}

// TRLC-LINKS: REQ-TC-895, REQ-TC-896, REQ-TC-898, REQ-TC-906
/// The exact times of `s` (from `warm` when given), coloured, with a register more kept
/// free after each miss for want of room.
fn exact_runs(s: &mut Ims, p: &Params, warm: Option<&Carry>) -> Result<Schedule, Miss> {
    let (mut last, mut left) = (None, p.exact);
    for _ in 0..HEADROOM {
        let solved = match warm {
            Some(w) => s.exact_from(&mut left, w),
            None => s.exact(&mut left),
        };
        if !solved {
            return Err(unsolved(s, (p.exact - left, p.exact), last));
        }
        // the solved times as they are: the register bounds hold for them, a sink or hoist
        // after them would lengthen lives past those bounds
        s.split_loads();
        match color(s) {
            Err(why @ (Why::Again(_) | Why::Full(_))) => last = Some(Miss::Registers(why)),
            Err(Why::Capped(note)) => return Err(Miss::Capped(note)),
            got => return got.map_err(Miss::Registers),
        }
        s.tighten();
    }
    Err(last.unwrap_or_else(|| Miss::Times(s.note.clone())))
}

// TRLC-LINKS: REQ-TC-875
/// The times the guard's call is fixed at, in the order tried (`None`: free): before the
/// loop end of the second pass (two stages or more), of the first, free; the serial
/// schedule: free only.
fn anchors(cx: &Ctx, ii: i32, p: &Params) -> Vec<Option<i32>> {
    let tail = cx.m.call_tail() + 1;
    let all = [Some(2 * ii - tail), Some(ii - tail), None];
    let skip = match (p.serial, p.stages < 2) {
        (true, _) => 2,
        (false, one) => usize::from(one),
    };
    all.into_iter().skip(skip).collect()
}

// TRLC-LINKS: REQ-TC-874, REQ-TC-879
/// The times of one run with the guard at `anchor` (the backward pass first when
/// `backward`), the producers sunk and the loads split; the scheduler's note when there are
/// none.
fn times<'c, 'a>(
    rows: Rows<'c, 'a>,
    (anchor, backward): (Option<i32>, bool),
) -> Result<Ims<'c, 'a>, String> {
    let serial = rows.p.serial;
    let Some(mut s) = Ims::new(rows, anchor) else {
        return Err("a recurrence or the anchor leaves a node no time".into());
    };
    if !s.run(backward) {
        return Err(s.note);
    }
    if !serial {
        s.sink();
        s.hoist();
        s.sink();
    }
    s.split_loads();
    Ok(s)
}

// TRLC-LINKS: REQ-TC-877, REQ-TC-783
/// One run with the judges: the schedule emits, the evaluator times its loop at the II and
/// the kernel validates against the description.
fn judged(cx: &Ctx, ii: i32, (p, carry): Run) -> Result<Schedule, Miss> {
    let s = build_from(cx, ii, (p, carry))?;
    let k = crate::emit::emit(cx, &s).map_err(|e| {
        if e.starts_with("out of index") || e.starts_with("out of modify") {
            Miss::Address(e)
        } else {
            Miss::Judge(e)
        }
    })?;
    match crate::timing::steady(cx, &k) {
        Ok(c) if c == i64::from(ii) => {}
        c => {
            return Err(Miss::Judge(format!(
                "the evaluator gives {c:?} per iteration"
            )))
        }
    }
    match crate::validate::validate(cx, &s, &k) {
        Ok(_) => Ok(s),
        Err(e) => Err(Miss::Judge(format!("validation: {e}"))),
    }
}

// TRLC-LINKS: REQ-TC-878, REQ-TC-898
/// The schedule the settings `p` give at `ii` (a cache record's replay; `cx` with the
/// record's spills applied); none, loudly, when the safety cap stopped it.
pub fn replay(cx: &Ctx, ii: i32, p: &Params) -> Option<Schedule> {
    if p.warm {
        // its times came from the runs before it: the record holds them (REQ-TC-906)
        return placed(cx, ii, p);
    }
    match judged(cx, ii, (p, &mut None)) {
        Ok(s) => Some(s),
        Err(Miss::Capped(note)) => {
            Capped::loud(note);
            None
        }
        Err(_) => None,
    }
}

// TRLC-LINKS: REQ-TC-906
/// The schedule of a cache record of a run with carried times: its times placed again,
/// coloured and judged as the run judged them; none when they do not stand.
fn placed(cx: &Ctx, ii: i32, p: &Params) -> Option<Schedule> {
    let mut s = Ims::new(Rows::new(cx, p, ii), None)?;
    if p.times.len() != cx.g.ops.len() || !s.place(&p.times) {
        return None;
    }
    s.split_loads();
    let sched = color(&s).ok()?;
    let k = crate::emit::emit(cx, &sched).ok()?;
    let steady = crate::timing::steady(cx, &k).ok() == Some(i64::from(ii));
    let valid = steady && crate::validate::validate(cx, &sched, &k).is_ok();
    valid.then_some(sched)
}

/// Where the core starts at each II: the settings, and whether each miss is printed.
pub struct Start {
    pub params: Params,
    pub log: bool,
}

/// Its name only: the state is large and holds references to shared data.
impl std::fmt::Debug for Start {
    // TRLC-LINKS: REQ-TC-874, REQ-TC-876, REQ-TC-891
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Start").finish_non_exhaustive()
    }
}

/// The settings and the description rewrites of a run, which the repairs grow.
struct Fix {
    p: Params,
    rounds: Vec<Vec<Spill>>,
}

impl Fix {
    // TRLC-LINKS: REQ-TC-877
    /// The description of `cx` with the rewrites so far.
    fn rewritten(&self, cx: &Ctx) -> Desc {
        crate::spill::apply_rounds(cx.d, &self.rounds)
    }

    // TRLC-LINKS: REQ-TC-877
    /// The schedule found with these settings.
    fn hit(self, sched: Schedule) -> Hit {
        Hit {
            sched,
            params: self.p,
            spills: self.rounds,
        }
    }

    // TRLC-LINKS: REQ-TC-877, REQ-TC-892
    /// The repair of `miss` on the rewritten description `d`: values kept out of packed
    /// instructions, loaded values loaded again, a spill of the first waiting values a
    /// reload can serve (else loads shared less), accesses alone; `false` when none is
    /// left.
    fn repair(&mut self, d: &Desc, miss: &Miss) -> bool {
        match miss {
            Miss::Registers(Why::Apart(vals)) => {
                let before = self.p.apart.len();
                self.p.apart.extend(vals.iter().copied());
                self.p.apart.len() > before
            }
            Miss::Registers(Why::Again(vals)) => {
                self.rounds.push(vals.iter().map(again).collect());
                true
            }
            Miss::Registers(Why::Full(full)) => self.spill(d, full),
            Miss::Address(e) => self.fewer_pairs(crate::addr::Shortfall::parse(e)),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-877, REQ-TC-890, REQ-TC-899
    /// The repair of an addressing miss, by what the emitter counted (`short`): at the first,
    /// the accesses of places at producer-given offsets that need an index register of
    /// their own are limited to the registers those places held less what the other
    /// places were short ([`Params::pairs`]); at each further miss the limit goes down by
    /// the registers short (one when the miss gives no count); at limit 0 (every such
    /// access bare) every access goes alone, then without compute beside it; `false` when
    /// none is left.
    fn fewer_pairs(&mut self, short: Option<crate::addr::Shortfall>) -> bool {
        if self.p.alone == 0 {
            let next = match (self.p.pairs, short) {
                (None, Some(s)) => s.held.saturating_sub(s.others),
                (None, None) => 0,
                (Some(0), _) => {
                    self.p.pairs = None;
                    self.p.alone = 2;
                    return true;
                }
                (Some(k), s) => k.saturating_sub(s.map_or(1, |s| s.short().max(1))),
            };
            self.p.pairs = Some(next);
            return true;
        }
        if self.p.alone < 3 {
            self.p.alone += 1;
            return true;
        }
        false
    }

    // TRLC-LINKS: REQ-TC-877, REQ-TC-872
    /// A spill round of as many of the waiting values as are too many (those not spilled
    /// yet), else (loaded values wait too) loads shared less; `false` when neither is left.
    /// The serial schedule first loads the waiting loaded values again.
    fn spill(&mut self, d: &Desc, full: &Full) -> bool {
        let before = self.p.refresh.len();
        if self.p.serial {
            self.p.refresh.extend(full.loads.iter().copied());
        }
        if self.p.refresh.len() > before {
            return true;
        }
        let spilled = |v: &usize| self.rounds.iter().flatten().any(|s| s.val == *v);
        let pick: Vec<Spill> = full
            .vals
            .iter()
            .filter(|v| !spilled(v) && spillable(d, **v))
            .take(full.over.max(1))
            .map(|&val| Spill {
                val,
                direct: Vec::new(),
                again: false,
                remat: false,
            })
            .collect();
        if !pick.is_empty() {
            self.rounds.push(pick);
            return true;
        }
        let shrink = !full.loads.is_empty() && self.p.gap > 0;
        self.p.gap /= if shrink { 2 } else { 1 };
        shrink
    }
}

// TRLC-LINKS: REQ-TC-892
/// The second load of a loaded value, its `direct` statements keeping the first.
fn again((val, direct): &(usize, Vec<usize>)) -> Spill {
    Spill {
        val: *val,
        direct: direct.clone(),
        remat: false,
        again: true,
    }
}

// TRLC-LINKS: REQ-TC-877
/// Whether a spill of `v` shortens its wait: a spill may store it and a statement reads it
/// where a reload may stand in.
fn spillable(d: &Desc, v: usize) -> bool {
    let Some(at) = crate::spill::def_stmt(d, v) else {
        return false;
    };
    d.stmts[at + 1..]
        .iter()
        .any(|s| crate::spill::renamable(d, s, v))
}

// TRLC-LINKS: REQ-TC-874, REQ-TC-877, REQ-TC-898
/// The core at `ii` from `start`: run, judge, repair and run again until a
/// schedule stands or no repair is left. Each run (repair round) has its own effort; `Err`
/// when the wall-clock safety cap stopped a run.
pub fn at_ii(cx: &Ctx, ii: i32, start: &Start) -> Result<Option<Hit>, Capped> {
    let mut fix = Fix {
        p: start.params.clone(),
        rounds: Vec::new(),
    };
    let mut carry = None;
    for _ in 0..REPAIRS {
        let d = fix.rewritten(cx);
        let rcx = Ctx::rewritten(&d, cx.orig, cx.m);
        let t0 = std::time::Instant::now();
        let c = if fix.rounds.is_empty() { cx } else { &rcx };
        let miss = match judged(c, ii, (&fix.p, &mut carry)) {
            Ok(sched) => {
                // a warm run's times came from the runs before it: the record keeps them
                fix.p.times = carry.as_ref().map_or_else(Vec::new, Carry::times);
                return Ok(Some(fix.hit(sched)));
            }
            Err(Miss::Capped(note)) => return Err(Capped::loud(note)),
            Err(m) => m,
        };
        if start.log {
            eprintln!("core {ii}: {miss:?} ({} ms)", t0.elapsed().as_millis());
        }
        if !fix.repair(&d, &miss) {
            return Ok(None);
        }
    }
    Ok(None)
}

// TRLC-LINKS: REQ-TC-874
/// The settings the core starts from with `stages` iterations in flight and the exact times
/// phase's effort `exact` per run (SAT conflicts; 0 off).
pub fn params(stages: i32, exact: u64) -> Params {
    Params {
        gap: GAP,
        stages: stages.max(1),
        exact,
        ..Params::default()
    }
}

// TRLC-LINKS: REQ-TC-872
/// The settings of the serial schedule.
pub fn serial_params() -> Params {
    Params {
        serial: true,
        stages: 1,
        ..Params::default()
    }
}

// TRLC-LINKS: REQ-TC-872
/// The serial length of `cx`'s description: the instructions of its statements one per
/// instruction in program order with their gaps (before the spills its registers need),
/// every access alone in its instruction without compute (REQ-TC-890), so that it may
/// ride by any offset.
pub fn serial_length(cx: &Ctx) -> Option<i32> {
    let p = Params {
        alone: 3,
        ..serial_params()
    };
    length(cx, &p)
}

// TRLC-LINKS: REQ-TC-872
/// The length of the serial schedule of `cx` with the settings `p`.
fn length(cx: &Ctx, p: &Params) -> Option<i32> {
    let wide = 8 * cx.g.ops.len() as i32 + 64;
    let mut s = Ims::new(Rows::new(cx, p, wide), None)?;
    s.run(false)
        .then(|| s.rows.t.iter().flatten().map(|t| t + 1).max().unwrap_or(1))
}

// TRLC-LINKS: REQ-TC-872, REQ-TC-898
/// The serial schedule: the guarantee's schedule. Each round takes the serial length of
/// the description with the rewrites so far and tries the IIs from it up (the loop-carried
/// latencies and the call's place before the loop end need a few instructions more); a
/// miss that is not of the times is repaired and the next round follows. `Err` when the
/// wall-clock safety cap stopped a run.
pub fn serial(cx: &Ctx, log: bool) -> Result<Option<Hit>, Capped> {
    let mut fix = Fix {
        p: serial_params(),
        rounds: Vec::new(),
    };
    for _ in 0..4 * REPAIRS {
        let d = fix.rewritten(cx);
        let rcx = Ctx::rewritten(&d, cx.orig, cx.m);
        let c = if fix.rounds.is_empty() { cx } else { &rcx };
        let Some(len) = length(c, &fix.p) else {
            return Ok(None);
        };
        let miss = match serial_at(c, len, &fix.p) {
            Ok(sched) => return Ok(Some(fix.hit(sched))),
            Err(Miss::Capped(note)) => return Err(Capped::loud(note)),
            Err(m) => m,
        };
        if log {
            eprintln!("serial {len}: {miss:?}");
        }
        if !fix.repair(&d, &miss) {
            return Ok(None);
        }
    }
    Ok(None)
}

// TRLC-LINKS: REQ-TC-872
/// The serial schedule of `c` at the first II from its length `len` up where one stands;
/// the first miss that is not of the times, else the last.
fn serial_at(c: &Ctx, len: i32, p: &Params) -> Result<Schedule, Miss> {
    let mut miss = Miss::Times(String::new());
    for ii in len..=len + SERIAL_PAD {
        miss = match judged(c, ii, (p, &mut None)) {
            Ok(sched) => return Ok(sched),
            Err(m) => m,
        };
        if !matches!(miss, Miss::Times(_)) {
            break;
        }
    }
    Err(miss)
}

/// Instructions past the serial length the serial schedule tries.
const SERIAL_PAD: i32 = 16;
