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
/// Registers of each role group the exact times' bounds may keep free (REQ-TC-909).
const GHEAD: u8 = 3;
/// Registers of the file the exact times' bounds may keep free beyond the first, for the
/// second loads offered (REQ-TC-909).
const FHEAD: u8 = 3;
/// Maximum values added to `Params::apart` in a single `Params::swing` repair round.
const SWING_APART_BATCH: usize = 2;

// TRLC-LINKS: REQ-TC-874, REQ-TC-876, REQ-TC-891
/// One run: times, loads, registers, without the judges. The times are tried with the
/// guard's call fixed before the loop end of the second pass, of the first, then free;
/// each with the backward pass first, then by iterative scheduling alone. The first
/// registers miss is the one repaired.
pub fn build(cx: &Ctx, ii: i32, p: &Params) -> Result<Schedule, Miss> {
    build_from(cx, (ii, false), (p, &mut None))
}

// TRLC-LINKS: REQ-TC-874, REQ-TC-876, REQ-TC-891, REQ-TC-906, REQ-TC-911
/// [`build`] with the exact times of the run before a repair (`carry`, with
/// [`Params::warm`]), replaced by this run's. With [`Params::swing`], uses the cone-wave
/// swing scheduler instead of the exact phase and iterative times.
fn build_from(cx: &Ctx, (ii, log): (i32, bool), (p, carry): Run) -> Result<Schedule, Miss> {
    if let Some(got) = fast_first(cx, (ii, log), (p, carry)) {
        return got;
    }
    let mut notes = String::new();
    let mut first: Option<Miss> = None;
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

// TRLC-LINKS: REQ-TC-906, REQ-TC-911
/// Run the swing or exact phase before falling back to iterative modulo scheduling.
fn fast_first(cx: &Ctx, (ii, log): (i32, bool), (p, carry): Run) -> Option<Result<Schedule, Miss>> {
    if p.swing && !p.serial {
        return Some(swing_first(cx, (ii, log), (p, carry)));
    }
    exact_first(cx, ii, (p, carry))
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912, REQ-TC-913, REQ-TC-914
/// One run with the cone-wave swing times (`Params::swing`): places ops (patching `carry` in
/// place when the description is unchanged), verifies and repairs addressing with the exact
/// `layout` + `addr::addressing` model before colouring, records the placements in `carry`
/// for cache replay (`Params::times`), splits loads, and colours.
fn swing_first(cx: &Ctx, (ii, log): (i32, bool), (p, carry): Run) -> Result<Schedule, Miss> {
    let mut s = crate::phase::time(crate::phase::Phase::Place, || {
        crate::ims::swing::build(cx, (ii, p), (carry.as_ref(), log))
    })
    .map_err(Miss::Times)?;
    let addr_err = crate::phase::time(crate::phase::Phase::AddrFix, || {
        crate::ims::swing::addr_fix::ensure(&mut s, log)
    })
    .err();
    *carry = Some(s.carry_placed());
    if let Some(e) = addr_err {
        return Err(Miss::Address(e));
    }
    s.split_loads();
    log_pre_color(&s, ii, log);
    match color(&s) {
        Ok(sched) => Ok(sched),
        Err(Why::Capped(note)) => Err(Miss::Capped(note)),
        Err(why) => Err(Miss::Registers(why)),
    }
}

// TRLC-LINKS: REQ-TC-913
/// Log post-`split_loads` evaluator stats right before `color()` when `KSYN_CLIMBLOG` is set.
fn log_pre_color(s: &Ims, ii: i32, log: bool) {
    if log {
        let rep = crate::ims::swing::eval::evaluate(s);
        eprintln!(
            "swing {ii}: pre-color {}",
            crate::ims::swing::eval::summary_line(&rep)
        );
    }
}

// TRLC-LINKS: REQ-TC-895, REQ-TC-898, REQ-TC-909
/// The exact times first when the settings give them an effort ([`Params::exact`], SAT
/// conflicts): their run unless it found no times (logged).
fn exact_first(cx: &Ctx, ii: i32, (p, carry): Run) -> Option<Result<Schedule, Miss>> {
    if p.serial || p.exact == 0 {
        return None;
    }
    let got = build_exact_from(cx, ii, (p, carry));
    if let Err(Miss::Times(note)) = &got {
        eprintln!("exact {ii}: {note}");
        if p.choose {
            // the times that follow are iterative: they take every offered second load
            *carry = None;
        }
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

// TRLC-LINKS: REQ-TC-895, REQ-TC-906, REQ-TC-909
/// [`build_exact`] from the times `carry` holds (with [`Params::warm`]); `carry` then holds
/// this run's times.
fn build_exact_from(cx: &Ctx, ii: i32, (p, carry): Run) -> Result<Schedule, Miss> {
    let Some(mut s) = Ims::new(Rows::new(cx, p, ii), None) else {
        return Err(Miss::Times("a recurrence leaves a node no time".into()));
    };
    let warm = carry.take().filter(|_| p.warm);
    let got = exact_runs(&mut s, p, warm.as_ref());
    if p.warm || p.choose {
        *carry = s.carry();
    }
    got
}

/// The settings of a run and the exact times carried into it and out of it (REQ-TC-906).
type Run<'r> = (&'r Params, &'r mut Option<Carry>);

/// A `Why::Again` miss's values with the statements that keep the first load.
type AgainVals = [(usize, Vec<usize>)];

// TRLC-LINKS: REQ-TC-916, REQ-TC-917, REQ-TC-1010, REQ-TC-1011, REQ-TC-1012
/// Whether a pure small `file_excess <= 8` has stalled for `stale >= 2` rounds.
fn small_excess_stalled(stale: usize, excess: Option<(usize, usize)>) -> bool {
    stale >= 2 && excess.is_some_and(|(ex, grp)| ex <= 8 && grp == 0)
}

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

// TRLC-LINKS: REQ-TC-895, REQ-TC-896, REQ-TC-898, REQ-TC-906, REQ-TC-909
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
        let got = if p.optional.is_empty() {
            s.split_loads();
            color(s).map_err(Miss::Registers)
        } else {
            realized(s, p)
        };
        match got {
            Err(Miss::Registers(why @ (Why::Again(_) | Why::Full(_)))) => {
                last = Some(Miss::Registers(why));
            }
            Err(Miss::Registers(Why::Capped(note))) => return Err(Miss::Capped(note)),
            got => return got,
        }
        s.tighten();
    }
    Err(last.unwrap_or_else(|| Miss::Times(s.note.clone())))
}

// TRLC-LINKS: REQ-TC-909
/// The registers of the exact times `s` of a description with offered second loads
/// (settings `p`): the description they realize (the second loads they left out dropped),
/// its ops placed where `s` has them, coloured.
fn realized(s: &Ims, p: &Params) -> Result<Schedule, Miss> {
    let skipped = s.skipped();
    let cx = s.rows.cx;
    let real = crate::reload::realize(cx.d, &p.optional, &skipped);
    let rcx = Ctx::rewritten(&real, cx.orig, cx.m);
    let rp = Params {
        optional: Vec::new(),
        ..p.clone()
    };
    let times = s.realized_times();
    let placed = Ims::new(Rows::new(&rcx, &rp, s.rows.ii), None)
        .filter(|r| r.rows.cx.g.ops.len() == times.len());
    let Some(mut r) = placed else {
        return Err(Miss::Judge("the realized description has other ops".into()));
    };
    if let Err(why) = r.place_held(&times) {
        return Err(Miss::Judge(format!(
            "the realized times do not hold: {why}"
        )));
    }
    r.split_loads();
    color(&r).map_err(Miss::Registers)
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

// TRLC-LINKS: REQ-TC-877, REQ-TC-783, REQ-TC-909
/// One run with the judges: the schedule emits, the evaluator times its loop at the II and
/// the kernel validates against the description.
fn judged(cx: &Ctx, (ii, log): (i32, bool), (p, carry): Run) -> Result<Schedule, Miss> {
    let s = build_from(cx, (ii, log), (p, carry))?;
    crate::phase::time(crate::phase::Phase::Judge, || {
        judge(cx, (ii, p), (&*carry, s))
    })
}

// TRLC-LINKS: REQ-TC-877, REQ-TC-783, REQ-TC-909
/// The judges of [`judged`] on schedule `s`.
fn judge(
    cx: &Ctx,
    (ii, p): (i32, &Params),
    (carry, s): (&Option<Carry>, Schedule),
) -> Result<Schedule, Miss> {
    let skipped = carry.as_ref().map_or(&[][..], Carry::skipped);
    let (real, rcx);
    let cx = if skipped.is_empty() {
        cx
    } else {
        real = crate::reload::realize(cx.d, &p.optional, skipped);
        rcx = Ctx::rewritten(&real, cx.orig, cx.m);
        &rcx
    };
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

// TRLC-LINKS: REQ-TC-878, REQ-TC-906, REQ-TC-909, REQ-TC-911
/// Whether cache replay of `p` should place stored `Params::times` directly instead of re-running.
fn uses_carried_times(p: &Params) -> bool {
    if p.warm {
        return true;
    }
    (p.choose || p.swing) && !p.times.is_empty()
}

// TRLC-LINKS: REQ-TC-878, REQ-TC-898, REQ-TC-909, REQ-TC-911
/// The schedule the settings `p` give at `ii` (a cache record's replay; `cx` with the
/// record's spills applied); none, loudly, when the safety cap stopped it.
pub fn replay(cx: &Ctx, ii: i32, p: &Params) -> Option<Schedule> {
    if uses_carried_times(p) {
        // its times came from the runs before it: the record holds them (REQ-TC-906, REQ-TC-911)
        return placed(cx, ii, p);
    }
    match judged(cx, (ii, false), (p, &mut None)) {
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
    if p.swing {
        crate::ims::swing::orient::refresh_hints(&mut s);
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
#[derive(Clone)]
struct Fix {
    p: Params,
    rounds: Vec<Vec<Spill>>,
    /// The second loads offered to the exact times (REQ-TC-909), on the description of the
    /// rounds.
    offers: Vec<Spill>,
    /// The values whose offered second load a later miss named again: taken for good.
    forced: std::collections::BTreeSet<usize>,
    /// The most second loads the next `Why::Again` repair may take at once (`None`: the
    /// repair's own limit); set for the planned second loads of REQ-TC-1111.
    batch: Option<usize>,
}

impl Fix {
    // TRLC-LINKS: REQ-TC-1061
    /// No settings and no rewrites (what is left once a hit took the settings).
    fn empty() -> Fix {
        Fix {
            p: Params::default(),
            rounds: Vec::new(),
            offers: Vec::new(),
            forced: Default::default(),
            batch: None,
        }
    }

    // TRLC-LINKS: REQ-TC-877
    /// The description of `cx` with the rewrites so far.
    fn rewritten(&self, cx: &Ctx) -> Desc {
        crate::spill::apply_rounds(cx.d, &self.rounds)
    }

    // TRLC-LINKS: REQ-TC-909
    /// The description of a run: `base` (the rewrites so far) with every offered second load;
    /// the settings name those the times may leave out ([`Params::optional`]: not the forced
    /// ones) and their objects ([`Params::hot`]).
    fn candidate(&mut self, base: &Desc) -> Desc {
        let pairs = crate::reload::offered(base, &self.offers)
            .into_iter()
            .flatten();
        self.p.optional = pairs.filter(|p| !self.forced.contains(&p.1)).collect();
        let objs = self.offers.iter().filter_map(|o| loaded_obj(base, o.val));
        self.p.hot.extend(objs);
        match self.offers.is_empty() {
            true => base.clone(),
            false => crate::reload::apply(base, &self.offers),
        }
    }

    // TRLC-LINKS: REQ-TC-877, REQ-TC-909
    /// The schedule found with these settings on `base`, the offered second loads of the
    /// values `skipped` left out.
    fn hit(mut self, sched: Schedule, (base, skipped): (&Desc, &[usize])) -> Hit {
        let pairs = crate::reload::offered(base, &self.offers);
        let mut spills = self.rounds;
        let marked = (self.offers.into_iter().zip(pairs)).map(|(o, p)| Spill {
            skip: p.is_some_and(|p| skipped.contains(&p.0)),
            ..o
        });
        let marked: Vec<Spill> = marked.collect();
        if !marked.is_empty() {
            spills.push(marked);
        }
        self.p.optional.clear();
        Hit {
            sched,
            params: self.p,
            spills,
        }
    }

    // TRLC-LINKS: REQ-TC-877, REQ-TC-892, REQ-TC-909
    /// The repair of `miss` on the rewritten description `d`: values kept out of packed
    /// instructions, loaded values loaded again, a spill of the first waiting values a
    /// reload can serve (else loads shared less), accesses alone; `false` when none is
    /// left. With the choices on ([`Params::choose`]) a second load or a keep-apart is
    /// offered to the exact times instead (`run`: the run's description and the second loads
    /// its times left out).
    fn repair(&mut self, d: &Desc, (run, miss): (Option<(&Desc, &[usize])>, &Miss)) -> bool {
        match miss {
            Miss::Registers(Why::Apart(vals)) if self.p.choose => return self.keep_apart(vals),
            Miss::Registers(Why::Again(vals)) if self.p.choose => {
                let (cand, skipped) = run.unwrap_or((d, &[]));
                return self.offer(d, (cand, skipped), vals);
            }
            _ => {}
        }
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

    // TRLC-LINKS: REQ-TC-877, REQ-TC-909
    /// Whether no repair rewrote the description or offered a second load yet.
    fn untouched(&self) -> bool {
        self.rounds.is_empty() && self.offers.is_empty()
    }

    // TRLC-LINKS: REQ-TC-877, REQ-TC-906, REQ-TC-909
    /// The hit of a run on `base` (with the offers) whose times `carry` holds: a warm run's
    /// times came from the runs before it, and a run with offers realizes the ones its times
    /// took, so the record keeps the times.
    fn found(mut self, sched: Schedule, (base, carry): (&Desc, &Option<Carry>)) -> Hit {
        self.p.times = carry.as_ref().map_or_else(Vec::new, Carry::times);
        let skipped = carry.as_ref().map_or(&[][..], Carry::skipped);
        self.hit(sched, (base, skipped))
    }

    // TRLC-LINKS: REQ-TC-909
    /// The log note of the offers: how many second loads are offered and how many the run's
    /// times left out (empty without the choices).
    fn offered(&self, carry: &Option<Carry>) -> String {
        if !self.p.choose {
            return String::new();
        }
        let out = carry.as_ref().map_or(0, |c| c.skipped().len());
        format!(
            " ({} second loads offered, {out} left out)",
            self.offers.len()
        )
    }

    // TRLC-LINKS: REQ-TC-877, REQ-TC-909, REQ-TC-916, REQ-TC-1010, REQ-TC-1011
    /// The repair of `miss` of a run on `cand` (the rewritten description `base` with the
    /// offers; `carry`: the run's times; `stale`: consecutive non-improving rounds under swing)
    /// and the offers moved onto a new rewrite; `false` when no repair is left.
    fn repaired(
        &mut self,
        (cx, ii): (&Ctx, i32),
        (base, cand): (&Desc, &Desc),
        (carry, miss, stale): (&Option<Carry>, &Miss, usize),
    ) -> bool {
        if self.p.swing {
            return self.swing_repair((cx, ii), base, (carry, miss, stale));
        }
        let skipped = carry
            .as_ref()
            .map_or_else(Vec::new, |c| c.skipped().to_vec());
        let rounds = self.rounds.len();
        if !self.repair(base, (Some((cand, &skipped)), miss)) {
            return false;
        }
        if self.rounds.len() > rounds && !self.offers.is_empty() {
            let new = self.rewritten(cx);
            self.remap(base, &new);
        }
        true
    }

    // TRLC-LINKS: REQ-TC-914, REQ-TC-916, REQ-TC-917, REQ-TC-1010, REQ-TC-1011
    /// Repair step under `Params::swing`: budgets `Why::Again` and `Why::Full` second loads by
    /// free DM/PM slots and zero extra index registers before escalating to paid reloads, exit
    /// remat, or single-value scratch spills on small `file_excess`, adds `apart` values
    /// surgically, and repairs `Miss::Address` without jumping to `alone = 2`.
    fn swing_repair(
        &mut self,
        (cx, ii): (&Ctx, i32),
        d: &Desc,
        (carry, miss, stale): (&Option<Carry>, &Miss, usize),
    ) -> bool {
        let rcx;
        let c = if self.rounds.is_empty() {
            cx
        } else {
            rcx = Ctx::rewritten(d, cx.orig, cx.m);
            &rcx
        };
        match miss {
            Miss::Registers(Why::Again(vals)) => self.swing_again((c, ii), d, (carry, vals, stale)),
            Miss::Registers(Why::Full(full)) => self.swing_full((c, ii), d, (carry, full)),
            Miss::Registers(Why::Apart(vals)) => {
                self.swing_apart_miss((c, ii), d, (carry, vals, stale))
            }
            Miss::Address(e) => self.swing_address((c, ii), (carry, e)),
            Miss::Times(_) => self.swing_times_split((c, ii), d),
            _ => self.repair(d, (None, miss)),
        }
    }

    // TRLC-LINKS: REQ-TC-914, REQ-TC-916, REQ-TC-917, REQ-TC-1010, REQ-TC-1011
    /// Repair a `Why::Apart` miss under `Params::swing`: hot-row reloads first, else add `apart`
    /// values surgically.
    fn swing_apart_miss(
        &mut self,
        (cx, ii): (&Ctx, i32),
        d: &Desc,
        (carry, vals, stale): (&Option<Carry>, &[usize], usize),
    ) -> bool {
        let hot = crate::ims::swing::reload_fix::pick_hot_reloads(
            (cx, ii, &self.p),
            (d, carry),
            stale > 0,
        );
        if self.push_non_empty(hot) {
            return true;
        }
        self.swing_apart_for((cx, ii), carry, vals)
    }

    // TRLC-LINKS: REQ-TC-917, REQ-TC-919, REQ-TC-1010
    /// Repair a `Why::Full` miss under `Params::swing`: when the peak row has cuttable loads,
    /// cut them first with critical-row second loads on free bus slots; then try an extra small
    /// exit-guard partial-cut remat, late critical-row reloads, a single-value small-excess
    /// scratch spill, and finally `Fix::spill`.
    fn swing_full(
        &mut self,
        (cx, ii): (&Ctx, i32),
        d: &Desc,
        (carry, full): (&Option<Carry>, &Full),
    ) -> bool {
        if self.try_early_full_reloads((cx, ii), (d, carry, full)) {
            return true;
        }
        let extra = crate::ims::swing::exit_fix::pick_extra_remat((cx, ii - 10, &self.p), d);
        if self.push_non_empty(extra) {
            return true;
        }
        if self.try_late_full_reloads((cx, ii), (d, carry, full)) {
            return true;
        }
        if self.try_small_excess_spill((cx, ii), (d, carry), 24) {
            return true;
        }
        self.spill(d, full)
    }

    // TRLC-LINKS: REQ-TC-917, REQ-TC-919
    /// Try cutting peak-row `full.loads` with second loads before exit remat or scratch spills.
    fn try_early_full_reloads(
        &mut self,
        (cx, ii): (&Ctx, i32),
        (d, carry, full): (&Desc, &Option<Carry>, &Full),
    ) -> bool {
        if full.loads.is_empty() || self.rounds.len() >= 5 {
            return false;
        }
        self.push_full_reloads((cx, ii), (d, carry, full))
    }

    // TRLC-LINKS: REQ-TC-917, REQ-TC-919, REQ-TC-1010
    /// Try critical-row second loads after exit remat has run, before introducing a scratch spill.
    fn try_late_full_reloads(
        &mut self,
        (cx, ii): (&Ctx, i32),
        (d, carry, full): (&Desc, &Option<Carry>, &Full),
    ) -> bool {
        let skipped_early = !full.loads.is_empty() && self.rounds.len() >= 5;
        let allow_empty =
            full.loads.is_empty() && !self.has_scratch_spill() && self.rounds.len() < 4;
        if !skipped_early && !allow_empty {
            return false;
        }
        self.push_full_reloads((cx, ii), (d, carry, full))
    }

    // TRLC-LINKS: REQ-TC-1010, REQ-TC-1012
    /// Close a small residual `file_excess` (or stalled zero-excess wrap-colouring) via a
    /// hot/tight-row-targeted computed-value scratch spill first, falling back to cheap exit remat
    /// or an extra crossing-value `KSPILL` when no targeted spill applies.
    fn try_close_small_excess(
        &mut self,
        (cx, ii): (&Ctx, i32),
        (d, carry): (&Desc, &Option<Carry>),
    ) -> bool {
        if self.try_small_excess_spill((cx, ii), (d, carry), 16) {
            return true;
        }
        let extra = crate::ims::swing::exit_fix::pick_extra_remat((cx, ii - 8, &self.p), d);
        if self.push_non_empty(extra) {
            return true;
        }
        let cross = crate::ims::swing::exit_fix::pick_crossing_spill((cx, ii, &self.p), d);
        self.push_non_empty(cross)
    }

    // TRLC-LINKS: REQ-TC-1010
    /// Select and append one budgeted scratch spill closing `file_excess <= max_excess`.
    fn try_small_excess_spill(
        &mut self,
        (cx, ii): (&Ctx, i32),
        (d, carry): (&Desc, &Option<Carry>),
        max_excess: usize,
    ) -> bool {
        let already: std::collections::BTreeSet<usize> = self
            .rounds
            .iter()
            .flatten()
            .filter(|s| !crate::ims::swing::exit_fix::is_sink_spill(s) && !s.again)
            .map(|s| s.val)
            .collect();
        let pick = crate::ims::swing::reload_fix::pick_small_excess_spill(
            (cx, ii, &self.p),
            (d, carry),
            (&already, max_excess),
        );
        self.push_non_empty(pick)
    }

    // TRLC-LINKS: REQ-TC-917, REQ-TC-919
    /// Append `pick` as a new repair round if non-empty; return whether a round was added.
    fn push_non_empty(&mut self, pick: Vec<Spill>) -> bool {
        if pick.is_empty() {
            return false;
        }
        self.rounds.push(pick);
        true
    }

    // TRLC-LINKS: REQ-TC-917, REQ-TC-919
    /// Try selecting and appending one round of `Why::Full` second loads under `Params::swing`.
    fn push_full_reloads(
        &mut self,
        (cx, ii): (&Ctx, i32),
        (d, carry, full): (&Desc, &Option<Carry>, &Full),
    ) -> bool {
        let pick =
            crate::ims::swing::reload_fix::pick_full_reloads((cx, ii, &self.p), (d, carry), full);
        self.push_non_empty(pick)
    }

    // TRLC-LINKS: REQ-TC-919
    /// Whether any prior repair round already introduced a scratch spill.
    fn has_scratch_spill(&self) -> bool {
        self.rounds
            .iter()
            .flatten()
            .any(|s| !s.again && !s.remat && !s.skip)
    }

    // TRLC-LINKS: REQ-TC-914
    /// Repair an addressing miss under `Params::swing`: when `levels` is active, first drop
    /// offending record/scratch objects from split level runs into `Params::hot`; else lower
    /// `Params::pairs` as usual but stop at `Some(0)` without jumping to `alone = 2`.
    fn swing_address(&mut self, (cx, ii): (&Ctx, i32), (carry, e): (&Option<Carry>, &str)) -> bool {
        if self.p.chains && self.p.levels {
            let drops = crate::ims::swing::addr_fix::level_drops((cx, ii, &self.p), carry, e);
            if !drops.is_empty() {
                self.p.hot.extend(drops);
                return true;
            }
        }
        self.swing_fewer_pairs(crate::addr::Shortfall::parse(e))
    }

    // TRLC-LINKS: REQ-TC-914
    /// Lower `Params::pairs` on an addressing miss under `Params::swing`, stopping cleanly at
    /// `Some(0)` instead of jumping to `alone = 2` (which disables `may_pair` and overflows buses).
    fn swing_fewer_pairs(&mut self, short: Option<crate::addr::Shortfall>) -> bool {
        if self.p.alone > 0 || self.p.pairs == Some(0) {
            return false;
        }
        let next = match (self.p.pairs, short) {
            (None, Some(s)) => s.held.saturating_sub(s.others),
            (None, None) => 0,
            (Some(k), s) => k.saturating_sub(s.map_or(1, |s| s.short().max(1))),
        };
        self.p.pairs = Some(next);
        true
    }

    // TRLC-LINKS: REQ-TC-916, REQ-TC-917, REQ-TC-1010, REQ-TC-1011, REQ-TC-1012
    /// Commit budgeted critical-row second loads (escalating to paid cuts at `stale >= 1`,
    /// spilling an extra crossing value on stalled exit-guard kernels, and trying exit remat or a
    /// single computed-value scratch spill first when pure small `file_excess <= 8` has already
    /// stalled for `stale >= 2` rounds); when none qualifies, try closing small excess before
    /// falling back to `apart` or shrinking `gap`.
    fn swing_again(
        &mut self,
        (cx, ii): (&Ctx, i32),
        d: &Desc,
        (carry, vals, stale): (&Option<Carry>, &AgainVals, usize),
    ) -> bool {
        let excess = crate::ims::swing::prune::carry_excess(cx, (ii, &self.p), carry);
        let try_spill_first = small_excess_stalled(stale, excess);
        if self.try_crossing_spill((cx, ii), d, (stale, excess)) {
            return true;
        }
        if try_spill_first && self.try_close_small_excess((cx, ii), (d, carry)) {
            return true;
        }
        let pick = crate::ims::swing::reload_fix::pick_again_reloads(
            (cx, ii, &self.p),
            (d, carry),
            (vals, stale > 0, self.batch),
        );
        if self.push_non_empty(pick) {
            return true;
        }
        if !try_spill_first && self.try_close_small_excess((cx, ii), (d, carry)) {
            return true;
        }
        self.swing_again_last((cx, ii), carry, vals)
    }

    // TRLC-LINKS: REQ-TC-916, REQ-TC-917, REQ-TC-1010, REQ-TC-1011, REQ-TC-1012
    /// Spill an extra crossing value on a stalled exit-guard kernel whose `file_excess` is large
    /// (`> 8`) once `stale >= 1`.
    fn try_crossing_spill(
        &mut self,
        (cx, ii): (&Ctx, i32),
        d: &Desc,
        (stale, excess): (usize, Option<(usize, usize)>),
    ) -> bool {
        let large = stale >= 1 && excess.is_some_and(|(ex, _)| ex > 8);
        if !large || !crate::ims::swing::exit_fix::is_eligible_exit(d) {
            return false;
        }
        self.push_non_empty(crate::ims::swing::exit_fix::pick_crossing_spill(
            (cx, ii, &self.p),
            d,
        ))
    }

    // TRLC-LINKS: REQ-TC-916, REQ-TC-917, REQ-TC-1010, REQ-TC-1011, REQ-TC-1012
    /// Last resort of [`Fix::swing_again`]: add the values `apart`, else halve `gap`.
    fn swing_again_last(
        &mut self,
        (cx, ii): (&Ctx, i32),
        carry: &Option<Carry>,
        vals: &AgainVals,
    ) -> bool {
        let ids: Vec<usize> = vals.iter().map(|(v, _)| *v).collect();
        if self.swing_apart_for((cx, ii), carry, &ids) {
            return true;
        }
        let shrink = self.p.gap > 0;
        self.p.gap /= if shrink { 2 } else { 1 };
        shrink
    }

    // TRLC-LINKS: REQ-TC-1011
    /// On a `Miss::Times` miss under `Params::swing` with tight packing slack (`< 4`), split up
    /// to 2 budgeted shared `(Mul, Alu)` loaded values so `optMF` gains consistent pairs.
    fn swing_times_split(&mut self, (cx, ii): (&Ctx, i32), d: &Desc) -> bool {
        if self.rounds.len() >= 2 {
            return false;
        }
        let slack = crate::ims::swing::orient::true_pack_slack(cx, ii, &self.p.apart);
        if slack >= 4 {
            return false;
        }
        let need = if slack < 0 { (-slack) as usize } else { 2 };
        let pick = crate::ims::swing::reload_fix::pick_times_splits(
            (cx, ii, &self.p),
            d,
            (need.max(1), slack >= 0),
        );
        self.push_non_empty(pick)
    }

    // TRLC-LINKS: REQ-TC-916, REQ-TC-1011
    /// Add `apart` values surgically: 1 at a time when `file_excess == 0` so `patch_carry`
    /// preserves the capacity-fitting schedule, else up to `SWING_APART_BATCH`.
    fn swing_apart_for(
        &mut self,
        (cx, ii): (&Ctx, i32),
        carry: &Option<Carry>,
        vals: &[usize],
    ) -> bool {
        let zero_file = crate::ims::swing::prune::carry_excess(cx, (ii, &self.p), carry)
            .is_some_and(|(ex, _)| ex == 0);
        let batch = if zero_file { 1 } else { SWING_APART_BATCH };
        self.swing_apart_n(vals, batch)
    }

    // TRLC-LINKS: REQ-TC-916, REQ-TC-1011
    /// Add at most `batch` new values from `vals` into `self.p.apart`.
    fn swing_apart_n(&mut self, vals: &[usize], batch: usize) -> bool {
        let before = self.p.apart.len();
        let fresh: Vec<usize> = vals
            .iter()
            .copied()
            .filter(|v| !self.p.apart.contains(v))
            .take(batch)
            .collect();
        self.p.apart.extend(fresh);
        self.p.apart.len() > before
    }

    // TRLC-LINKS: REQ-TC-909
    /// Offer second loads for the loaded values `vals` (each with the statements that keep
    /// the first load, of the description `cand` realized without the second loads
    /// `skipped`) on the rewritten description `base`; when each is offered already, the
    /// file's bounds keep one more register free (at most [`FHEAD`]), so the times take the
    /// second loads they choose, then the named ones are taken for good; `false` when each is
    /// forced already or is a second load itself.
    fn offer(
        &mut self,
        base: &Desc,
        (cand, skipped): (&Desc, &[usize]),
        vals: &[(usize, Vec<usize>)],
    ) -> bool {
        let real = crate::reload::realize(cand, &self.p.optional, skipped);
        let inserted: Vec<usize> = (real.stmts.iter())
            .map(|s| {
                usize::from(
                    matches!(s, crate::desc::Stmt::Load { dst, .. } if *dst >= base.vals.len()),
                )
            })
            .scan(0, |n, x| {
                *n += x;
                Some(*n - x)
            })
            .collect();
        let before = self.offers.len();
        let mut named = Vec::new();
        for (val, direct) in vals.iter().filter(|v| v.0 < base.vals.len()) {
            if self.offers.iter().any(|o| o.val == *val) {
                named.push(*val);
                continue;
            }
            let direct = direct.iter().map(|&j| j - inserted[j]).collect();
            self.offers.push(again(&(*val, direct)));
        }
        if self.offers.len() > before {
            return true;
        }
        if self.p.fhead < FHEAD {
            self.p.fhead += 1;
            return true;
        }
        let forced = self.forced.len();
        self.forced.extend(named);
        self.forced.len() > forced
    }

    // TRLC-LINKS: REQ-TC-909
    /// Values that miss their role groups: kept apart; when each is kept apart already, each
    /// role group's bounds in the exact times keep one more register free (at most
    /// [`GHEAD`]); `false` when none is left.
    fn keep_apart(&mut self, vals: &[usize]) -> bool {
        let p = &mut self.p;
        let new: Vec<usize> = vals
            .iter()
            .filter(|v| !p.apart.contains(v))
            .copied()
            .collect();
        if !new.is_empty() {
            p.apart.extend(new);
            return true;
        }
        let room = p.ghead < GHEAD;
        p.ghead += u8::from(room);
        room
    }

    // TRLC-LINKS: REQ-TC-909
    /// The offers (on description `old`) on `new`, a rewrite of it that only adds
    /// statements: the statements that keep each first load follow their new indices.
    fn remap(&mut self, old: &Desc, new: &Desc) {
        let map = crate::ims::align(&old.stmts, &new.stmts);
        let at = |j: usize| map.iter().position(|&m| m == Some(j));
        for o in &mut self.offers {
            o.direct = o.direct.iter().filter_map(|&j| at(j)).collect();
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
        let spilled = |v: &usize| {
            self.rounds
                .iter()
                .flatten()
                .any(|s| !crate::ims::swing::exit_fix::is_sink_spill(s) && s.val == *v)
        };
        let direct_for = |val: usize| -> Vec<usize> {
            if !self.p.swing {
                return Vec::new();
            }
            let Some(g) = crate::ims::swing::exit_fix::exit_guard_index(d) else {
                return Vec::new();
            };
            let pre: Vec<usize> = (0..=g)
                .filter(|&j| crate::spill::reads(&d.stmts[j], val))
                .collect();
            let has_post =
                (g + 1..d.stmts.len()).any(|j| crate::spill::renamable(d, &d.stmts[j], val));
            if has_post {
                pre
            } else {
                Vec::new()
            }
        };
        let pick: Vec<Spill> = full
            .vals
            .iter()
            .filter(|v| !spilled(v) && spillable(d, **v))
            .take(full.over.max(1))
            .map(|&val| Spill {
                val,
                direct: direct_for(val),
                again: false,
                skip: false,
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

// TRLC-LINKS: REQ-TC-909
/// The object value `v` is loaded from in `d` (by a load that is not of a scratch word).
fn loaded_obj(d: &Desc, v: usize) -> Option<usize> {
    d.stmts.iter().find_map(|s| match *s {
        crate::desc::Stmt::Load { dst, obj, .. } if dst == v => Some(obj),
        _ => None,
    })
}

// TRLC-LINKS: REQ-TC-892
/// The second load of a loaded value, its `direct` statements keeping the first.
fn again((val, direct): &(usize, Vec<usize>)) -> Spill {
    Spill {
        val: *val,
        direct: direct.clone(),
        remat: false,
        again: true,
        skip: false,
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

// TRLC-LINKS: REQ-TC-874, REQ-TC-877, REQ-TC-898, REQ-TC-909, REQ-TC-973
/// The core at `ii` from `start`: run, judge, repair and run again until a
/// schedule stands or no repair is left. Each run (repair round) has its own effort; `Err`
/// when the wall-clock safety cap stopped a run. Under `Params::swing`, applies the sound
/// pre-round lower-bound prune (exact consistent-pair compute floor / bounds / register-cycle
/// floor) and a heuristic early stop on stalled `file_excess > 0` rounds.
pub fn at_ii(cx: &Ctx, ii: i32, start: &Start) -> Result<Option<Hit>, Capped> {
    run_at_ii(cx, ii, start).map(|(hit, _)| hit)
}

/// Mutable repair state threaded across rounds of [`run_at_ii`].
struct AtIiState {
    fix: Fix,
    carry: Option<Carry>,
    gate: crate::ims::swing::prune::SwingGate,
    ran: usize,
    /// Whether this II's second loads were planned (REQ-TC-1111).
    planned: bool,
    /// Whether this II was placed afresh after a stall (REQ-TC-1111).
    replans: usize,
    /// Whether this is the II's second, scored trajectory (REQ-TC-1112).
    second: bool,
    /// The threads a second trajectory places its scored sets on (REQ-TC-1112).
    width: usize,
    /// The second trajectory's [`BESTS`] best states so far, least excess first
    /// (REQ-TC-1113).
    bests: Vec<Best>,
    /// The times the second trajectory went back to one of its best states (REQ-TC-1113).
    restores: usize,
    /// The best state the run is at, if any: its next repair must differ from the ones taken
    /// there before (REQ-TC-1113).
    at: Option<usize>,
}

/// A state of a second trajectory at a low pre-colour register excess (REQ-TC-1113): the
/// excess, the rewrites and the carried times, the repairs already taken from it, and whether
/// no other repair is left there.
struct Best {
    ex: (usize, usize),
    fix: Fix,
    carry: Option<Carry>,
    taken: Vec<Fix>,
    spent: bool,
}

/// Outcome of one repair round inside [`run_at_ii`].
enum RoundStep {
    Hit(Box<(Schedule, Desc)>),
    Stop,
    Next,
}

// TRLC-LINKS: REQ-TC-874, REQ-TC-877, REQ-TC-898, REQ-TC-909, REQ-TC-919, REQ-TC-973
/// Execute [`at_ii`] and also return the number of scheduling rounds (`judged` calls) actually
/// run (`0` when the pre-round sound lower-bound prune skipped `ii`).
pub(crate) fn run_at_ii(cx: &Ctx, ii: i32, start: &Start) -> Result<(Option<Hit>, usize), Capped> {
    let ran = rounds_at_ii(cx, start, (ii, None));
    ran.hit.map(|hit| (hit, ran.judged))
}

/// When the run of one II stops before a round (REQ-TC-1061, REQ-TC-1062): once the effort it
/// spent reached `cap`, or once `settled` says a lower II settled the search (the run's result
/// is then never used).
pub(crate) struct Watch<'w> {
    pub cap: u64,
    pub settled: &'w (dyn Fn() -> bool + Sync),
}

/// What the run of one II did (REQ-TC-1061, REQ-TC-1062): its result, the effort it had spent
/// when each of its rounds started, the effort in all, and whether a [`Watch`] stopped it.
pub(crate) struct Ran {
    pub hit: Result<Option<Hit>, Capped>,
    pub starts: Vec<u64>,
    pub spent: u64,
    pub cut: bool,
    pub judged: usize,
    /// Where the run's time and effort went (`KSYN_PHASES`; empty when off).
    pub phases: crate::phase::Phases,
}

// TRLC-LINKS: REQ-TC-874, REQ-TC-877, REQ-TC-898, REQ-TC-1061, REQ-TC-1062
/// [`at_ii`] under `watch`: before each round the watch may stop the run. The effort is this
/// thread's ([`crate::effort`]), so the run is the same on whichever thread it runs.
pub(crate) fn rounds_at_ii(cx: &Ctx, start: &Start, (ii, watch): (i32, Option<&Watch>)) -> Ran {
    rounds_from(cx, start, (ii, watch, at_ii_state(cx, ii, start)))
}

// TRLC-LINKS: REQ-TC-1112
/// [`rounds_at_ii`] on the II's second, scored trajectory (with [`Params::fresh_rounds`]),
/// for the IIs below the one the first trajectories found.
pub(crate) fn scored_rounds_at_ii(
    cx: &Ctx,
    start: &Start,
    (ii, watch, width): (i32, Option<&Watch>, usize),
) -> Ran {
    let st = if start.params.fresh_rounds() {
        second_state(cx, (ii, width), start)
    } else {
        at_ii_state(cx, ii, start)
    };
    rounds_from(cx, start, (ii, watch, st))
}

// TRLC-LINKS: REQ-TC-874, REQ-TC-877, REQ-TC-1061, REQ-TC-1062, REQ-TC-1112
/// The rounds of `ii` from state `st`.
fn rounds_from(
    cx: &Ctx,
    start: &Start,
    (ii, watch, mut st): (i32, Option<&Watch>, AtIiState),
) -> Ran {
    let begin = crate::effort::now();
    let _ = crate::phase::take();
    let mut ran = Ran {
        hit: Ok(None),
        starts: Vec::new(),
        spent: 0,
        cut: false,
        judged: 0,
        phases: Default::default(),
    };
    for round in 0..REPAIRS {
        let used = crate::effort::now().wrapping_sub(begin);
        if watch.is_some_and(|w| used >= w.cap || (w.settled)()) {
            ran.cut = true;
            break;
        }
        ran.starts.push(used);
        let step = crate::phase::time(crate::phase::Phase::Round, || {
            run_at_ii_round(cx, (ii, round, start.log), &mut st)
        });
        match step {
            Ok(RoundStep::Hit(hit)) => {
                let (sched, base) = *hit;
                let fix = std::mem::replace(&mut st.fix, Fix::empty());
                ran.hit = Ok(Some(fix.found(sched, (&base, &st.carry))));
                break;
            }
            Ok(RoundStep::Stop) => break,
            Ok(RoundStep::Next) => {}
            Err(capped) => {
                ran.hit = Err(capped);
                break;
            }
        }
    }
    ran.spent = crate::effort::now().wrapping_sub(begin);
    ran.judged = st.ran;
    ran.phases = crate::phase::take();
    ran
}

/// Where a seeded run starts (the II descent, REQ-TC-1200): the rewrites and settings of a
/// schedule found at a higher II, and the times its first round patches.
pub(crate) struct Seed {
    pub rounds: Vec<Vec<Spill>>,
    pub params: Params,
    pub carry: Carry,
}

// TRLC-LINKS: REQ-TC-1200
/// [`rounds_at_ii`] from `seed` instead of from nothing.
pub(crate) fn seeded_rounds_at_ii(
    cx: &Ctx,
    start: &Start,
    (ii, watch, seed): (i32, Option<&Watch>, Seed),
) -> Ran {
    let mut st = at_ii_state(cx, ii, start);
    st.fix.rounds = seed.rounds;
    st.fix.p = Params {
        times: Vec::new(),
        ..seed.params
    };
    st.carry = Some(seed.carry);
    rounds_from(cx, start, (ii, watch, st))
}

// TRLC-LINKS: REQ-TC-1112
/// The state of the II's second trajectory: as the first's start, scoring its second loads.
fn second_state(cx: &Ctx, (ii, width): (i32, usize), start: &Start) -> AtIiState {
    if start.log {
        eprintln!("swing {ii}: second trajectory (scored second loads)");
    }
    let mut st = at_ii_state(cx, ii, start);
    st.second = true;
    st.width = width;
    st
}

// TRLC-LINKS: REQ-TC-919
/// Plan and optionally log deterministic initial exit-guard rewrite rounds under `Params::swing`.
fn init_swing_rounds(cx: &Ctx, ii: i32, start: &Start) -> Vec<Vec<Spill>> {
    if !start.params.swing || start.params.serial {
        return Vec::new();
    }
    let init_rounds = crate::ims::swing::exit_fix::plan(cx, ii, &start.params);
    if start.log && !init_rounds.is_empty() {
        let rew = crate::spill::apply_rounds(cx.d, &init_rounds);
        eprintln!(
            "swing {ii}: exit-fix {} (cross {} -> {})",
            crate::spill::text(&init_rounds),
            crate::ims::swing::exit_fix::crossing_values(cx.d).len(),
            crate::ims::swing::exit_fix::crossing_values(&rew).len(),
        );
    }
    init_rounds
}

// TRLC-LINKS: REQ-TC-874, REQ-TC-877, REQ-TC-898, REQ-TC-909, REQ-TC-973
/// Execute one repair round of [`run_at_ii`]: rewrite, pre-round prune check, judge, and repair.
fn run_at_ii_round(
    cx: &Ctx,
    (ii, round, log): (i32, usize, bool),
    st: &mut AtIiState,
) -> Result<RoundStep, Capped> {
    let base = st.fix.rewritten(cx);
    let d = st.fix.candidate(&base);
    let rcx = Ctx::rewritten(&d, cx.orig, cx.m);
    let c = if st.fix.untouched() { cx } else { &rcx };
    if swing_pruned(c, (ii, round, log), &st.fix.p) {
        return Ok(RoundStep::Stop);
    }
    if swing_presplit_deficit(c, (ii, round, log), (&base, &mut st.fix)) {
        return Ok(RoundStep::Next);
    }
    st.ran += 1;
    let t0 = crate::wall::Instant::now();
    let miss = match judged(c, (ii, log), (&st.fix.p, &mut st.carry)) {
        Ok(sched) => return Ok(RoundStep::Hit(Box::new((sched, base)))),
        Err(Miss::Capped(note)) => return Err(Capped::loud(note)),
        Err(m) => m,
    };
    let ms = t0.elapsed().as_millis();
    Ok(finish_round_miss(
        (cx, c, &base, &d),
        (ii, round, ms, log),
        (st, &miss),
    ))
}

// TRLC-LINKS: REQ-TC-874, REQ-TC-1111
/// The state of a run at `ii` before its first round.
fn at_ii_state(cx: &Ctx, ii: i32, start: &Start) -> AtIiState {
    AtIiState {
        fix: Fix {
            p: start.params.clone(),
            rounds: init_swing_rounds(cx, ii, start),
            offers: Vec::new(),
            forced: Default::default(),
            batch: None,
        },
        carry: None,
        gate: crate::ims::swing::prune::SwingGate::new(),
        ran: 0,
        planned: false,
        replans: 0,
        second: false,
        width: 1,
        bests: Vec::new(),
        restores: 0,
        at: None,
    }
}

// TRLC-LINKS: REQ-TC-874, REQ-TC-877, REQ-TC-973, REQ-TC-1010, REQ-TC-1113
/// Log a round miss, check the swing heuristic stall gate, and apply the next repair step.
fn finish_round_miss(
    (cx, c, base, d): (&Ctx, &Ctx, &Desc, &Desc),
    (ii, round, ms, log): (i32, usize, u128, bool),
    (st, miss): (&mut AtIiState, &Miss),
) -> RoundStep {
    if log {
        log_core_round((ii, round, ms), (&st.fix, &st.carry, miss));
    }
    keep_best(st, (c, ii), miss);
    let stalled = swing_stalled(&mut st.gate, (c, ii), (&st.fix, &st.carry, miss, log));
    if gave_up_away(st, (stalled, miss), (ii, log)) {
        return RoundStep::Next;
    }
    if stalled && !refresh_due(st, miss) {
        return RoundStep::Stop;
    }
    let plan = stalled || plan_due(st, (c, ii), miss);
    let step = crate::phase::time(crate::phase::Phase::Repair, || {
        repair_step((cx, ii, base, d), (st, miss), (plan, stalled, log))
    });
    repaired_from_best(st, step, (ii, log))
}

// TRLC-LINKS: REQ-TC-1113
/// After the repair `step` of a run at one of its best states: the repair is noted as taken
/// there; one taken there before, or none, leaves no repair there, and the run goes back to
/// another best state (or stops).
fn repaired_from_best(st: &mut AtIiState, step: RoundStep, (ii, log): (i32, bool)) -> RoundStep {
    let Some(at) = st.at.take() else {
        return step;
    };
    let b = &mut st.bests[at];
    if matches!(step, RoundStep::Next) && !b.taken.iter().any(|f| same_fix(f, &st.fix)) {
        b.taken.push(st.fix.clone());
        return step;
    }
    b.spent = true;
    if back_to_best(st, ii, log) {
        RoundStep::Next
    } else {
        RoundStep::Stop
    }
}

// TRLC-LINKS: REQ-TC-1113
/// Whether a run away from its best states that stalled or missed on addressing went back to
/// one of them ([`back_to_best`]).
fn gave_up_away(
    st: &mut AtIiState,
    (stalled, miss): (bool, &Miss),
    (ii, log): (i32, bool),
) -> bool {
    let away = st.at.is_none() && (stalled || matches!(miss, Miss::Address(_)));
    away && back_to_best(st, ii, log)
}

/// The times a second trajectory goes back to one of its best states (REQ-TC-1113).
const RESTORES: usize = 6;

/// The best states a second trajectory keeps (REQ-TC-1113).
const BESTS: usize = 4;

// TRLC-LINKS: REQ-TC-1113
/// In a second trajectory, on a register miss away from its best states: keep the run's
/// state among the [`BESTS`] best when its pre-colour excess (file, then groups) is below
/// theirs.
fn keep_best(st: &mut AtIiState, (cx, ii): (&Ctx, i32), miss: &Miss) {
    if !st.second || st.at.is_some() || !matches!(miss, Miss::Registers(_)) {
        return;
    }
    let Some(ex) = crate::ims::swing::prune::carry_excess(cx, (ii, &st.fix.p), &st.carry) else {
        return;
    };
    let at = st.bests.partition_point(|b| b.ex <= ex);
    if at >= BESTS {
        return;
    }
    let best = Best {
        ex,
        fix: st.fix.clone(),
        carry: st.carry.clone(),
        taken: Vec::new(),
        spent: false,
    };
    st.bests.insert(at, best);
    st.bests.truncate(BESTS);
    st.at = Some(at);
}

// TRLC-LINKS: REQ-TC-1113
/// In a second trajectory that stalled or missed on addressing away from its best states, or
/// whose best state has no other repair left: go back to the least-excess best state with
/// repairs left (at most [`RESTORES`] times an II), whose next repair then differs from the
/// ones taken there. `false` when it does not.
fn back_to_best(st: &mut AtIiState, ii: i32, log: bool) -> bool {
    if st.restores >= RESTORES {
        return false;
    }
    let Some(at) = st.bests.iter().position(|b| !b.spent) else {
        return false;
    };
    let best = &st.bests[at];
    st.fix = best.fix.clone();
    st.carry = best.carry.clone();
    st.gate = crate::ims::swing::prune::SwingGate::new();
    st.restores += 1;
    st.at = Some(at);
    if log {
        eprintln!("swing {ii}: back to the best state {:?}", best.ex);
    }
    true
}

// TRLC-LINKS: REQ-TC-874, REQ-TC-877, REQ-TC-1111, REQ-TC-1112
/// Apply the next repair step of a miss, taking up to [`PLAN_BATCH`] second loads at once
/// when `plan`; a stalled II goes on only when its second loads were planned.
fn repair_step(
    (cx, ii, base, d): (&Ctx, i32, &Desc, &Desc),
    (st, miss): (&mut AtIiState, &Miss),
    (plan, stalled, log): (bool, bool, bool),
) -> RoundStep {
    let stale = st.gate.stale_rounds();
    let before = st.fix.rounds.len();
    if scored_repair((cx, ii, base, d), (st, miss), log) {
        if stalled {
            planned(st, (ii, stalled, log));
        }
        st.planned = true;
        return RoundStep::Next;
    }
    st.fix.batch = plan.then_some(PLAN_BATCH);
    let fixed = st
        .fix
        .repaired((cx, ii), (base, d), (&st.carry, miss, stale));
    st.fix.batch = None;
    if !fixed {
        return RoundStep::Stop;
    }
    if plan && st.fix.rounds.len() > before {
        planned(st, (ii, stalled, log));
    } else if stalled {
        return RoundStep::Stop;
    }
    RoundStep::Next
}

/// The most second loads planned at once (REQ-TC-1111).
const PLAN_BATCH: usize = 16;

/// The most second loads of the candidate sets [`scored_repair`] places (REQ-TC-1112): each
/// set takes at most this many.
const SCORED_BATCHES: [usize; 3] = [1, 4, PLAN_BATCH];

/// The pilot's least file excess (register-rows over the file) whose second loads are scored
/// (REQ-TC-1112): a pilot nearer the file is repaired as before.
const SCORE_EXCESS: usize = 8;

// TRLC-LINKS: REQ-TC-1112, REQ-TC-1113
/// In a second trajectory ([`Params::fresh_rounds`]), on a `Why::Again` miss of a pilot at
/// least [`SCORE_EXCESS`] over the file or at the trajectory's best state: the repair's
/// candidate sets of second loads (at most each of [`SCORED_BATCHES`]; at the best state not
/// one taken there before), each placed as the next round places it from the carried times
/// and afresh, each scored by whether its addressing fits the index registers, then its
/// pre-colour register excess (file, then groups), then fewer second loads; the best is taken,
/// its carried times dropped when afresh. `false` (nothing taken) when no set qualifies.
fn scored_repair(
    (cx, ii, base, d): (&Ctx, i32, &Desc, &Desc),
    (st, miss): (&mut AtIiState, &Miss),
    log: bool,
) -> bool {
    if !scored_due(st, (cx, ii), miss) {
        return false;
    }
    let sets = scored_sets((cx, ii, base, d), (st, miss));
    let mut scored = scores((cx, ii, st.width), sets, &st.carry);
    if scored.len() < if st.at.is_some() { 1 } else { 3 } {
        return false;
    }
    let at = (0..scored.len()).min_by_key(|&i| scored[i].0).unwrap_or(0);
    let (key, best) = scored.swap_remove(at);
    if log {
        eprintln!(
            "swing {ii}: scored second loads {key:?} of {} set(s)",
            scored.len() + 1
        );
    }
    st.fix = best;
    if key.4 {
        st.carry = None;
    }
    true
}

// TRLC-LINKS: REQ-TC-1112, REQ-TC-1113
/// Whether [`scored_repair`] scores `miss`: a `Why::Again` miss of a second trajectory at one
/// of its best states, or of a pilot at least [`SCORE_EXCESS`] over the file.
fn scored_due(st: &AtIiState, (cx, ii): (&Ctx, i32), miss: &Miss) -> bool {
    if !st.second || !again_miss(st, miss) {
        return false;
    }
    st.at.is_some()
        || crate::ims::swing::prune::carry_excess(cx, (ii, &st.fix.p), &st.carry)
            .is_some_and(|(file, _)| file >= SCORE_EXCESS)
}

// TRLC-LINKS: REQ-TC-1112, REQ-TC-1113
/// The distinct repairs of `miss` [`scored_repair`] scores: at most each of
/// [`SCORED_BATCHES`] second loads; at a best state also each missed value alone and a
/// scratch spill of a small excess, none taken there before.
fn scored_sets(
    (cx, ii, base, d): (&Ctx, i32, &Desc, &Desc),
    (st, miss): (&AtIiState, &Miss),
) -> Vec<Fix> {
    let taken: &[Fix] = st.at.map_or(&[], |i| &st.bests[i].taken);
    let stale = st.gate.stale_rounds();
    let mut tries: Vec<(Miss, usize)> = SCORED_BATCHES.iter().map(|&n| (miss.clone(), n)).collect();
    if st.at.is_some() {
        tries.extend(again_alone(miss).map(|m| (m, PLAN_BATCH)));
    }
    let mut sets: Vec<Fix> = Vec::new();
    let mut add = |f: Fix| {
        if !sets.iter().chain(taken).any(|g| same_fix(g, &f)) {
            sets.push(f);
        }
    };
    for (miss, limit) in tries {
        let mut f = st.fix.clone();
        f.batch = Some(limit);
        let grew = f.repaired((cx, ii), (base, d), (&st.carry, &miss, stale))
            && f.rounds.len() > st.fix.rounds.len();
        f.batch = None;
        grew.then(|| add(f));
    }
    if st.at.is_some() {
        small_spill((cx, ii, base), st).map(add);
    }
    sets
}

// TRLC-LINKS: REQ-TC-1113
/// The run's rewrites with a scratch spill of a small excess, if one is left.
fn small_spill((cx, ii, base): (&Ctx, i32, &Desc), st: &AtIiState) -> Option<Fix> {
    let mut f = st.fix.clone();
    let rcx = Ctx::rewritten(base, cx.orig, cx.m);
    let c = if f.rounds.is_empty() { cx } else { &rcx };
    f.try_close_small_excess((c, ii), (base, &st.carry))
        .then_some(f)
}

// TRLC-LINKS: REQ-TC-1112
/// Each of `sets` placed from `carry` and afresh, with its [`Score`].
fn scores(
    (cx, ii, width): (&Ctx, i32, usize),
    sets: Vec<Fix>,
    carry: &Option<Carry>,
) -> Vec<(Score, Fix)> {
    let placed = |(mut f, fresh): (Fix, bool)| {
        let n = f.rounds.last().map_or(0, Vec::len);
        let from = if fresh { &None } else { carry };
        let (short, file, grp) = placed_excess((cx, ii), &mut f, from)?;
        Some(((short, file, grp, n, fresh), f))
    };
    let tries: Vec<(Fix, bool)> = sets
        .into_iter()
        .flat_map(|f| [(f.clone(), false), (f, true)])
        .collect();
    crate::sweep::spread(tries, width, &placed)
        .into_iter()
        .flatten()
        .collect()
}

// TRLC-LINKS: REQ-TC-1113
/// Each value of a `Why::Again` miss as a miss of its own.
fn again_alone(miss: &Miss) -> impl Iterator<Item = Miss> + '_ {
    let vals = match miss {
        Miss::Registers(Why::Again(v)) if v.len() > 1 => v.as_slice(),
        _ => &[],
    };
    vals.iter()
        .map(|v| Miss::Registers(Why::Again(vec![v.clone()])))
}

/// A scored set of second loads (REQ-TC-1112): whether its addressing misses, file and group
/// excess, the second loads, and whether it is placed afresh (lower is better).
type Score = (bool, usize, usize, usize, bool);

// TRLC-LINKS: REQ-TC-1112, REQ-TC-1113
/// Whether two repairs rewrote and set the same.
fn same_fix(a: &Fix, b: &Fix) -> bool {
    a.rounds == b.rounds && a.p.apart == b.p.apart && a.p.gap == b.p.gap
}

// TRLC-LINKS: REQ-TC-1112
/// `f`'s description placed at `ii` from `carry` (patched, or afresh when that scores better;
/// see [`crate::ims::swing::build`]) and its addressing repaired as the next round does it:
/// whether the addressing still misses (an index register short), and the pre-colour
/// `(file, group)` register excess; `None` when it does not place.
fn placed_excess(
    (cx, ii): (&Ctx, i32),
    f: &mut Fix,
    carry: &Option<Carry>,
) -> Option<(bool, usize, usize)> {
    let base = f.rewritten(cx);
    let d = f.candidate(&base);
    let rcx = Ctx::rewritten(&d, cx.orig, cx.m);
    let mut s = crate::ims::swing::build(&rcx, (ii, &f.p), (carry.as_ref(), false)).ok()?;
    let short = crate::ims::swing::addr_fix::ensure(&mut s, false).is_err();
    s.split_loads();
    let rep = crate::ims::swing::eval::evaluate(&s);
    Some((short, rep.file_excess, rep.grp_excess))
}

/// The pilot's least file excess (register-rows over the file) that plans the second loads
/// (REQ-TC-1111): a pilot nearer the file is patched as before.
const PLAN_EXCESS: usize = 32;

// TRLC-LINKS: REQ-TC-1111
/// Whether this miss plans the II's second loads: with [`Params::regp`], the first
/// `Why::Again` miss of the II, on a pilot whose file excess is at least [`PLAN_EXCESS`].
fn plan_due(st: &AtIiState, (cx, ii): (&Ctx, i32), miss: &Miss) -> bool {
    if st.planned || !again_miss(st, miss) {
        return false;
    }
    crate::ims::swing::prune::carry_excess(cx, (ii, &st.fix.p), &st.carry)
        .is_some_and(|(file, _)| file >= PLAN_EXCESS)
}

// TRLC-LINKS: REQ-TC-1111
/// Whether a stalled II plans its second loads again instead of stopping: with
/// [`Params::regp`], after a first plan, at most [`REPLANS`] times an II, on a `Why::Again`
/// miss.
fn refresh_due(st: &AtIiState, miss: &Miss) -> bool {
    st.planned && st.replans < REPLANS && again_miss(st, miss)
}

// TRLC-LINKS: REQ-TC-1111
/// Whether `miss` is a `Why::Again` miss of a run that plans second loads
/// ([`crate::rows::Params::plans`]).
fn again_miss(st: &AtIiState, miss: &Miss) -> bool {
    st.fix.p.plans() && matches!(miss, Miss::Registers(Why::Again(_)))
}

/// The times an II plans its second loads again after a stall (REQ-TC-1111).
const REPLANS: usize = 3;

// TRLC-LINKS: REQ-TC-1111
/// The second loads are planned: the next run places the ops afresh around them instead of
/// patching the pilot's times (after a stall: the stall gate starts again).
fn planned(st: &mut AtIiState, (ii, stalled, log): (i32, bool, bool)) {
    st.replans += usize::from(stalled);
    if stalled {
        st.gate = crate::ims::swing::prune::SwingGate::new();
    }
    st.planned = true;
    st.carry = None;
    if log {
        let n = st.fix.rounds.last().map_or(0, Vec::len);
        eprintln!("swing {ii}: planned {n} second load(s)");
    }
}

// TRLC-LINKS: REQ-TC-1011
/// Before running `judged` under `Params::swing`, if `true_pack_slack < 0` (the unsplit
/// description cannot form enough consistent `(Mul, Alu)` pairs for `ii`), immediately apply
/// budgeted shared `(Mul, Alu)` load splits instead of burning a full failing `Times` round.
fn swing_presplit_deficit(
    cx: &Ctx,
    (ii, round, log): (i32, usize, bool),
    (base, fix): (&Desc, &mut Fix),
) -> bool {
    if !fix.p.swing || fix.p.serial || fix.rounds.len() >= 4 {
        return false;
    }
    let slack = crate::ims::swing::orient::true_pack_slack(cx, ii, &fix.p.apart);
    if slack >= 0 {
        return false;
    }
    let need = (-slack) as usize;
    let pick =
        crate::ims::swing::reload_fix::pick_times_splits((cx, ii, &fix.p), base, (need, false));
    if !fix.push_non_empty(pick) {
        return false;
    }
    if log {
        eprintln!(
            "swing {ii} r{round}: pre-split {} shared load(s) for pair deficit {need}",
            fix.rounds.last().map_or(0, Vec::len)
        );
    }
    true
}

// TRLC-LINKS: REQ-TC-973
/// Pre-round sound feasibility check under `Params::swing`; logs and returns `true` to prune.
fn swing_pruned(cx: &Ctx, (ii, round, log): (i32, usize, bool), p: &Params) -> bool {
    if !p.swing || p.serial {
        return false;
    }
    let Some(why) = crate::ims::swing::prune::infeasible_reason(cx, ii, p) else {
        return false;
    };
    if log {
        eprintln!("swing {ii} r{round}: prune ({why})");
    }
    true
}

// TRLC-LINKS: REQ-TC-973, REQ-TC-919, REQ-TC-1010
/// Heuristic early stop under `Params::swing` when register rounds stall on `file_excess > 0`
/// (not a sound lower bound; skipped whenever `file_excess == 0` or excess is still falling, and
/// grants one reset on the first `Why::Full` miss before any scratch spill has been tried).
fn swing_stalled(
    gate: &mut crate::ims::swing::prune::SwingGate,
    (cx, ii): (&Ctx, i32),
    (fix, carry, miss, log): (&Fix, &Option<Carry>, &Miss, bool),
) -> bool {
    let p = &fix.p;
    if !p.swing || p.serial || !matches!(miss, Miss::Registers(_)) {
        return false;
    }
    let Some(ex) = crate::ims::swing::prune::carry_excess(cx, (ii, p), carry) else {
        return false;
    };
    let Some(why) = gate.check(cx, ex) else {
        return false;
    };
    if grant_first_full_reset(fix, miss, ex.0) {
        *gate = crate::ims::swing::prune::SwingGate::new();
        return false;
    }
    if log {
        eprintln!("swing {ii}: early-stop ({why})");
    }
    true
}

// TRLC-LINKS: REQ-TC-973, REQ-TC-919
/// Whether a first `Why::Full` miss before any scratch spill gets one stall-gate reset.
fn grant_first_full_reset(fix: &Fix, miss: &Miss, ex: usize) -> bool {
    if !matches!(miss, Miss::Registers(Why::Full(_))) || fix.has_scratch_spill() {
        return false;
    }
    fix.rounds.len() < 10 && ex <= 64
}

// TRLC-LINKS: REQ-TC-911
/// Log one core repair round under `KSYN_CLIMBLOG` (keeping non-swing log shape unchanged).
fn log_core_round(
    (ii, round, ms): (i32, usize, u128),
    (fix, carry, miss): (&Fix, &Option<Carry>, &Miss),
) {
    if fix.p.swing {
        eprintln!(
            "core {ii} r{round}: {miss:?} (apart={}, rewrites={}, hot={}, pairs={:?}) ({ms} ms)",
            fix.p.apart.len(),
            fix.rounds.len(),
            fix.p.hot.len(),
            fix.p.pairs
        );
    } else {
        eprintln!("core {ii}: {miss:?}{} ({ms} ms)", fix.offered(carry));
    }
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
        offers: Vec::new(),
        forced: Default::default(),
        batch: None,
    };
    for _ in 0..4 * REPAIRS {
        let d = fix.rewritten(cx);
        let rcx = Ctx::rewritten(&d, cx.orig, cx.m);
        let c = if fix.rounds.is_empty() { cx } else { &rcx };
        let Some(len) = length(c, &fix.p) else {
            return Ok(None);
        };
        let miss = match serial_at(c, len, &fix.p) {
            Ok(sched) => return Ok(Some(fix.hit(sched, (&d, &[])))),
            Err(Miss::Capped(note)) => return Err(Capped::loud(note)),
            Err(m) => m,
        };
        if log {
            eprintln!("serial {len}: {miss:?}");
        }
        if !fix.repair(&d, (None, &miss)) {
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
        miss = match judged(c, (ii, false), (p, &mut None)) {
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
