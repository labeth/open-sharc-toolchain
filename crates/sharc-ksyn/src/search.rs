// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The search over attempts (docs/design/ksyn.md section 5): for II from the lower bound up,
//! a budget of seeded attempts; the budget counts attempts, so results are deterministic.

use std::collections::BTreeMap;

use crate::ir::Kind;
use crate::prep::Ctx;
use crate::rng::Rng;
use crate::sched::{Attempt, Knobs, Schedule};
use crate::spill::Spill;

/// Search limits and settings.
#[derive(Clone, Debug)]
pub struct Budget {
    /// Attempts per II.
    pub attempts: u32,
    /// How many II values above the lower bound to try.
    pub ii_span: i32,
    pub seed: u64,
    /// Iterations in flight allowed: with [`Budget::robust`] each attempt draws its own
    /// limit up to this, else every attempt has it (REQ-TC-841).
    pub stages: i32,
    /// Hill-climbing steps per II after the restarts.
    pub climb: u32,
    /// Start the II sweep here when above the bound.
    pub min_ii: i32,
    /// Knobs fixed for every attempt (name and value, see [`KNOB_SETTERS`]).
    pub fix: Vec<(String, f64)>,
    /// Log the climb's progress to standard error.
    pub log: bool,
    /// Dump the best loose attempt of an II without a schedule to standard error.
    pub dump: bool,
    /// [`Knobs::robust`] for every attempt (default on).
    pub robust: bool,
    /// Spill rounds per II and values spilled per round at most (REQ-TC-843; robust
    /// rules only; default none). A caller that allows rounds schedules the description
    /// [`Found::spills`] gives (`spill::apply_rounds`, `Ctx::rewritten`).
    pub spill: (usize, usize),
    /// With [`Budget::robust`]: the share, in percent of [`Budget::attempts`] and
    /// [`Budget::climb`], of a second search with the register-pressure rules (REQ-TC-844..846,
    /// [`Knobs::pressure`]) at the IIs below the one the first search, without them and with
    /// the whole budget, finds (REQ-TC-847: a fixed portfolio, so no description gets worse
    /// than without the rules; 0: off; default 100).
    pub pressure: u32,
    /// With the pressure rules: let exit-guard rounds make values again after the guard
    /// instead of spilling them when that is cheaper (REQ-TC-857; default on).
    pub remat: bool,
    /// With [`Budget::robust`]: the constructive core (REQ-TC-878): 0 off (the default), 1 the core at
    /// each II before the seeded searches below its result and the serial schedule when
    /// nothing else stands, 2 the core and the serial schedule alone.
    pub core: u8,
    /// With the core: the exact times phase's effort per run in SAT conflicts (REQ-TC-895;
    /// 0, the default: off). An effort, never a time, so the result does not depend on the
    /// machine's speed or load.
    pub exact: u64,
    /// The wall-clock safety cap of each SAT solve in milliseconds (`None`: the default,
    /// [`crate::rows::CAP_MS`]); a search it stops fails (`Decline::capped`), it never
    /// gives another result. Not part of the cache key.
    pub cap_ms: Option<u64>,
    /// With the exact times: a run of the core after a repair starts from the times of the
    /// run before it (REQ-TC-906, [`crate::rows::Params::warm`]; default off).
    pub warm: bool,
    /// With the exact times: chain-step counting (REQ-TC-908,
    /// [`crate::rows::Params::chains`]; default off).
    pub chains: bool,
    /// With the exact times: second loads and keep-aparts as choices of the times
    /// (REQ-TC-909, [`crate::rows::Params::choose`]; default off).
    pub choose: bool,
    /// With chain-step counting: level chains (REQ-TC-910, [`crate::rows::Params::levels`];
    /// default off).
    pub levels: bool,
    /// With the core: cone-wave swing modulo scheduler with balanced MF orientation and
    /// dynamic pair consistency (REQ-TC-911, REQ-TC-912, [`crate::rows::Params::swing`];
    /// default off).
    pub swing: bool,
    /// With the swing times: planned second loads (REQ-TC-1110,
    /// [`crate::rows::Params::regp`]: a level, 2 adds REQ-TC-1112; default 0, off).
    pub regp: u8,
    /// With the swing times: the II descent (REQ-TC-1200, docs/design/ksyn.md 5.10): after
    /// the sweep, at most this many IIs below the best schedule so far are run again, seeded
    /// with its times placed again at the lower II (0, the default: off).
    pub descent: u32,
    /// With the core: the IIs searched at once, on as many threads (REQ-TC-1061; 0 and 1: one
    /// at a time, the default). The kernel is the same at any count: each II's run depends on
    /// the II alone and the lowest II with a schedule wins. Not part of the cache key.
    pub jobs: u32,
    /// With the core: the search's effort budget in [`crate::effort`] steps over the IIs in
    /// order from the bound (REQ-TC-1062; 0, the default: none). Before each round of an II
    /// the effort of the IIs below it and of the II's own rounds so far is compared with it;
    /// once spent, no II above is tried and the search keeps what it found (the serial
    /// schedule when nothing). An effort, never a time, so the kernel does not depend on the
    /// machine; part of the cache key.
    pub effort: u64,
}

/// The bus accesses one spill adds (its store and its reload).
pub const SPILL_ACCESSES: usize = 2;

impl Default for Budget {
    // TRLC-LINKS: REQ-TC-782, REQ-TC-840
    fn default() -> Budget {
        Budget {
            attempts: 0,
            ii_span: 0,
            seed: 0,
            stages: 0,
            climb: 0,
            min_ii: 0,
            fix: Vec::new(),
            log: false,
            dump: false,
            robust: true,
            spill: (0, SPILLS_PER_ROUND),
            pressure: PRESSURE_SHARE,
            remat: true,
            core: 0,
            exact: 0,
            cap_ms: None,
            warm: false,
            chains: false,
            choose: false,
            levels: false,
            swing: false,
            regp: 0,
            descent: 0,
            jobs: 1,
            effort: 0,
        }
    }
}

// TRLC-LINKS: REQ-TC-781
/// The lower bound of II of a one-stage search ([`crate::bound`]): compute fields, data
/// buses, recurrences and the iteration's critical path.
pub fn ii_bound(cx: &Ctx) -> i32 {
    crate::bound::Bounds::of(cx, 1).top().ii.max(1)
}

/// The [`Knobs::pairs`] limits an exact attempt retries with when its accesses ran out of
/// index or modify registers, most pairs first.
const PAIRS: [i32; 3] = [6, 3, 0];

/// A knob setter: the knob's name and how a value sets it.
type KnobSetter = (&'static str, fn(&mut Knobs, f64));

/// The knobs [`Budget::fix`] may set.
pub const KNOB_SETTERS: [KnobSetter; 20] = [
    ("window", |k, f| k.window = f as usize),
    ("prog_w", |k, f| k.prog_w = f),
    ("reach", |k, f| k.reach = f as i32),
    ("keep", |k, f| k.keep = f as i32),
    ("press", |k, f| k.press = f as u32),
    ("pull", |k, f| k.pull = f != 0.0),
    ("strict", |k, f| k.strict = f != 0.0),
    ("min_room", |k, f| k.min_room = f as i32),
    ("pre", |k, f| k.pre = f as i32),
    ("rotation", |k, f| k.rotation = f as i32),
    ("single", |k, f| k.single = f != 0.0),
    ("short", |k, f| k.short = f != 0.0),
    ("chunk", |k, f| k.chunk = f as usize),
    ("share", |k, f| {
        k.share.iter_mut().for_each(|s| *s = f != 0.0)
    }),
    ("noise", |k, f| k.noise.iter_mut().for_each(|n| *n *= f)),
    ("pm_first", |k, f| k.pm_first = f != 0.0),
    ("best_fit", |k, f| k.best_fit = f != 0.0),
    ("lone", |k, f| k.lone = f != 0.0),
    ("late", |k, f| k.late = f as i32),
    ("reserve", |k, f| k.reserve = f as i32),
];

// TRLC-LINKS: REQ-TC-782
/// Parse `name=value,...` knob settings for [`Budget::fix`] (unknown names are kept and
/// ignored; a missing or bad value is 0).
pub fn parse_fix(text: &str) -> Vec<(String, f64)> {
    text.split(',')
        .filter(|kv| !kv.is_empty())
        .map(|kv| {
            let (key, val) = kv.split_once('=').unwrap_or((kv, ""));
            (key.to_string(), val.parse().unwrap_or(0.0))
        })
        .collect()
}

/// Draws of [`Knobs::late`] for robust attempts (REQ-TC-844): off, or the consumer gap
/// a load-only compute may run ahead by.
const LATE: [i32; 5] = [-1, 0, 1, 2, 4];

// TRLC-LINKS: REQ-TC-782
/// The drawn knobs of attempt `seed`.
fn knobs_raw(cx: &Ctx, seed: u64, stages: i32) -> Knobs {
    let mut r = Rng::new(seed);
    let n = cx.g.ops.len();
    let noise_amp = r.range(0.0, 4.0);
    Knobs {
        window: r.pick(&[8usize, 12, 16, 24, 32, 48, 1000]),
        prog_w: r.range(0.0, 3.0),
        noise: (0..n).map(|_| r.range(0.0, noise_amp)).collect(),
        rotation: r.pick(&[4, 6, 8, 10]),
        pm_first: r.unit() < 0.5,
        reach: r.pick(&[4, 6, 8, 12, 16]),
        share: (0..cx.d.vals.len()).map(|_| r.unit() < 0.5).collect(),
        best_fit: r.unit() < 0.5,
        stages,
        press: r.pick(&[0u32, 2, 3, 4, 6]),
        keep: r.pick(&[1, 2, 4, 8, 16, 1000]),
        pull: r.unit() < 0.7,
        strict: r.unit() < 0.7,
        min_room: r.pick(&[8, 16, 24, 32, 48]),
        pre: r.pick(&[0, 1, 2, 3, 4, 6]),
        chunk: r.pick(&[0, 0, 8, 12, 16, 20, 24]),
        chunk_noise: {
            let a = r.range(0.0, 1.2);
            (0..n).map(|_| r.range(-a, a)).collect()
        },
        trace: false,
        slack: 0,
        single: false,
        short: r.unit() < 0.5,
        lone: r.unit() < 0.5,
        pairs: -1,
        robust: false,
        late: -1,
        reserve: crate::press::RESERVE,
        pressure: false,
        core: None,
    }
}

/// A neighbour move of [`Search::mutate`]: copies one knob (or part of one) from `other`.
type Move = fn(&mut Knobs, &Knobs, &mut Rng);

/// The moves of [`Search::mutate`], by draw (the last does nothing).
const MOVES: [Move; 10] = [
    |m, o, _| m.window = o.window,
    |m, o, _| m.prog_w = o.prog_w,
    |m, o, _| m.press = o.press,
    |m, o, _| m.keep = o.keep,
    |m, o, _| m.reach = o.reach,
    |m, _, r| {
        let v = (r.next_u64() % m.share.len() as u64) as usize;
        m.share[v] = !m.share[v];
    },
    |m, o, _| m.pre = o.pre,
    |m, o, _| m.chunk = o.chunk,
    |m, o, r| {
        let c = (r.next_u64() % m.chunk_noise.len() as u64) as usize;
        m.chunk_noise[c] = o.chunk_noise[c];
    },
    |m, o, _| {
        m.short = o.short;
        m.min_room = o.min_room;
        m.stages = o.stages;
        m.late = o.late;
        m.reserve = o.reserve;
    },
];

/// The best schedule found and how it was found.
#[derive(Clone, Debug)]
pub struct Found {
    pub sched: Schedule,
    pub seed: u64,
    pub tried: u32,
    /// The knobs of the attempt that made it (its replay, [`replay`]).
    pub knobs: Knobs,
    /// The spill rounds of the description it schedules ([`crate::spill::apply_rounds`];
    /// none: the description itself).
    pub spills: Vec<Vec<Spill>>,
    /// The strategy that made it: `search`, `pressure`, `core` or `serial`.
    pub layer: &'static str,
}

/// How often failed attempts named a value as a spill candidate, their summed ages, and
/// per use op how often it was placed by then.
#[derive(Clone, Debug, Default)]
struct Tally {
    n: u32,
    age: i64,
    placed: BTreeMap<usize, u32>,
}

/// Spill rounds tried at one II after the description (or the last rounds) missed
/// ([`Budget::spill`]).
pub const SPILL_ROUNDS: usize = 3;
/// The version of the search's policy in the cache key ([`crate::cache::key`], REQ-TC-975,
/// REQ-TC-1013): raised whenever a change to the search can give another schedule for the same
/// description and budget, so records of the older search are searched again.
pub const SEARCH_POLICY: u32 = 4;
/// Values spilled per round at most ([`Budget::spill`]).
pub const SPILLS_PER_ROUND: usize = 4;

/// A schedule found at an II: the schedule, its seed or climb step, its knobs.
type Hit = (Schedule, u64, Knobs);

/// The best failed attempt so far: score, knobs and its loose schedule.
type Best = Box<(i64, Knobs, Option<Schedule>)>;

/// One search: the kernel, the budget and the attempts made.
struct Search<'c, 'a> {
    cx: &'c Ctx<'a>,
    b: Budget,
    tried: u32,
    /// Why attempts missed, per II: (II, reason) and how many.
    misses: std::cell::RefCell<BTreeMap<(i32, String), u32>>,
    /// The spill candidates failed attempts named.
    wishes: std::cell::RefCell<Wishes>,
}

/// The failed attempts that were counted and the spill candidates they named, per value.
#[derive(Clone, Debug, Default)]
struct Wishes {
    fails: u32,
    vals: BTreeMap<usize, Tally>,
}

impl Search<'_, '_> {
    // TRLC-LINKS: REQ-TC-840
    /// Count a missed attempt at `ii` for `why`.
    fn miss(&self, ii: i32, why: String) {
        *self.misses.borrow_mut().entry((ii, why)).or_insert(0) += 1;
    }

    // TRLC-LINKS: REQ-TC-843
    /// Count the spill candidates of failed attempt `f`.
    fn wish(&self, f: &crate::sched::Fail) {
        let mut all = self.wishes.borrow_mut();
        all.fails += 1;
        for w in &f.wishes {
            let t = all.vals.entry(w.val).or_default();
            t.n += 1;
            t.age += i64::from(w.age);
            for &o in &w.placed {
                *t.placed.entry(o).or_insert(0) += 1;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-843
    /// The next spill round from the candidates: the values named most (by summed age) that
    /// at least a tenth of the failed attempts named, each with the uses most attempts
    /// had placed reading it directly.
    fn spill_round(&self, most: usize) -> Vec<Spill> {
        let all = self.wishes.borrow();
        let often = |t: &Tally| t.n >= 2 && 10 * t.n >= all.fails;
        let mut vals: Vec<(&usize, &Tally)> = all.vals.iter().filter(|(_, t)| often(t)).collect();
        vals.sort_by_key(|(v, t)| (std::cmp::Reverse(t.age), **v));
        vals.iter()
            .take(most)
            .map(|(&val, t)| Spill {
                again: false,
                skip: false,
                remat: false,
                val,
                direct: t
                    .placed
                    .iter()
                    .filter(|(_, &n)| 2 * n > t.n)
                    .map(|(&o, _)| o)
                    .collect(),
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-782
    /// The knobs of attempt `seed`: drawn, loads kept within the body (the emitter's
    /// rotation, docs/design/ksyn.md 3.2; the draw stays for seed stability), then
    /// [`Budget::fix`] applied.
    fn knobs(&self, seed: u64) -> Knobs {
        let mut k = knobs_raw(self.cx, seed, self.b.stages);
        k.pre = 0;
        k.robust = self.b.robust;
        if k.robust && self.b.stages > 1 {
            let draw = Rng::new(seed ^ 0x5354_4147_4553).next_u64();
            k.stages = 1 + (draw % self.b.stages as u64) as i32;
        }
        k.pressure = k.robust && self.b.pressure > 0;
        if k.pressure {
            let draw = Rng::new(seed ^ 0x4c41_5445).next_u64();
            k.late = LATE[(draw % LATE.len() as u64) as usize];
            k.reserve = 1 + ((draw >> 16) % 4) as i32;
        }
        for (key, f) in &self.b.fix {
            if let Some((_, set)) = KNOB_SETTERS.iter().find(|s| s.0 == key) {
                set(&mut k, *f);
            }
        }
        k
    }

    // TRLC-LINKS: REQ-TC-782
    /// An attempt at `ii`, or its score (ops placed, or how short the same knobs make the
    /// kernel with a few spare instructions) and that longer schedule.
    fn graded(&mut self, ii: i32, kn: &Knobs) -> Result<Schedule, (i64, Option<Schedule>)> {
        self.tried += 1;
        let loose_kn = Knobs {
            slack: 12,
            ..kn.clone()
        };
        let loose = match Attempt::new(self.cx, ii, &loose_kn).run() {
            Ok(s) => s,
            Err(f) => {
                self.loose_missed(ii, &loose_kn, &f);
                self.wish(&f);
                return Err((f.placed as i64, None));
            }
        };
        if loose.length() <= ii * kn.stages.max(1) {
            if let Some(s) = self.exact(ii, kn) {
                return Ok(s);
            }
        } else {
            self.miss(
                ii,
                "placement: the iteration needs more than II instructions".into(),
            );
        }
        Err((100_000 - i64::from(loose.length()), Some(loose)))
    }

    // TRLC-LINKS: REQ-TC-782, REQ-TC-840
    /// Count loose attempt `kn`'s failure `f` at `ii`; with [`Budget::log`] print it, and
    /// with `KSYN_FAILDUMP` also the parts it placed.
    fn loose_missed(&self, ii: i32, kn: &Knobs, f: &crate::sched::Fail) {
        self.miss(ii, f.class());
        if !self.b.log {
            return;
        }
        eprintln!(
            "loose {ii}: placed {} {}",
            f.placed,
            &f.msg[..f.msg.len().min(900)]
        );
        if std::env::var_os("KSYN_FAILDUMP").is_some() {
            let tk = Knobs {
                trace: true,
                ..kn.clone()
            };
            let _ = Attempt::new(self.cx, ii, &tk).run();
        }
    }

    // TRLC-LINKS: REQ-TC-782
    /// The exact attempt at `ii` once the loose one fits: with fewer loads moved before the
    /// iteration's start until one succeeds that the emitter can lay out and address and
    /// whose emitted loop the exact evaluator times at `ii` cycles per iteration (so the
    /// search's II order is the evaluator's order).
    fn exact(&self, ii: i32, kn: &Knobs) -> Option<Schedule> {
        (0..=kn.pre).rev().find_map(|pre| {
            let k = Knobs { pre, ..kn.clone() };
            match self.exact_one(ii, &k) {
                Err(true) if kn.pairs < 0 && kn.robust => PAIRS
                    .iter()
                    .find_map(|&pairs| self.exact_one(ii, &Knobs { pairs, ..k.clone() }).ok()),
                r => r.ok(),
            }
        })
    }

    // TRLC-LINKS: REQ-TC-782, REQ-TC-840
    /// One exact attempt with knobs `k` that emits and times at `ii`; `Err(true)` when only
    /// the addressing failed (index or modify registers ran out).
    fn exact_one(&self, ii: i32, k: &Knobs) -> Result<Schedule, bool> {
        let s = Attempt::new(self.cx, ii, k).run().map_err(|f| {
            self.miss(ii, f.class());
            self.wish(&f);
            if self.b.log {
                eprintln!(
                    "exact {ii}: placed {} {}",
                    f.placed,
                    &f.msg[..f.msg.len().min(400)]
                );
            }
            false
        })?;
        self.evaluated(&s).map(|()| s)
    }

    // TRLC-LINKS: REQ-TC-782, REQ-TC-783
    /// Schedule `s` emits, and the evaluator's cycles per iteration of the emitted loop (the
    /// guard not taken) are its II.
    fn evaluated(&self, s: &Schedule) -> Result<(), bool> {
        let k = match crate::emit::emit(self.cx, s) {
            Ok(k) => k,
            Err(e) => {
                if self.b.log {
                    eprintln!("ii {}: emit: {e}", s.ii);
                }
                self.miss(s.ii, format!("emit: {e}"));
                return Err(e.starts_with("out of index") || e.starts_with("out of modify"));
            }
        };
        let steady = crate::timing::steady(self.cx, &k);
        if steady == Ok(i64::from(s.ii)) {
            return Ok(());
        }
        self.miss(
            s.ii,
            "timing: the emitted loop takes more than II cycles".into(),
        );
        if self.b.log {
            eprintln!("ii {}: the evaluator gives {steady:?} per iteration", s.ii);
        }
        Err(false)
    }

    // TRLC-LINKS: REQ-TC-782
    /// A directed neighbour: an op of the last instructions of `s` and the chain of
    /// predecessors that made it late move up in priority.
    fn boost(&self, k: &Knobs, s: &Schedule, r: &mut Rng) -> Knobs {
        let cx = self.cx;
        let mut m = k.clone();
        let n = cx.g.ops.len();
        let mut time = vec![i32::MIN; n];
        for p in &s.parts {
            time[p.op] = time[p.op].max(p.t);
        }
        let computed = |o: usize| !matches!(cx.g.ops[o].kind, Kind::Load { .. });
        let len = s.length();
        let late: Vec<usize> = (0..n)
            .filter(|&o| time[o] >= len - 4 && computed(o))
            .collect();
        if late.is_empty() {
            return m;
        }
        let mut o = Some(r.pick(&late));
        let d = r.range(0.5, 3.0);
        for _ in 0..12 {
            let Some(x) = o else { break };
            m.noise[x] -= d;
            o = cx.ins[x]
                .iter()
                .map(|&e| cx.g.edges[e])
                .filter(|e| e.dist == 0 && time[e.from] > i32::MIN && computed(e.from))
                .max_by_key(|e| time[e.from] + e.lat)
                .map(|e| e.from);
        }
        m
    }

    // TRLC-LINKS: REQ-TC-782
    /// A neighbour of `k`: a few ops' priority noise redrawn, now and then another knob.
    fn mutate(&self, k: &Knobs, r: &mut Rng) -> Knobs {
        let mut m = k.clone();
        let n = m.noise.len();
        let amp = m.noise.iter().copied().fold(1.0, f64::max);
        for _ in 0..1 + r.next_u64() % 6 {
            let o = (r.next_u64() % n as u64) as usize;
            m.noise[o] = r.range(0.0, amp);
        }
        let other = self.knobs(r.next_u64());
        let mv = MOVES[(r.next_u64() % 10) as usize];
        mv(&mut m, &other, r);
        m
    }

    // TRLC-LINKS: REQ-TC-782
    /// Seeded restarts at `ii`: a schedule and its seed, or the best failed attempt.
    fn restarts(&mut self, ii: i32) -> Result<Hit, Option<Best>> {
        let mut best: Option<Best> = None;
        for k in 0..self.b.attempts {
            let seed = self.b.seed ^ (u64::from(k) << 20) ^ ii as u64;
            let kn = self.knobs(seed);
            match self.graded(ii, &kn) {
                Ok(s) => return Ok((s, seed, kn)),
                Err((p, l)) if best.as_ref().is_none_or(|b| p > b.0) => {
                    best = Some(Box::new((p, kn, l)))
                }
                Err(_) => {}
            }
        }
        Err(best)
    }

    // TRLC-LINKS: REQ-TC-782
    /// Hill climbing at `ii` from `best`: a schedule and its step, or the best reached.
    fn climb(&mut self, ii: i32, best: Best) -> Result<Hit, Best> {
        let (mut score, mut cur, mut loose) = *best;
        let mut r = Rng::new(self.b.seed ^ ii as u64);
        for step in 0..self.b.climb {
            let m = match &loose {
                Some(l) if r.unit() < 0.5 => self.boost(&cur, l, &mut r),
                _ => self.mutate(&cur, &mut r),
            };
            match self.graded(ii, &m) {
                Ok(s) => return Ok((s, u64::from(step), m)),
                Err((p, l)) if p >= score => {
                    self.log_score((ii, step), p, score);
                    (score, cur, loose) = (p, m, l);
                }
                Err(_) => {}
            }
        }
        Err(Box::new((score, cur, loose)))
    }

    // TRLC-LINKS: REQ-TC-782
    /// With [`Budget::log`], a better score `p` than `score` at step `step` of `ii`.
    fn log_score(&self, (ii, step): (i32, u32), p: i64, score: i64) {
        if p > score && self.b.log {
            eprintln!("ii {ii} step {step}: score {p}");
        }
    }

    // TRLC-LINKS: REQ-TC-782
    /// Restarts, then hill climbing from the attempt that placed most: the first schedule
    /// found at `ii`, with its seed.
    fn at_ii(&mut self, ii: i32) -> Option<Hit> {
        let best = match self.restarts(ii) {
            Ok(found) => return Some(found),
            Err(best) => best?,
        };
        if self.b.log {
            eprintln!("ii {ii} restarts: score {}", best.0);
        }
        self.climb(ii, best).map_err(|b| self.dump(ii, b)).ok()
    }

    // TRLC-LINKS: REQ-TC-782
    /// With [`Budget::dump`], the best knobs at `ii` and their loose schedule.
    fn dump(&self, ii: i32, best: Best) {
        if !self.b.dump {
            return;
        }
        let (_, k, _) = *best;
        let k = Knobs { trace: true, ..k };
        eprintln!("best knobs: {k:?}");
        if let Ok(s) = Attempt::new(self.cx, ii, &Knobs { slack: 12, ..k }).run() {
            crate::sched::dump(self.cx, &s);
        }
    }
}

// TRLC-LINKS: REQ-TC-782
/// Search: II from the bound up; at each, restarts and climbing. The first II with a
/// schedule wins.
pub fn search(cx: &Ctx, b: Budget) -> Option<Found> {
    search_why(cx, b).ok()
}

/// Why a search found no schedule: the bounds and what stopped the attempts.
#[derive(Clone, Debug)]
pub struct Decline {
    /// The bounds of II ([`crate::bound::Bounds::text`]).
    pub bounds: String,
    /// The IIs tried.
    pub iis: (i32, i32),
    /// Per II tried, the commonest reasons attempts missed and how often.
    pub misses: Vec<(i32, String, u32)>,
    /// The wall-clock safety cap stopped the core (its note): the search failed, whatever
    /// else it found.
    pub capped: Option<String>,
}

impl std::fmt::Display for Decline {
    // TRLC-LINKS: REQ-TC-840
    /// The bound, then for the lowest and the highest II tried the main reason.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(note) = &self.capped {
            return write!(f, "stopped by the safety cap: {note}");
        }
        if self.iis.1 < self.iis.0 {
            return write!(f, "no II tried: {}", self.bounds);
        }
        write!(
            f,
            "no schedule at II {}..={}; bound {}",
            self.iis.0, self.iis.1, self.bounds
        )?;
        for ii in [self.iis.0, self.iis.1] {
            let mut at: Vec<&(i32, String, u32)> =
                self.misses.iter().filter(|m| m.0 == ii).collect();
            at.sort_by_key(|m| std::cmp::Reverse(m.2));
            let top: Vec<String> = at
                .iter()
                .take(2)
                .map(|m| format!("{} x{}", m.1, m.2))
                .collect();
            write!(f, "; at II {ii}: {}", top.join(", "))?;
            if self.iis.0 == self.iis.1 {
                break;
            }
        }
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-782, REQ-TC-840, REQ-TC-847
/// [`search`], or why it found nothing.
pub fn search_why(cx: &Ctx, b: Budget) -> Result<Found, Decline> {
    let p = Plan::of(cx, &b);
    let made = match p.core {
        0 => Ok(None),
        _ => core_iis(cx, &b, (p.lb, p.cap)),
    };
    p.finish(cx, &b, made)
}

/// The IIs of a search: its bounds, the IIs from the bound, the constructive core's mode and
/// the last II its core runs.
struct Plan {
    bounds: crate::bound::Bounds,
    lb: i32,
    top: i32,
    core: u8,
    /// The core runs only up to the serial length: above it the serial schedule is better.
    cap: i32,
}

impl Plan {
    // TRLC-LINKS: REQ-TC-782, REQ-TC-878
    /// The plan of searching `cx` with budget `b`.
    fn of(cx: &Ctx, b: &Budget) -> Plan {
        let bounds = crate::bound::Bounds::of(cx, b.stages);
        let lb = bounds.top().ii.max(1).max(b.min_ii);
        let top = lb + b.ii_span;
        let core = if b.robust { b.core } else { 0 };
        let cap = (core > 0)
            .then(|| crate::core::serial_length(cx))
            .flatten()
            .map_or(top, |len| top.min(len));
        Plan {
            bounds,
            lb,
            top,
            core,
            cap,
        }
    }

    // TRLC-LINKS: REQ-TC-898
    /// The decline of a search the safety cap stopped.
    fn capped(&self, c: crate::core::Capped) -> Decline {
        Decline {
            capped: Some(c.0),
            ..no_core(&self.bounds, (self.lb, self.top))
        }
    }

    // TRLC-LINKS: REQ-TC-782, REQ-TC-840, REQ-TC-847, REQ-TC-878
    /// The search's result from what its core `made`: that, else (the core alone) the serial
    /// schedule, else the seeded search below it.
    fn finish(
        &self,
        cx: &Ctx,
        b: &Budget,
        made: Result<Option<Found>, crate::core::Capped>,
    ) -> Result<Found, Decline> {
        let made = made.map_err(|c| self.capped(c))?;
        let top = made.as_ref().map_or(self.top, |f| f.sched.ii - 1);
        let last = |b: &Budget| match made {
            Some(f) => Ok(Some(f)),
            None => serial(cx, b),
        };
        if self.core == 2 || top < self.lb {
            let got = last(b).map_err(|c| self.capped(c))?;
            return got.ok_or_else(|| no_core(&self.bounds, (self.lb, top)));
        }
        match seeded(cx, b, (self.lb, top)) {
            Ok(f) => Ok(f),
            Err(d) => last(b).map_err(|c| self.capped(c))?.ok_or(d),
        }
    }
}

/// A form of a loop's kernel in a race (REQ-TC-1271): the description as the search sees it,
/// the budget, and what an earlier search of it left.
pub struct Form<'c, 'a> {
    pub cx: &'c Ctx<'a>,
    pub b: Budget,
    pub prior: Prior,
}

impl std::fmt::Debug for Form<'_, '_> {
    // TRLC-LINKS: REQ-TC-1271
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Form")
            .field("b", &self.b)
            .field("prior", &self.prior)
            .finish_non_exhaustive()
    }
}

/// What is known of a form's search before a race.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prior {
    /// Nothing: the form is searched.
    None,
    /// The II of its result (a record of the cache): it is not searched, and it caps the
    /// others as its search would.
    Found(i32),
    /// An earlier race found that its core's sweep has no schedule below this II
    /// (REQ-TC-1272): when the race caps it there or lower, it is beaten without a run.
    Above(i32),
    /// Nothing, and the form is searched whole: no rival caps it (a caller whose choice
    /// among the forms is not the lowest II alone, REQ-TC-1278).
    Whole,
}

/// What a race gives for a form.
#[derive(Debug)]
pub enum Raced {
    /// The form's search: what [`search_why`] gives for it.
    Searched(Box<Result<Found, Decline>>),
    /// The form loses whatever its search would give: an earlier form's result is at most as
    /// low, or a later form's lower (REQ-TC-1271). Its core's sweep has no schedule below the
    /// II (a [`Prior::Above`] for the next race).
    Beaten(i32),
    /// The form's result was known ([`Prior::Found`]).
    Known,
}

// TRLC-LINKS: REQ-TC-1271
/// Whether a search with budget `b` can race: the constructive core alone (the default), its
/// result the core's sweep's, lowered by the steps after it, else the serial schedule.
fn raceable(b: &Budget) -> bool {
    b.robust && b.core == 2
}

// TRLC-LINKS: REQ-TC-1271
/// How far below its sweep's schedule the result of a search with budget `b` may go: the
/// scored sweep's span with [`crate::rows::Params::fresh_rounds`], any distance with the
/// descent (`None`: never capped).
fn reach(b: &Budget, start: &crate::core::Start) -> Option<i32> {
    if b.descent > 0 && start.params.swing {
        return None;
    }
    Some(if start.params.fresh_rounds() {
        SCORED_SPAN
    } else {
        0
    })
}

// TRLC-LINKS: REQ-TC-1271
/// The searches of `forms`, forms of one loop's kernel of which the lowest II wins and the
/// earlier on a tie, as one race on a pool of `jobs` threads ([`crate::sweep::race`]): the
/// IIs of all forms in increasing order; once a form's sweep has a schedule at II `w`, the
/// IIs of another form that could only give a result losing to `w` are not run. A form that
/// could win is searched as [`search_why`] searches it alone; a form that cannot is
/// [`Raced::Beaten`]. So the form a caller keeps by that rule, and its kernel, are those of the
/// searches one at a time. Forms whose search is not the core's alone are searched one at a
/// time, without caps.
pub fn race_why(forms: &[Form], jobs: u32) -> Vec<Raced> {
    if !forms.iter().all(|f| raceable(&f.b)) {
        return forms.iter().map(alone).collect();
    }
    let plans: Vec<Plan> = forms.iter().map(|f| Plan::of(f.cx, &f.b)).collect();
    let starts: Vec<crate::core::Start> = forms.iter().map(|f| core_start(&f.b)).collect();
    let runs: Vec<_> = forms
        .iter()
        .zip(&starts)
        .map(|(f, start)| {
            move |ii: i32, w: &crate::core::Watch| {
                crate::core::rounds_at_ii(f.cx, start, (ii, Some(w)))
            }
        })
        .collect();
    let lanes = forms
        .iter()
        .zip(&plans)
        .zip(&starts)
        .zip(&runs)
        .map(|(((f, p), start), run)| crate::sweep::Lane {
            iis: (p.lb, p.cap),
            budget: (f.b.effort > 0).then_some(f.b.effort),
            entry: match f.prior {
                Prior::Found(ii) => crate::sweep::Entry::Known(ii),
                _ => crate::sweep::Entry::Run(run),
            },
            reach: match f.prior {
                Prior::Whole => None,
                _ => reach(&f.b, start),
            },
            above: match f.prior {
                Prior::Above(ii) => Some(ii),
                _ => None,
            },
        })
        .collect();
    let raced = crate::sweep::race(lanes, jobs);
    let items: Vec<_> = (0..forms.len()).zip(raced).collect();
    let finish = |(k, r): (usize, crate::sweep::Raced)| {
        let (f, p) = (&forms[k], &plans[k]);
        match r {
            crate::sweep::Raced::Known => Raced::Known,
            crate::sweep::Raced::Beaten(s, ii) => {
                if f.b.log {
                    eprintln!(
                        "sweep {}..={}: beaten below {ii}: {}",
                        p.lb,
                        p.cap,
                        s.text()
                    );
                }
                let who = if crate::phase::on() {
                    phase_who(f.cx, &f.b)
                } else {
                    String::new()
                };
                s.print_phases((&who, "beaten"));
                Raced::Beaten(ii)
            }
            crate::sweep::Raced::Read(s) => {
                let made = after_sweep((f.cx, &f.b, &starts[k]), ((p.lb, p.cap), s));
                Raced::Searched(Box::new(p.finish(f.cx, &f.b, made)))
            }
        }
    };
    // the steps after each form's sweep (the descent, the scored sweep, the serial schedule)
    // on threads of their own: each depends on its form alone
    crate::sweep::apart(items, &finish)
}

// TRLC-LINKS: REQ-TC-1271
/// Form `f` searched alone (a race that cannot cap it).
fn alone(f: &Form) -> Raced {
    match f.prior {
        Prior::Found(_) => Raced::Known,
        _ => Raced::Searched(Box::new(search_why(f.cx, f.b.clone()))),
    }
}

// TRLC-LINKS: REQ-TC-782, REQ-TC-840, REQ-TC-847
/// The seeded search over the IIs `lb..=top`: the plain phase, then (robust, with a
/// pressure share) the pressure phase below the plain result.
fn seeded(cx: &Ctx, b: &Budget, (lb, top): (i32, i32)) -> Result<Found, Decline> {
    let share = if b.robust { b.pressure } else { 0 };
    let plain = Budget {
        pressure: 0,
        ..b.clone()
    };
    let (first, tried) = search_iis(cx, plain, (lb, top));
    let hi = first.as_ref().map_or(top, |f| f.sched.ii - 1);
    if share == 0 || hi < lb {
        return first;
    }
    let part = |n: u32| (u64::from(n) * u64::from(share) / 100) as u32;
    let pressed = Budget {
        attempts: part(b.attempts).max(1),
        climb: part(b.climb),
        ..b.clone()
    };
    let (second, more) = search_iis(cx, pressed, (lb, hi));
    match (first, second) {
        (_, Ok(f)) | (Ok(f), Err(_)) => Ok(Found {
            tried: tried + more,
            ..f
        }),
        (Err(a), Err(mut d)) => {
            d.iis = (lb, top);
            d.misses.extend(a.misses);
            Err(d)
        }
    }
}

// TRLC-LINKS: REQ-TC-878, REQ-TC-898, REQ-TC-909, REQ-TC-910, REQ-TC-1061, REQ-TC-1062, REQ-TC-1112
/// The constructive core's schedule at the first II of `lb..=hi` where it has one; `Err`
/// when the safety cap stopped it. The IIs run on [`Budget::jobs`] threads
/// ([`crate::sweep`]) and are read in order from `lb`, within [`Budget::effort`]. With
/// [`crate::rows::Params::fresh_rounds`], the [`SCORED_SPAN`] IIs just below the one found
/// are swept again on their second, scored trajectories within a budget of their own,
/// [`Budget::effort`] for each.
fn core_iis(
    cx: &Ctx,
    b: &Budget,
    (lb, hi): (i32, i32),
) -> Result<Option<Found>, crate::core::Capped> {
    let start = core_start(b);
    let budget = (b.effort > 0).then_some(b.effort);
    let run =
        |ii: i32, w: &crate::core::Watch| crate::core::rounds_at_ii(cx, &start, (ii, Some(w)));
    let swept = crate::sweep::sweep((lb, hi), (b.jobs, budget), &run);
    after_sweep((cx, b, &start), ((lb, hi), swept))
}

// TRLC-LINKS: REQ-TC-878, REQ-TC-1271
/// Where the core's runs of a search with budget `b` start: its settings and its log.
fn core_start(b: &Budget) -> crate::core::Start {
    crate::core::Start {
        params: core_params(b),
        log: b.log,
    }
}

// TRLC-LINKS: REQ-TC-1061, REQ-TC-1065, REQ-TC-1112, REQ-TC-1200, REQ-TC-1270
/// The core's schedule from its sweep `swept` of the IIs `lb..=hi`: logged, then with the
/// descent and the scored sweep below it when the settings ask for them.
fn after_sweep(
    (cx, b, start): (&Ctx, &Budget, &crate::core::Start),
    ((lb, hi), swept): ((i32, i32), crate::sweep::Swept),
) -> Result<Option<Found>, crate::core::Capped> {
    if b.log {
        eprintln!("sweep {lb}..={hi}: {}", swept.text());
    }
    let who = if crate::phase::on() {
        phase_who(cx, b)
    } else {
        String::new()
    };
    swept.print_phases((&who, "sweep"));
    let Some(hit) = swept.hit? else {
        return Ok(None);
    };
    let hit = descended((cx, b, start), (lb, hit, &who));
    scored_below((cx, b, start), (lb, hit, &who))
}

// TRLC-LINKS: REQ-TC-1200
/// With the descent on (and the swing times), the best schedule of the descent from the
/// sweep's `hit`; else `hit`.
fn descended(
    (cx, b, start): (&Ctx, &Budget, &crate::core::Start),
    (lb, hit, who): (i32, crate::core::Hit, &str),
) -> crate::core::Hit {
    if b.descent == 0 || !start.params.swing {
        return hit;
    }
    let how = crate::descent::Descent {
        lb,
        depth: b.descent as i32,
        effort: (b.effort > 0).then_some(b.effort),
    };
    crate::descent::descend(cx, start, (hit, &how, who))
}

// TRLC-LINKS: REQ-TC-1112, REQ-TC-1270
/// With [`crate::rows::Params::fresh_rounds`], the scored sweep of the [`SCORED_SPAN`] IIs
/// below `hit`, its schedule if it has one; else `hit`'s.
fn scored_below(
    (cx, b, start): (&Ctx, &Budget, &crate::core::Start),
    (lb, hit, who): (i32, crate::core::Hit, &str),
) -> Result<Option<Found>, crate::core::Capped> {
    let below = hit.sched.ii - 1;
    if !start.params.fresh_rounds() || below < lb {
        return Ok(Some(core_found(cx, hit, "core")));
    }
    let scored = |ii: i32, w: &crate::core::Watch| {
        crate::core::scored_rounds_at_ii(cx, start, (ii, Some(w), b.jobs as usize))
    };
    let from = lb.max(below + 1 - SCORED_SPAN);
    let budget = (b.effort > 0).then(|| b.effort.saturating_mul(SCORED_SPAN as u64));
    let again = crate::sweep::sweep((from, below), (b.jobs, budget), &scored);
    if b.log {
        eprintln!("sweep {from}..={below} scored: {}", again.text());
    }
    again.print_phases((who, "scored"));
    Ok(Some(core_found(cx, again.hit?.unwrap_or(hit), "core")))
}

// TRLC-LINKS: REQ-TC-1270
/// The search's name in the per-phase summary: the kernel, the CPU and the cache key (which
/// tells a description's forms apart).
fn phase_who(cx: &Ctx, b: &Budget) -> String {
    format!(
        "{} {:?} {:016x}",
        cx.d.name,
        cx.m.cpu,
        crate::cache::key(cx, b)
    )
}

/// The IIs just below the first sweep's that a second, scored sweep tries (REQ-TC-1112):
/// the IIs further below missed further over the register file.
const SCORED_SPAN: i32 = 2;

// TRLC-LINKS: REQ-TC-898, REQ-TC-906, REQ-TC-908, REQ-TC-909, REQ-TC-910, REQ-TC-911, REQ-TC-914
/// The core's settings of budget `b`: exact-only settings stay gated on `b.exact > 0`,
/// while `chains` and `levels` also apply when `b.swing` is on.
fn core_params(b: &Budget) -> crate::rows::Params {
    let exact = b.exact > 0;
    let chain_mode = exact || b.swing;
    crate::rows::Params {
        cap_ms: b.cap_ms,
        warm: b.warm && exact,
        chains: b.chains && chain_mode,
        choose: b.choose && exact,
        levels: b.levels && b.chains && chain_mode,
        swing: b.swing,
        regp: b.regp,
        ..crate::core::params(b.stages, b.exact)
    }
}

// TRLC-LINKS: REQ-TC-872, REQ-TC-878
/// The serial schedule (the last resort of a search with the core); `Err` when the safety
/// cap stopped it.
fn serial(cx: &Ctx, b: &Budget) -> Result<Option<Found>, crate::core::Capped> {
    if !(b.robust && b.core > 0) {
        return Ok(None);
    }
    let hit = crate::core::serial(cx, b.log)?;
    Ok(hit.map(|h| core_found(cx, h, "serial")))
}

// TRLC-LINKS: REQ-TC-878
/// The search's result for the core's schedule `hit` of strategy `layer`.
fn core_found(cx: &Ctx, hit: crate::core::Hit, layer: &'static str) -> Found {
    let knobs = Knobs {
        core: Some(hit.params),
        ..knobs_raw(cx, 0, 1)
    };
    Found {
        sched: hit.sched,
        seed: 0,
        tried: 1,
        knobs,
        spills: hit.spills,
        layer,
    }
}

// TRLC-LINKS: REQ-TC-840, REQ-TC-878
/// The decline of a search with the core alone.
fn no_core(bounds: &crate::bound::Bounds, iis: (i32, i32)) -> Decline {
    Decline {
        bounds: bounds.text(),
        iis,
        misses: vec![(iis.0, "core: no schedule".into(), 1)],
        capped: None,
    }
}

/// The default [`Budget::pressure`]: the pressure search's share of the budget, in percent.
pub const PRESSURE_SHARE: u32 = 100;

// TRLC-LINKS: REQ-TC-782, REQ-TC-840, REQ-TC-847
/// The search over the IIs `lb..=hi`, or why it found nothing; and the attempts made.
fn search_iis(cx: &Ctx, b: Budget, (lb, hi): (i32, i32)) -> (Result<Found, Decline>, u32) {
    let bounds = crate::bound::Bounds::of(cx, b.stages);
    let span = hi - lb;
    let mut run = Rounds {
        cx,
        b,
        tried: 0,
        misses: BTreeMap::new(),
        spills: Vec::new(),
    };
    let found = (lb..=lb + span).find_map(|ii| run.at_ii(ii));
    let mut text = bounds.text();
    let held = crate::bound::guard_live(cx).map_or(0, |v| v.len());
    if run.b.robust && run.b.pressure > 0 && held > 0 {
        text.push_str(&format!(
            "; registers: {held} computed values cross the exit guard (16 registers)"
        ));
    }
    let tried = run.tried;
    let found = found.ok_or_else(|| Decline {
        bounds: text,
        iis: (lb, lb + span),
        misses: run
            .misses
            .into_iter()
            .map(|((ii, why), n)| (ii, why, n))
            .collect(),
        capped: None,
    });
    (found, tried)
}

/// The search over IIs with spill rounds (REQ-TC-843): the description, the budget, the
/// attempts and misses so far, and the spill rounds the descriptions searched carry.
struct Rounds<'c, 'a> {
    cx: &'c Ctx<'a>,
    b: Budget,
    tried: u32,
    misses: BTreeMap<(i32, String), u32>,
    spills: Vec<Vec<Spill>>,
}

impl Rounds<'_, '_> {
    // TRLC-LINKS: REQ-TC-782, REQ-TC-843
    /// A schedule at `ii`: of the description with the spill rounds so far; when its
    /// attempts named spill candidates (robust rules), with one more round, up to
    /// [`SPILL_ROUNDS`], while the spills' accesses keep the bound at `ii`. Each II starts
    /// from the description without spills.
    fn at_ii(&mut self, ii: i32) -> Option<Found> {
        let (rounds, per_round) = self.b.spill;
        self.spills.clear();
        for round in 0..=rounds {
            let next = match self.searched(ii, per_round) {
                Ok(found) => return Some(found),
                Err(next) => self.guard_round(ii).unwrap_or(next),
            };
            if !self.b.robust || round == rounds || !self.extend(ii, next) {
                return None;
            }
        }
        None
    }

    // TRLC-LINKS: REQ-TC-782, REQ-TC-843
    /// One search at `ii` of the description with the spill rounds so far: the schedule, or
    /// the next spill round its failed attempts ask for (at most `per_round` values).
    fn searched(&mut self, ii: i32, per_round: usize) -> Result<Found, Vec<Spill>> {
        let d = crate::spill::apply_rounds(self.cx.d, &self.spills);
        let rcx = Ctx::rewritten(&d, self.cx.orig, self.cx.m);
        let cx = if self.spills.is_empty() {
            self.cx
        } else {
            &rcx
        };
        let mut s = Search {
            cx,
            b: self.b.clone(),
            tried: self.tried,
            misses: std::mem::take(&mut self.misses).into(),
            wishes: Default::default(),
        };
        let hit = s.at_ii(ii);
        self.tried = s.tried;
        self.misses = s.misses.take();
        if self.b.log {
            let w = s.wishes.borrow();
            let top: Vec<(usize, u32)> = w.vals.iter().map(|(v, t)| (*v, t.n)).collect();
            eprintln!("ii {ii}: {} failed attempts named {top:?}", w.fails);
        }
        let (sched, seed, knobs) = hit.ok_or_else(|| s.spill_round(per_round))?;
        Ok(Found {
            sched,
            seed,
            tried: self.tried,
            knobs,
            spills: self.spills.clone(),
            layer: if self.b.pressure > 0 {
                "pressure"
            } else {
                "search"
            },
        })
    }

    // TRLC-LINKS: REQ-TC-846, REQ-TC-857
    /// With robust rules, when more computed values cross the exit guard than the
    /// registers hold beside [`crate::press::RESERVE`] for operand loads: a round that
    /// relieves the excess, the earliest made first. Each value is made again after the
    /// guard ([`crate::remat`]) when that adds at most the two bus accesses a spill costs
    /// and its computes keep the bound at `ii` (the compute slack at `ii`); otherwise it is
    /// spilled, read directly before the guard and from its reload after it.
    fn guard_round(&self, ii: i32) -> Option<Vec<Spill>> {
        if !self.b.robust || self.b.pressure == 0 {
            return None;
        }
        let d = crate::spill::apply_rounds(self.cx.d, &self.spills);
        let cx = Ctx::rewritten(&d, self.cx.orig, self.cx.m);
        let held = crate::bound::guard_live(&cx)?;
        let room = (16 - crate::press::RESERVE) as usize;
        let excess = held.len().checked_sub(room).filter(|&n| n > 0)?;
        let g = cx.g.ops.iter().position(|o| o.kind == Kind::Guard)?;
        let mut vals = held;
        vals.sort_by_key(|&v| (cx.g.prod[v], v));
        let mut plan: Vec<Spill> = Vec::new();
        for val in vals.into_iter().take(excess) {
            let remat = Spill {
                val,
                direct: Vec::new(),
                again: false,
                skip: false,
                remat: true,
            };
            plan.push(remat);
            if !self.remat_pays(&d, &plan, ii) {
                plan.pop();
                let direct = cx.g.uses[val].iter().map(|u| u.0);
                plan.push(Spill {
                    val,
                    direct: direct.filter(|&u| cx.precedes(u, g)).collect(),
                    again: false,
                    skip: false,
                    remat: false,
                });
            }
        }
        if self.b.log {
            eprintln!(
                "ii {ii}: guard round {}",
                crate::spill::text(&[plan.clone()])
            );
        }
        Some(plan)
    }

    // TRLC-LINKS: REQ-TC-857
    /// Whether the last of `plan`, a rematerialization in `d`, is chosen: it adds at most
    /// the [`SPILL_ACCESSES`] of a spill in loads and `plan` keeps the bound at `ii`.
    fn remat_pays(&self, d: &crate::desc::Desc, plan: &[Spill], ii: i32) -> bool {
        let Some(val) = plan.last().map(|s| s.val) else {
            return false;
        };
        if !self.b.remat || !crate::remat::eligible(d, val) {
            return false;
        }
        if crate::remat::extra_loads(d, val) > SPILL_ACCESSES {
            return false;
        }
        let nd = crate::spill::apply(d, plan);
        let ncx = Ctx::rewritten(&nd, self.cx.orig, self.cx.m);
        crate::bound::Bounds::of(&ncx, self.b.stages).top().ii <= ii
    }

    // TRLC-LINKS: REQ-TC-843
    /// Add spill round `next` when it spills something and the bound with its accesses
    /// stays at `ii`.
    fn extend(&mut self, ii: i32, next: Vec<Spill>) -> bool {
        let before = crate::spill::apply_rounds(self.cx.d, &self.spills)
            .stmts
            .len();
        let mut spills = self.spills.clone();
        spills.push(next);
        let nd = crate::spill::apply_rounds(self.cx.d, &spills);
        let ncx = Ctx::rewritten(&nd, self.cx.orig, self.cx.m);
        let bound = crate::bound::Bounds::of(&ncx, self.b.stages).top().ii;
        if nd.stmts.len() == before || bound > ii {
            return false;
        }
        if self.b.log {
            eprintln!("ii {ii}: spill round {}", crate::spill::text(&spills));
        }
        self.spills = spills;
        true
    }
}

// TRLC-LINKS: REQ-TC-782
/// The schedule the knobs `kn` give at `ii` (one exact attempt, as the search made it).
pub fn replay(cx: &Ctx, ii: i32, kn: &Knobs) -> Option<Schedule> {
    if let Some(p) = &kn.core {
        return crate::core::replay(cx, ii, p);
    }
    let s = Search {
        cx,
        b: Budget::default(),
        tried: 0,
        misses: Default::default(),
        wishes: Default::default(),
    };
    s.exact(ii, kn)
}
