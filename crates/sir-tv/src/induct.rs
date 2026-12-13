// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Unbounded equivalence: a simulation relation at corresponding loop headers, found by
//! Houdini-style elimination (Necula, PLDI 2000).
//!
//! Precondition: both functions have the same number of loop headers (reducible control
//! flow), and every stack slot is allocated in the entry block. The headers correspond by
//! block number when both functions have the same headers, else in reverse postorder
//! ([`CutMap`]); the blocks between them may differ (if-conversion, merged blocks). The
//! loop headers and the entry are cut points; between two cut points both functions run
//! acyclic segments ([`crate::encode::run_segment`]).
//!
//! The state of a side at a header is its memories, the header's block parameters and
//! every value defined in a block dominating the header. Values computed by pure
//! instructions (and constants, addresses, slots) are recomputed from their operands;
//! the others (parameters, loaded values, call results) are free variables. The relation
//! at a header is a set of candidates ([`crate::rel::Rel`]): a value of one side equal to
//! one of the other (same value number, or header parameters by position; both sides then
//! share one variable), home words (a memory word before the pass held in a register
//! after it), and facts on the before side's state. Outside the home words the memories
//! are equal; the world is shared.
//!
//! For every cut point, assuming the relation there, both segments must (1) branch alike
//! (reach corresponding cut points and returns under the same conditions), (2) re-establish
//! the relation at every cut point they reach, and (3) return equal results (value,
//! memories outside the dead frame, world), and the result must not reach `unreachable`
//! where the source does not. A candidate that fails (2) is dropped and the check repeats;
//! any other failure gives up (the bounded result stands). When all checks pass, the
//! relation is inductive and holds at the entry, so the functions are equivalent for every
//! input and trip count.

use crate::encode::{self, CutState, Job, Opts, Reseed, SegStart, Segment, Shared};
use crate::rel::{self, EntryAt, Fact, Home, HomeAddr, MemKind, Rel};
use crate::{Config, Pair};
use sir::verify::idoms;
use sir::witness::Witness;
use sir::{Block, Function, Type, Value};
use sir_smt::solver::{self, Answer, Model};
use sir_smt::{sem, Ctx, Sort, T};
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

/// Candidate relations per header (before block number).
type Rels = BTreeMap<u32, Vec<Rel>>;

/// Corresponding loop headers: before header -> after header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CutMap {
    pub b2a: BTreeMap<u32, u32>,
}

impl CutMap {
    // TRLC-LINKS: REQ-TC-100
    /// The headers of `before` and `after` paired by block number when the sets agree,
    /// else in reverse postorder (outer loops before inner ones, earlier before later);
    /// `None` when the counts differ, there is no loop, or the entry is a header.
    pub fn of(before: &Function, after: &Function) -> Result<Option<CutMap>, String> {
        let hb = encode::headers(before)?;
        let ha = encode::headers(after)?;
        if !comparable(&hb, &ha) {
            return Ok(None);
        }
        let b2a = if hb == ha {
            hb.iter().map(|h| (*h, *h)).collect()
        } else {
            rpo_headers(before, &hb)
                .into_iter()
                .zip(rpo_headers(after, &ha))
                .collect()
        };
        Ok(Some(CutMap { b2a }))
    }

    // TRLC-LINKS: REQ-TC-100
    /// The before header of after header `a`.
    fn a2b(&self, a: u32) -> Option<u32> {
        self.b2a.iter().find(|x| *x.1 == a).map(|x| *x.0)
    }

    // TRLC-LINKS: REQ-TC-100
    /// The after header of before cut point `h` (the entry is the entry).
    fn after(&self, h: u32) -> u32 {
        if h == 0 {
            0
        } else {
            self.b2a[&h]
        }
    }
}

// TRLC-LINKS: REQ-TC-100
/// Two header sets of equal, nonzero size without the entry block.
fn comparable(hb: &BTreeSet<u32>, ha: &BTreeSet<u32>) -> bool {
    let entry = hb.contains(&0) || ha.contains(&0);
    hb.len() == ha.len() && !hb.is_empty() && !entry
}

// TRLC-LINKS: REQ-TC-100
/// The headers `hs` in reverse postorder.
fn rpo_headers(f: &Function, hs: &BTreeSet<u32>) -> Vec<u32> {
    f.rpo()
        .into_iter()
        .map(|b| b.0)
        .filter(|b| hs.contains(b))
        .collect()
}

// TRLC-LINKS: REQ-TC-100
fn stacks_in_entry(f: &Function) -> bool {
    f.blocks
        .iter()
        .skip(1)
        .all(|b| b.insts.iter().all(|i| i.op != sir::Opcode::Stack))
}

// TRLC-LINKS: REQ-TC-100
/// Strict dominators of `h`, entry first.
fn dom_chain(idom: &[Option<Block>], h: u32) -> Vec<u32> {
    let mut v = Vec::new();
    let mut x = idom[h as usize];
    while let Some(b) = x {
        v.push(b.0);
        if b.0 == 0 {
            break;
        }
        x = idom[b.0 as usize];
    }
    v.reverse();
    v
}

// TRLC-LINKS: REQ-TC-100
/// Values a side keeps at header `h` that are free (not recomputed): block parameters of
/// dominators and of `h`, and results of non-pure instructions in dominators.
fn free_values(f: &Function, idom: &[Option<Block>], h: u32) -> Vec<(Value, Type)> {
    let mut v = Vec::new();
    let typed = |p: &Value| (*p, f.ty(*p));
    for d in dom_chain(idom, h) {
        let b = &f.blocks[d as usize];
        if d != 0 {
            v.extend(b.params.iter().map(typed));
        }
        let kept = b.insts.iter().filter(|i| !encode::recomputed(i.op));
        v.extend(kept.filter_map(|i| Some((i.result?, i.ty?))));
    }
    v.extend(f.blocks[h as usize].params.iter().map(typed));
    v
}

/// One side at a cut point: its job and dominator tree, its name in variable names, and
/// the variables it shares with the other side.
struct SideAt<'a> {
    job: Job<'a>,
    idom: &'a [Option<Block>],
    name: &'a str,
    shared_vars: &'a BTreeMap<Value, T>,
}

/// The source of the terms of values that are not recomputed.
type Fresh<'f> = &'f mut dyn FnMut(&mut Ctx, Value, Type) -> T;

/// The memories at a cut point: DM, PM, local memory, world.
type Mems = (T, T, T, T);

/// What the readonly-global facts of a cut point's queries need: the shared inputs, the
/// module and the cut point's memories.
type Globals<'g> = (&'g Shared, &'g sir::Module, Mems);

// TRLC-LINKS: REQ-TC-100
/// Binds `params` to the terms `fresh` gives.
fn bind(c: &mut Ctx, params: &[Value], to: (&Function, &mut CutState, Fresh)) {
    let (f, st, fresh) = to;
    for p in params {
        let x = fresh(c, *p, f.ty(*p));
        st.env.insert(*p, x);
    }
}

// TRLC-LINKS: REQ-TC-100
/// The cut state of one side at its block `h` (h = 0: the function entry).
fn seed(c: &mut Ctx, s: &SideAt, at: (u32, Mems)) -> Result<CutState, String> {
    let ((h, mems), sh, f) = (at, s.job.sh, s.job.f);
    let mut st = CutState {
        env: BTreeMap::new(),
        dm: mems.0,
        pm: mems.1,
        loc: mems.2,
        world: mems.3,
        esc_off: sh.canon_words,
        loc_sp: sh.loc_start(),
    };
    for (p, a) in f.blocks[0].params.iter().zip(&sh.params) {
        st.env.insert(*p, *a);
    }
    let mut fresh = |c: &mut Ctx, v: Value, t: Type| -> T {
        match s.shared_vars.get(&v) {
            Some(x) => *x,
            None => c.var(&format!("cut{}_{}_{}", s.name, h, v.0), sem::sort(t)),
        }
    };
    if h == 0 {
        return Ok(st);
    }
    for d in dom_chain(s.idom, h) {
        if d != 0 {
            bind(c, &f.blocks[d as usize].params, (f, &mut st, &mut fresh));
        }
        let r = Reseed {
            block: d,
            st: &mut st,
            fresh: &mut fresh,
        };
        encode::reseed_block(c, s.job, r)?;
    }
    bind(c, &f.blocks[h as usize].params, (f, &mut st, &mut fresh));
    // Slots are all in the entry block, which dominates every header.
    Ok(st)
}

// TRLC-LINKS: REQ-TC-100
/// The initial `Eq` candidates at before header `h` (after header `g`): free values
/// matched by value number, header parameters by position (when the numbers differ), same
/// type.
fn header_cands(p: Pair, idoms: (&[Option<Block>], &[Option<Block>]), hg: (u32, u32)) -> Vec<Rel> {
    let ((before, after), (h, g)) = ((p.before.f, p.after.f), hg);
    let fb = free_values(before, idoms.0, h);
    let fa = free_values(after, idoms.1, g);
    let ta: BTreeMap<Value, Type> = fa.iter().copied().collect();
    let mut v: Vec<(Value, Value)> = fb
        .iter()
        .filter(|(x, t)| ta.get(x) == Some(t))
        .map(|(x, _)| (*x, *x))
        .collect();
    let mut used: BTreeSet<Value> = v.iter().map(|p| p.1).collect();
    let pb = &before.blocks[h as usize].params;
    let pa = &after.blocks[g as usize].params;
    for (x, y) in pb.iter().zip(pa) {
        let free = !used.contains(y) && !v.iter().any(|p| p.0 == *x);
        if before.ty(*x) == after.ty(*y) && free {
            v.push((*x, *y));
            used.insert(*y);
        }
    }
    v.into_iter().map(|(x, y)| Rel::Eq(x, y)).collect()
}

/// Unbounded proof time of one function: `SIR_TV_INDUCT_MS`, default eight query timeouts.
// TRLC-LINKS: REQ-TC-100
fn budget(cfg: &Config) -> Duration {
    let ms = std::env::var("SIR_TV_INDUCT_MS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(cfg.timeout_ms.saturating_mul(8));
    Duration::from_millis(ms)
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-107
/// Tries the unbounded proof; `Ok(true)` when it succeeds. The witness, if any, proposes
/// home words (checked like every other candidate).
pub fn prove(p: Pair, cfg: Config, w: Option<&Witness>) -> Result<bool, String> {
    let (before, after) = (p.before.f, p.after.f);
    if !stacks_in_entry(before) || !stacks_in_entry(after) {
        return Ok(false);
    }
    let Some(map) = CutMap::of(before, after)? else {
        return Ok(false);
    };
    let (ib, ia) = (idoms(before), idoms(after));
    let rels: Rels = map
        .b2a
        .iter()
        .map(|(&h, &g)| (h, header_cands(p, (&ib, &ia), (h, g))))
        .collect();
    let pr = Prover {
        p,
        ib: &ib,
        ia: &ia,
        cuts: (cut_set(map.b2a.keys()), cut_set(map.b2a.values())),
        map,
        o: Opts {
            k: 0,
            assume: true,
            expand: 0,
            max_nodes: cfg.max_nodes,
        },
        cfg,
        deadline: Instant::now() + budget(&cfg),
    };
    let rels = pr.infer(rels, w)?;
    debug(|| format!("headers {:?}, candidates {:?}", pr.map.b2a, rels));
    pr.houdini(rels)
}

// TRLC-LINKS: REQ-TC-100
/// The cut points of one side: its headers (the entry is never re-entered).
fn cut_set<'h>(hs: impl Iterator<Item = &'h u32>) -> BTreeSet<u32> {
    let mut s: BTreeSet<u32> = hs.copied().collect();
    s.insert(u32::MAX);
    s
}

/// The result of checking one cut point.
enum Point {
    Ok,
    Drop(u32, Vec<Rel>),
    Fail,
}

/// The inductive check of a pair of functions.
struct Prover<'a> {
    p: Pair<'a>,
    ib: &'a [Option<Block>],
    ia: &'a [Option<Block>],
    map: CutMap,
    /// Cut points of the before and the after side.
    cuts: (BTreeSet<u32>, BTreeSet<u32>),
    o: Opts,
    cfg: Config,
    deadline: Instant,
}

/// The before side's local slots, and those the after side no longer has.
struct Slots<'s> {
    local: &'s [Value],
    gone: &'s [Value],
}

/// Both sides seeded at a cut point, the segments they run from there, and the homes
/// that could not be seeded.
struct AtPoint {
    /// The memories at the cut point (the after side's; the before side's are these with
    /// the home words stored).
    mems: Mems,
    sts: (CutState, CutState),
    segs: (Segment, Segment),
    unseeded: Vec<Home>,
}

impl Prover<'_> {
    // TRLC-LINKS: REQ-TC-100
    /// Drops failing candidates until every cut point checks (`true`) or one fails.
    fn houdini(&self, mut rels: Rels) -> Result<bool, String> {
        let mut points: Vec<u32> = vec![0];
        points.extend(self.map.b2a.keys().copied());
        for _round in 0..32 {
            match self.sweep(&points, &mut rels)? {
                Some(true) => {}
                Some(false) => return Ok(true),
                None => return Ok(false),
            }
        }
        Ok(false)
    }

    // TRLC-LINKS: REQ-TC-100
    /// Checks every point once: `Some(dropped)`, or `None` on a failure or when the time
    /// budget is spent.
    fn sweep(&self, points: &[u32], rels: &mut Rels) -> Result<Option<bool>, String> {
        let mut dropped = false;
        for &h in points {
            if Instant::now() > self.deadline {
                return Ok(None);
            }
            let t = Instant::now();
            let r = self.check_point(h, rels)?;
            debug(|| {
                format!(
                    "point {}: {} ({} ms)",
                    h,
                    describe(&r),
                    t.elapsed().as_millis()
                )
            });
            match r {
                Point::Ok => {}
                Point::Drop(d, gone) => {
                    let e = rels.get_mut(&d).unwrap();
                    e.retain(|r| !gone.contains(r));
                    dropped = true;
                }
                Point::Fail => return Ok(None),
            }
        }
        Ok(Some(dropped))
    }

    // TRLC-LINKS: REQ-TC-100
    fn job<'s>(&self, sh: &'s Shared, side: crate::Side<'s>, o: Opts) -> Job<'s> {
        Job {
            sh,
            m: side.m,
            f: side.f,
            o,
            top: true,
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// The shared inputs of a check in context `c`.
    fn shared(&self, c: &mut Ctx) -> Shared {
        let (mb, before, after) = (self.p.before.m, self.p.before.f, self.p.after.f);
        Shared::new(c, mb, &before.sig).with_frame(c, &[before, after], 0)
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-107
    /// Seeds both sides at cut point `h` under the relation `rels` there (shared variables,
    /// homes) and runs their segments.
    fn at_point(&self, c: &mut Ctx, at: (&Shared, u32, &[Rel])) -> Result<AtPoint, String> {
        let (sh, h, rels) = at;
        let (sb, sa) = shared_vars(c, (self.p.before.f, h), rels);
        let mems = cut_mems(c, sh, h);
        let side_b = SideAt {
            job: self.job(sh, self.p.before, self.o),
            idom: self.ib,
            name: "b",
            shared_vars: &sb,
        };
        let oa = Opts {
            assume: false,
            ..self.o
        };
        let side_a = SideAt {
            job: self.job(sh, self.p.after, oa),
            idom: self.ia,
            name: "a",
            shared_vars: &sa,
        };
        let mut stb = seed(c, &side_b, (h, mems))?;
        let sta = seed(c, &side_a, (self.map.after(h), mems))?;
        let unseeded = rel::seed_homes(c, &homes(rels), (&mut stb, &sta));
        let segb = self.segment(c, &side_b.job, (h, &stb, &self.cuts.0))?;
        let sega = self.segment(c, &side_a.job, (self.map.after(h), &sta, &self.cuts.1))?;
        Ok(AtPoint {
            mems,
            sts: (stb, sta),
            segs: (segb, sega),
            unseeded,
        })
    }

    // TRLC-LINKS: REQ-TC-100
    /// Runs one side's segment from block `b` in state `st`.
    fn segment(
        &self,
        c: &mut Ctx,
        job: &Job,
        at: (u32, &CutState, &BTreeSet<u32>),
    ) -> Result<Segment, String> {
        let (block, st, cuts) = at;
        encode::run_segment(c, *job, SegStart { block, st, cuts })
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-107
    /// The before side's segment from the function entry (its exits are the first entries
    /// into the headers), unless `h` is the entry itself (then `None`: use its own segment).
    fn entry_segment(&self, c: &mut Ctx, sh: &Shared, h: u32) -> Result<Option<Segment>, String> {
        if h == 0 {
            return Ok(None);
        }
        let none = BTreeMap::new();
        let side = SideAt {
            job: self.job(sh, self.p.before, self.o),
            idom: self.ib,
            name: "e",
            shared_vars: &none,
        };
        let mems = cut_mems(c, sh, 0);
        let st = seed(c, &side, (0, mems))?;
        self.segment(c, &side.job, (0, &st, &self.cuts.0)).map(Some)
    }

    // TRLC-LINKS: REQ-TC-100
    fn check_point(&self, h: u32, rels: &Rels) -> Result<Point, String> {
        let mut c = Ctx::new();
        let sh = self.shared(&mut c);
        let none = Vec::new();
        let here = if h == 0 { &none } else { &rels[&h] };
        let at = self.at_point(&mut c, (&sh, h, here))?;
        if !at.unseeded.is_empty() {
            return Ok(Point::Drop(
                h,
                at.unseeded.into_iter().map(Rel::Home).collect(),
            ));
        }
        let ent_seg = self.entry_segment(&mut c, &sh, h)?;
        let ent = &ent_seg.as_ref().unwrap_or(&at.segs.0).exits;
        let mut facts = assumed_facts(&mut c, here, (&at.sts.0.env, ent.get(&h)));
        // Every home holds its register (part of the relation; the seed's stores say it
        // only for the last of two homes at one address).
        for hm in homes(here) {
            let xs = (&at.sts.0, &at.sts.1);
            let broken = rel::home_broken(&mut c, &hm, xs);
            let kept = rel::kept_broken(&mut c, &hm, xs);
            let either = c.or2(broken, kept);
            facts.push(c.not(either));
        }
        let (stb, sta) = &at.sts;
        let (segb, sega) = &at.segs;
        let frame = [stb.esc_off, sta.esc_off, segb.frame_words, sega.frame_words]
            .into_iter()
            .fold(sh.canon_words, u32::max);
        sh.frame_check(frame)?;
        let gl = (&sh, self.p.before.m, at.mems);
        let mut pre = preconditions(&mut c, segb);
        pre.append(&mut facts);
        if let Some(l) = self.home_lemma(&mut c, (&pre, gl), (here, stb, segb)) {
            pre.push(l);
        }
        let segs = (segb, sega);
        let (cmp, mut ob) = ret_obligations(&mut c, segs, &sh);
        let tg = Targets {
            rels,
            map: &self.map,
            entry: ent,
        };
        if ob.cuts(&mut c, segs, (cmp, &tg)).is_none() {
            debug(|| "only one side reaches a cut point".into());
            return Ok(Point::Fail);
        }
        Ok(self.decide(&mut c, (pre, gl), ob))
    }

    // TRLC-LINKS: REQ-TC-107
    /// "No access of the before segment at an address other than a home word's hits a
    /// home word" (seeded in `stb`), when both solvers prove it under the preconditions
    /// `pre`: the main query may then assume it (it follows from `pre`), which spares the
    /// solvers the case splits of the seeded home stores. The claim per access is that its
    /// address lies outside the arc of the home words it is not syntactically distinct from
    /// (the range a versioning test checks), and the disequalities that follow.
    fn home_lemma(
        &self,
        c: &mut Ctx,
        pre: (&[T], Globals),
        at: (&[Rel], &CutState, &Segment),
    ) -> Option<T> {
        let (rels, stb, segb) = at;
        let hs = homes(rels);
        let (mut hits, mut implied): (Vec<T>, Vec<T>) = (Vec::new(), Vec::new());
        for acc in &segb.accesses {
            let words = rel::home_addrs(c, (&hs, mem_kind(acc), true), &stb.env);
            for a in acc.addrs.iter().filter(|a| !words.contains(a)) {
                let Some((hit, ne)) = rel::misses_homes(c, *a, &words) else {
                    continue;
                };
                hits.push(c.and2(acc.reach, hit));
                implied.push(c.implies(acc.reach, ne));
            }
        }
        let any = c.or(&hits);
        if c.konst(any).is_some() {
            return None;
        }
        let mut q = pre.0.to_vec();
        q.push(any);
        with_globals(c, pre.1, &mut q);
        let ans = solver::check(c, solver::Query::new(&q, &[], self.cfg.timeout_ms));
        debug(|| format!("home lemma over {} accesses: {:?}", hits.len(), ans));
        if !matches!(ans, Answer::Unsat) {
            return None;
        }
        implied.push(c.not(any));
        Some(c.and(&implied))
    }

    // TRLC-LINKS: REQ-TC-100
    /// Solves "some obligation is violated" under the preconditions.
    fn decide(&self, c: &mut Ctx, pre: (Vec<T>, Globals), ob: Obligations) -> Point {
        let mut all: Vec<T> = ob.hard.clone();
        all.extend(ob.soft.iter().map(|s| s.2));
        let any = c.or(&all);
        if c.konst(any) == Some(0) {
            return Point::Ok;
        }
        let mut q = pre.0;
        q.push(any);
        with_globals(c, pre.1, &mut q);
        // All obligations in one query first, with a quarter of the time; undecided, one
        // query per obligation (many small queries are much easier for the solvers than
        // their disjunction).
        let quick = (self.cfg.timeout_ms / 4).max(1);
        match solver::check(c, solver::Query::new(&q, &all, quick)) {
            Answer::Unsat => Point::Ok,
            Answer::Sat(mdl) => ob.failing(&mdl),
            Answer::Unknown(w) => {
                debug(|| format!("joint query undecided ({}); split", w));
                q.pop();
                self.split(c, q, (&ob, &all))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-100
    /// Checks the obligations `all` of `ob` one query each under the preconditions `pre`:
    /// the first violated hard one fails, the first violated candidate is dropped, an
    /// undecided one fails.
    fn split(&self, c: &mut Ctx, mut pre: Vec<T>, obs: (&Obligations, &[T])) -> Point {
        let (ob, all) = obs;
        let nh = ob.hard.len();
        for (k, o) in all.iter().enumerate() {
            if c.konst(*o) == Some(0) {
                continue;
            }
            pre.push(*o);
            let ans = solver::check(c, solver::Query::new(&pre, &[], self.cfg.timeout_ms));
            pre.pop();
            match ans {
                Answer::Unsat => {}
                Answer::Sat(_) if k >= nh => {
                    let s = &ob.soft[k - nh];
                    return Point::Drop(s.1, vec![s.0]);
                }
                Answer::Sat(_) => {
                    debug(|| format!("hard obligation fails: {}", ob.names[k]));
                    return Point::Fail;
                }
                Answer::Unknown(w) => {
                    debug(|| format!("obligation {} undecided: {}", k, w));
                    return Point::Fail;
                }
            }
        }
        Point::Ok
    }
}

// TRLC-LINKS: REQ-TC-107
/// The memory of an executed access.
fn mem_kind(acc: &encode::Accessed) -> MemKind {
    match (acc.local, acc.space) {
        (true, _) => MemKind::Loc,
        (false, sir::Space::Dm) => MemKind::Dm,
        (false, _) => MemKind::Pm,
    }
}

// TRLC-LINKS: REQ-TC-100
/// `SIR_TV_DEBUG`: prints the message of the proof's progress.
fn debug(msg: impl FnOnce() -> String) {
    if std::env::var_os("SIR_TV_DEBUG").is_some() {
        eprintln!("sir-tv induct: {}", msg());
    }
}

// TRLC-LINKS: REQ-TC-100
/// A point's result in words.
fn describe(p: &Point) -> String {
    match p {
        Point::Ok => "ok".into(),
        Point::Drop(d, v) => format!("drop at {}: {:?}", d, v),
        Point::Fail => "fail".into(),
    }
}

// TRLC-LINKS: REQ-TC-107
/// The facts of `rels` in the before env `env`, given the header's first entry (none
/// without one).
fn assumed_facts(
    c: &mut Ctx,
    rels: &[Rel],
    at: (&BTreeMap<Value, T>, Option<&(T, CutState)>),
) -> Vec<T> {
    let (env, ent) = at;
    let Some((reach, st)) = ent else {
        return Vec::new();
    };
    let e = EntryAt {
        reach: *reach,
        env: &st.env,
    };
    rels.iter()
        .filter_map(|r| match r {
            Rel::Fact(f) => rel::fact_term(c, f, (env, e)),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-107
/// The home candidates of a relation.
fn homes(rels: &[Rel]) -> Vec<Home> {
    rels.iter()
        .filter_map(|r| match r {
            Rel::Home(h) => Some(*h),
            _ => None,
        })
        .collect()
}

impl Prover<'_> {
    // TRLC-LINKS: REQ-TC-107
    /// Adds the home and fact candidates to the `Eq` candidates `rels`: homes from the
    /// witness (guessed from the before loop body for a header the witness does not name) paired with the after side's
    /// unpaired header parameters by their first entry, and facts guessed from the steps of
    /// the before side's header parameters. Only headers the entry segment reaches get them.
    fn infer(&self, mut rels: Rels, w: Option<&Witness>) -> Result<Rels, String> {
        let mut c = Ctx::new();
        let sh = self.shared(&mut c);
        let at = self.at_point(&mut c, (&sh, 0, &[]))?;
        let bodies = encode::loop_bodies(self.p.before.f);
        let local = encode::local_slots(self.p.before.f);
        let after_slots = encode::local_slots(self.p.after.f);
        let gone: Vec<Value> = local
            .iter()
            .copied()
            .filter(|s| !after_slots.contains(s))
            .collect();
        let sl = Slots {
            local: &local,
            gone: &gone,
        };
        for (d, (_, xb)) in &at.segs.0.exits {
            let g = self.map.after(*d);
            let (Some((_, xa)), Some(body)) = (at.segs.1.exits.get(&g), bodies.get(d)) else {
                continue;
            };
            let (addrs, hinted) = self.home_addrs_at((w, g, body), &sl);
            let e = rels.get_mut(d).unwrap();
            let (regs, np) = self.registers(e, g);
            let found = rel::match_homes(&mut c, &addrs, ((xb, xa), (&regs, np, &gone, hinted)));
            e.extend(found.into_iter().map(Rel::Home));
            let steps = self.steps(*d)?;
            e.extend(rel::guess_facts(&steps).into_iter().map(Rel::Fact));
        }
        Ok(rels)
    }

    // TRLC-LINKS: REQ-TC-107
    /// The home addresses to try at after header `g` (loop `body` before the pass): the
    /// witness's, else guessed; and every local slot the pass removed (even where the loop
    /// does not use it). Also whether the witness named them.
    fn home_addrs_at(
        &self,
        at: (Option<&Witness>, u32, &BTreeSet<u32>),
        sl: &Slots,
    ) -> (Vec<HomeAddr>, bool) {
        let ((w, g, body), f) = (at, self.p.before.f);
        let hinted = w.map(|w| self.hinted(w, g, sl.local));
        let hinted = hinted.filter(|v| !v.is_empty());
        let named = hinted.is_some();
        let mut addrs = hinted.unwrap_or_else(|| rel::guess_home_addrs(f, body, sl.local));
        let missing: Vec<Value> = sl
            .gone
            .iter()
            .copied()
            .filter(|s| !addrs.iter().any(|x| x.0 == *s))
            .collect();
        addrs.extend(
            missing
                .into_iter()
                .map(|s| (s, rel::slot_type(f, s), MemKind::Loc)),
        );
        (addrs, named)
    }

    // TRLC-LINKS: REQ-TC-107
    /// The witness's home addresses at after header `g`.
    fn hinted(&self, w: &Witness, g: u32, local: &[Value]) -> Vec<HomeAddr> {
        let f = self.p.before.f;
        let known = |v: Value| (v.0 as usize) < f.values.len();
        w.homes
            .iter()
            .filter(|x| x.header == g && known(x.addr))
            .filter_map(|x| Some((x.addr, x.ty, MemKind::of(f, x.addr, local)?)))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-107
    /// The after-side values a home may be kept in at header `g`: the header's parameters
    /// that no `Eq` candidate covers (and their number), then the values of the blocks
    /// dominating it.
    fn registers(&self, rels: &[Rel], g: u32) -> (Vec<(Value, Type)>, usize) {
        let a = self.p.after.f;
        let paired = |q: &Value| rels.iter().any(|r| matches!(r, Rel::Eq(_, y) if y == q));
        let typed = |q: &Value| (*q, a.ty(*q));
        let mut v: Vec<(Value, Type)> = a.blocks[g as usize]
            .params
            .iter()
            .filter(|q| !paired(q))
            .map(typed)
            .collect();
        let np = v.len();
        for d in dom_chain(self.ia, g) {
            let b = &a.blocks[d as usize];
            v.extend(b.params.iter().map(typed));
            v.extend(b.insts.iter().filter_map(|i| Some((i.result?, i.ty?))));
        }
        (v, np)
    }

    // TRLC-LINKS: REQ-TC-107
    /// The constant step per trip of each 32-bit parameter of before header `h` (0 when
    /// not constant): the segment from `h` back to `h` with free parameters.
    fn steps(&self, h: u32) -> Result<Vec<(Value, i64)>, String> {
        let mut c = Ctx::new();
        let sh = self.shared(&mut c);
        let at = self.at_point(&mut c, (&sh, h, &[]))?;
        let params = &self.p.before.f.blocks[h as usize].params;
        let back = at.segs.0.exits.get(&h);
        let step = |c: &mut Ctx, v: &Value| -> Option<i64> {
            let (x0, x1) = (at.sts.0.env[v], *back?.1.env.get(v)?);
            if c.sort(x0) != Sort::Bv(32) {
                return None;
            }
            let d = c.sub(x1, x0);
            c.konst(d).map(|k| k as u32 as i32 as i64)
        };
        Ok(params
            .iter()
            .map(|v| (*v, step(&mut c, v).unwrap_or(0)))
            .collect())
    }
}

// TRLC-LINKS: REQ-TC-100
/// Shared variables for the `Eq` candidates at `h`: the before side's and the after
/// side's maps.
fn shared_vars(
    c: &mut Ctx,
    at: (&Function, u32),
    rels: &[Rel],
) -> (BTreeMap<Value, T>, BTreeMap<Value, T>) {
    let (before, h) = at;
    let mut sb: BTreeMap<Value, T> = BTreeMap::new();
    let mut sa: BTreeMap<Value, T> = BTreeMap::new();
    if h == 0 {
        return (sb, sa);
    }
    for r in rels {
        let Rel::Eq(x, y) = r else { continue };
        let v = c.var(
            &format!("cut_{}_{}_{}", h, x.0, y.0),
            sem::sort(before.ty(*x)),
        );
        sb.insert(*x, v);
        sa.insert(*y, v);
    }
    (sb, sa)
}

// TRLC-LINKS: REQ-TC-100
/// The memories at cut point `h`: the initial ones at the entry, else free variables.
fn cut_mems(c: &mut Ctx, sh: &Shared, h: u32) -> Mems {
    let (dm, pm, w) = if h == 0 {
        (sh.dm0, sh.pm0, sh.w0)
    } else {
        (
            c.var(&format!("cut_dm_{}", h), Sort::Mem),
            c.var(&format!("cut_pm_{}", h), Sort::Mem),
            c.var(&format!("cut_w_{}", h), Sort::Bv(64)),
        )
    };
    let loc = if h == 0 {
        let z = c.bv(0, 32);
        c.mem_const(z)
    } else {
        c.var(&format!("cut_loc_{}", h), Sort::Mem)
    };
    (dm, pm, loc, w)
}

// TRLC-LINKS: REQ-TC-100
/// Preconditions: the source assumptions, the source avoids `unreachable` (the readonly
/// globals join each query: [`with_globals`]).
fn preconditions(c: &mut Ctx, segb: &Segment) -> Vec<T> {
    let nub = c.not(segb.ub);
    vec![segb.assume, nub]
}

// TRLC-LINKS: REQ-TC-100
/// Adds to the query `q` the facts of the readonly globals its reads may hit, in the cut
/// point's memories `mems` (readonly globals hold their initializers in every memory state:
/// no defined program writes them).
fn with_globals(c: &mut Ctx, at: (&Shared, &sir::Module, Mems), q: &mut Vec<T>) {
    let (sh, mb, mems) = at;
    let mut sh2 = sh.clone();
    sh2.dm0 = mems.0;
    sh2.pm0 = mems.1;
    let f = sh2.facts(c, mb, q);
    q.extend(f);
}

/// The obligations of a cut point: hard ones (any violation fails the proof) and soft
/// ones (a violated candidate at a target is dropped).
struct Obligations {
    hard: Vec<T>,
    /// What each hard obligation says (for `SIR_TV_DEBUG`).
    names: Vec<String>,
    soft: Vec<(Rel, u32, T)>,
}

impl Obligations {
    // TRLC-LINKS: REQ-TC-100
    /// The candidates of one target the model violates, unless a hard obligation fails.
    fn failing(&self, mdl: &Model) -> Point {
        let nh = self.hard.len();
        if let Some(k) = mdl.values[..nh].iter().position(|v| *v != 0) {
            debug(|| format!("hard obligation fails: {}", self.names[k]));
            return Point::Fail;
        }
        // Drop the failing candidates of one target.
        let mut by: BTreeMap<u32, Vec<Rel>> = BTreeMap::new();
        for (s, v) in self.soft.iter().zip(&mdl.values[nh..]) {
            if *v != 0 {
                by.entry(s.1).or_default().push(s.0);
            }
        }
        match by.into_iter().next() {
            Some((d, v)) => Point::Drop(d, v),
            None => Point::Fail,
        }
    }
}

// TRLC-LINKS: REQ-TC-100
/// The obligations on how the segments return: the result reaches `unreachable` only
/// where the source does, they return under the same condition, with equal values,
/// memories (DM outside the dead frame; values pointing into it are indeterminate) and
/// world. Also returns the compared address.
fn ret_obligations(c: &mut Ctx, segs: (&Segment, &Segment), sh: &Shared) -> (T, Obligations) {
    let (segb, sega) = segs;
    let mut hard: Vec<T> = Vec::new();
    let a_ub = if sega.ub == segb.ub { c.ff() } else { sega.ub };
    hard.push(a_ub);
    hard.push(c.ne(segb.ret_reach, sega.ret_reach));
    let (cmp, outside) = encode::frame_test(c, "cut_cmp", sh);
    if let (Some(x), Some(y)) = (segb.ret, sega.ret) {
        let d = encode::differs_live(c, sh, (x, y));
        hard.push(c.and2(segb.ret_reach, d));
    }
    for (m1, m2, guard) in [(segb.dm, sega.dm, Some(outside)), (segb.pm, sega.pm, None)] {
        let (x, y) = (c.select(m1, cmp), c.select(m2, cmp));
        let d = encode::differs_live(c, sh, (x, y));
        let d = guard.map_or(d, |g| c.and2(g, d));
        hard.push(c.and2(segb.ret_reach, d));
    }
    let dw = c.ne(segb.world, sega.world);
    hard.push(c.and2(segb.ret_reach, dw));
    let mut names: Vec<String> = ["unreachable", "return reach", "return value"]
        .iter()
        .take(hard.len() - 3)
        .chain(&["returned DM", "returned PM", "returned world"])
        .map(|s| s.to_string())
        .collect();
    names.truncate(hard.len());
    let soft = Vec::new();
    (cmp, Obligations { hard, names, soft })
}

/// What the cut points reached are checked against: the relations, the header map and
/// the before side's first entries.
struct Targets<'t> {
    rels: &'t Rels,
    map: &'t CutMap,
    entry: &'t BTreeMap<u32, (T, CutState)>,
}

/// The exits of both sides into one cut point: (condition, state) each.
type ExitPair<'e> = (&'e (T, CutState), &'e (T, CutState));

impl Obligations {
    // TRLC-LINKS: REQ-TC-100
    /// The obligations at the cut points the segments reach (`None` when only one side
    /// reaches one).
    fn cuts(&mut self, c: &mut Ctx, segs: (&Segment, &Segment), at: (T, &Targets)) -> Option<()> {
        let ((segb, sega), (cmp, tg)) = (segs, at);
        let mut targets: BTreeSet<u32> = segb.exits.keys().copied().collect();
        for a in sega.exits.keys() {
            targets.insert(tg.map.a2b(*a)?);
        }
        for d in targets {
            let exits = (segb.exits.get(&d)?, sega.exits.get(&tg.map.after(d))?);
            let rels = &tg.rels[&d];
            self.exit(c, exits, (cmp, &homes(rels)));
            self.relations(c, exits, (d, rels, tg.entry.get(&d)));
        }
        Some(())
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-107
    /// One cut point reached by both sides: under the same condition, with memories equal
    /// outside the home words (the frame is live inside the function) and equal world.
    fn exit(&mut self, c: &mut Ctx, exits: ExitPair, at: (T, &[Home])) {
        let (((cb, xb), (ca, xa)), (cmp, hs)) = (exits, at);
        self.hard.push(c.ne(*cb, *ca));
        self.names.push("reach condition".into());
        for kind in [MemKind::Dm, MemKind::Pm, MemKind::Loc] {
            let (m1, m2) = (kind.get(xb), kind.get(xa));
            if m1 == m2 {
                continue;
            }
            let skip = rel::home_addrs(c, (hs, kind, false), &xb.env);
            let mut conds: Vec<T> = skip.iter().map(|a| c.ne(cmp, *a)).collect();
            let (x, y) = (c.select(m1, cmp), c.select(m2, cmp));
            conds.push(c.ne(x, y));
            conds.push(*cb);
            self.hard.push(c.and(&conds));
            self.names.push(format!("{:?} outside the homes", kind));
        }
        let dw = c.ne(xb.world, xa.world);
        self.hard.push(c.and2(*cb, dw));
        self.names.push("world at a cut".into());
    }

    // TRLC-LINKS: REQ-TC-100, REQ-TC-107
    /// The candidates at cut point `d`: each must hold where the point is reached.
    fn relations(
        &mut self,
        c: &mut Ctx,
        exits: ExitPair,
        at: (u32, &[Rel], Option<&(T, CutState)>),
    ) {
        let (((cb, xb), (_, xa)), (d, rels, ent)) = (exits, at);
        for r in rels {
            let broken = broken(c, r, ((xb, xa), ent));
            self.soft.push((*r, d, c.and2(*cb, broken)));
        }
    }
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-107
/// "Candidate `r` does not hold" in the exit states, given the header's first entry.
fn broken(c: &mut Ctx, r: &Rel, at: ((&CutState, &CutState), Option<&(T, CutState)>)) -> T {
    let ((xb, xa), ent) = at;
    match r {
        Rel::Eq(x, y) => match (xb.env.get(x), xa.env.get(y)) {
            (Some(tx), Some(ty)) => c.ne(*tx, *ty),
            _ => c.tt(),
        },
        Rel::Home(h) => rel::home_broken(c, h, (xb, xa)),
        Rel::Fact(f) => fact_broken(c, f, (&xb.env, ent)),
    }
}

// TRLC-LINKS: REQ-TC-107
/// "The fact does not hold" in the before env `env` (true without a first entry).
fn fact_broken(c: &mut Ctx, f: &Fact, at: (&BTreeMap<Value, T>, Option<&(T, CutState)>)) -> T {
    let (env, ent) = at;
    let term = ent.and_then(|(reach, st)| {
        let e = EntryAt {
            reach: *reach,
            env: &st.env,
        };
        rel::fact_term(c, f, (env, e))
    });
    match term {
        Some(t) => c.not(t),
        None => c.tt(),
    }
}
