// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The description's meaning on symbolic values (docs/design/ksyn.md section 6): the once
//! statements in PEx, then `count` iterations in each lane. Lane y of an access is the word
//! after lane x's (a broadcast load reads x's word in both); lane x's stream word of
//! iteration n is `n * step + at` from the stream's start (modulo the count when circular),
//! its ring word `(phase + n * step + at) mod len` from the ring's start. In the last iteration a `junky`
//! store writes its x word only and a `keepx` store its y word only. The guard records its
//! operands in each iteration; when an exit guard fires, the rest of the iteration is the
//! routine's: fresh values in every word it may write.

use std::collections::BTreeMap;

use crate::desc::{Desc, Opc, RegionKind, Stmt};
use crate::layout::Layout;
use crate::mrt::Bus;
use crate::sym::V;
use crate::symx::{Mem, World};

/// Where the description's places are.
#[derive(Clone, Debug, Default)]
pub struct Places {
    /// Address of each layout block.
    pub blocks: Vec<u32>,
    /// Start address of each stream region.
    pub streams: BTreeMap<usize, u32>,
    /// Phase of each ring region at entry.
    pub phases: BTreeMap<usize, u32>,
    /// Iterations of the call.
    pub count: u32,
    /// Per iteration: the exit guard fires (missing: it does not).
    pub fire: Vec<bool>,
    /// Initial budget when the guard declares `budget OBJ` (REQ-TC-941).
    pub budget: Option<u32>,
    /// Budget values the routine writes back at each fire (excess fires reuse the last, or
    /// `count`).
    pub refill: Vec<u32>,
    /// With `leave OBJ`: the fire (counted from 0, forced fires included) after which the
    /// routine sets the word's bit 31 (`-1.0`); every other fire leaves it `+inf`
    /// (REQ-TC-1101).
    pub leave_at: Option<usize>,
}

/// The guard's operands in one iteration, per lane: the condition value, then the kept
/// values.
pub type Seen = Vec<[V; 2]>;

/// The reference run's results.
#[derive(Clone, Debug, Default)]
pub struct Ref {
    pub mem: Mem,
    /// Per guard branch executed: its iteration number and observed operands.
    pub guards: Vec<(u32, Seen)>,
    /// Per guard branch executed (non-forced iterations): whether the guard fires.
    pub guard_fire: Vec<bool>,
    /// Per fired iteration: its number and the memory the routine finds.
    pub fired: Vec<(u32, Mem)>,
    /// Per fired iteration: the words the routine writes (fresh values `fire<n>:...`).
    pub effects: Vec<Vec<(u32, V)>>,
    /// Per fired iteration: the words the routine may read (`None`: all), compared at
    /// its call.
    pub reads: Vec<Option<Vec<u32>>>,
    /// Per fired iteration: the elapsed hot iterations since entry or the previous fire.
    pub fire_elapsed: Vec<u32>,
    /// Per fired iteration: expected `keep` values for a forced fire of `guard call`
    /// (`None` for normal guard fires and `guard exit`).
    pub fire_kept: Vec<Option<Vec<[V; 2]>>>,
    /// Elapsed hot iterations of the final segment (returned in R0 by tracked kernels).
    pub final_elapsed: u32,
    /// The samples left when the kernel leaves on its `leave` word (0: it runs them all).
    pub left: u32,
}

/// The values of one iteration, per lane.
type Vals = BTreeMap<usize, [V; 2]>;

/// The reference interpreter.
struct Interp<'a> {
    d: &'a Desc,
    l: &'a Layout,
    p: &'a Places,
    out: Ref,
    /// The values so far, and the iteration being run.
    vals: Vals,
    at: Iter,
    /// The words the current iteration accessed so far, with their objects.
    foot: Vec<(usize, u32)>,
}

/// An iteration: its number, its lanes, whether it is the call's last.
#[derive(Clone, Copy, Debug, Default)]
struct Iter {
    n: u32,
    lanes: usize,
    last: bool,
}

/// Tracking counters carried across iterations of [`run`].
struct TrackRun {
    elapsed: u32,
    budget_rem: Option<u32>,
    fire_ix: usize,
    /// The samples left after a fire that sets the `leave` word.
    left: Option<u32>,
}

// TRLC-LINKS: REQ-TC-784, REQ-TC-941
/// Run description `d` with layout `l` and places `p`.
pub fn run(w: &mut World, (d, l): (&Desc, &Layout), p: &Places) -> Ref {
    let mut it = Interp {
        d,
        l,
        p,
        out: Ref::default(),
        vals: Vals::new(),
        at: Iter::default(),
        foot: Vec::new(),
    };
    if let (Some(bobj), Some(b)) = (d.budget(), p.budget) {
        it.set_budget_mem(bobj, b);
    }
    let pins = it.pins();
    it.run_once(w, &pins);
    let mut tr = TrackRun {
        elapsed: 0,
        budget_rem: d.budget().and(p.budget),
        fire_ix: 0,
        left: None,
    };
    for n in 0..p.count {
        it.run_iter((w, &pins), n, &mut tr);
        if tr.left.is_some() {
            break;
        }
    }
    it.out.final_elapsed = tr.elapsed;
    it.out.left = tr.left.unwrap_or(0);
    it.out
}

impl Interp<'_> {
    // TRLC-LINKS: REQ-TC-784
    /// Runs all `once` statements with initial `pins`.
    fn run_once(&mut self, w: &mut World, pins: &Vals) {
        self.vals = pins.clone();
        self.at = Iter {
            n: 0,
            lanes: 1,
            last: false,
        };
        for s in &self.d.once {
            self.stmt(w, s);
        }
    }

    // TRLC-LINKS: REQ-TC-941, REQ-TC-1101
    /// Records `elapsed` and `kept` for a fired iteration, refills the budget when declared,
    /// writes the `leave` word (set at fire `leave_at`: the call ends after this sample),
    /// and resets segment tracking in `tr`.
    fn record_fire(&mut self, tr: &mut TrackRun, kept: Option<Vec<[V; 2]>>) {
        self.out.fire_elapsed.push(tr.elapsed);
        self.out.fire_kept.push(kept);
        if let Some(bobj) = self.d.budget() {
            let next_b = self.next_budget(tr.fire_ix);
            self.refill_budget(bobj, next_b);
            tr.budget_rem = Some(next_b);
        }
        if let Some(lobj) = self.d.leave() {
            let leave = self.p.leave_at == Some(tr.fire_ix);
            self.refill_budget(lobj, if leave { 0xBF80_0000 } else { 0x7F80_0000 });
            if leave {
                tr.left = Some(self.p.count - self.at.n - 1);
            }
        }
        tr.elapsed = 0;
        tr.fire_ix += 1;
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-941
    /// Executes iteration `n` (forced fire when budget is zero, else normal hot/guard path)
    /// and updates `tr`.
    fn run_iter(&mut self, (w, pins): (&mut World, &Vals), n: u32, tr: &mut TrackRun) {
        self.vals = pins.clone();
        self.at = Iter {
            n,
            lanes: usize::from(self.d.lanes),
            last: n + 1 == self.p.count,
        };
        if tr.budget_rem == Some(0) {
            let kept = self.forced_iteration(w);
            self.record_fire(tr, kept);
            return;
        }
        let fire = self.p.fire.get(n as usize) == Some(&true);
        let before = self.out.fired.len();
        self.iteration(w, fire);
        if self.out.fired.len() > before {
            self.record_fire(tr, None);
            return;
        }
        tr.elapsed += 1;
        if let Some(rem) = &mut tr.budget_rem {
            *rem -= 1;
        }
    }
    // TRLC-LINKS: REQ-TC-784
    /// The pinned values (their constant in both lanes).
    fn pins(&self) -> Vals {
        self.d
            .pins
            .iter()
            .map(|p| {
                let bits = p.init.parse::<f32>().map_or(0, f32::to_bits);
                (p.val, [V::C(bits); 2])
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-941
    /// One statement of the current iteration.
    fn stmt(&mut self, w: &mut World, s: &Stmt) {
        match s {
            Stmt::Load { dst, obj, bcast } => self.load(w, *dst, (*obj, *bcast)),
            Stmt::Gather { dst, obj, idx, .. } => {
                let base = self.span_base(*obj);
                let v = w.gather(&self.out.mem, base, self.vals[idx][0]);
                self.vals.insert(*dst, [v.unwrap_or(V::C(0)), V::C(0)]);
            }
            Stmt::Scatter { src, obj, idx, .. } => {
                let base = self.span_base(*obj);
                let v = (self.vals[idx][0], self.vals[src][0]);
                for (a, x) in w.scatter(&self.out.mem, base, v).unwrap_or_default() {
                    self.out.mem.words.insert(a, x);
                }
            }
            Stmt::Store {
                src,
                obj,
                swap,
                junk_y,
                keep_x,
                lane,
            } => self.store(*src, *obj, (*swap, *junk_y, *keep_x, *lane)),
            Stmt::Op { opc, dsts, srcs } => self.op(w, *opc, (dsts, srcs)),
            Stmt::Guard { on, keep, .. } => {
                let seen = std::iter::once(on)
                    .chain(keep)
                    .map(|v| self.vals[v])
                    .collect();
                self.out.guards.push((self.at.n, seen));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-820, REQ-TC-941
    /// Handles a guard statement after its observation has been recorded; returns `true`
    /// when an exit guard fired and ended the iteration early.
    fn guard_after(&mut self, w: &mut World, s: &Stmt, fire: bool) -> bool {
        let Stmt::Guard { exit, .. } = *s else {
            return false;
        };
        self.out.guard_fire.push(fire);
        if !fire {
            return false;
        }
        if exit {
            self.fire(w);
        } else {
            self.call(w);
        }
        exit
    }

    // TRLC-LINKS: REQ-TC-784, REQ-TC-820, REQ-TC-941
    /// The statements of the current iteration; when the guard fires (`fire`), up to it,
    /// then the routine.
    fn iteration(&mut self, w: &mut World, fire: bool) {
        self.foot.clear();
        for s in &self.d.stmts {
            self.stmt(w, s);
            if self.guard_after(w, s, fire) {
                return;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-941
    /// A forced-fire iteration when the budget runs out: for `guard exit` runs the routine
    /// directly without hot statements; for `guard call` runs statements up to the guard
    /// (returning the expected `keep` values) and calls the routine.
    fn forced_iteration(&mut self, w: &mut World) -> Option<Vec<[V; 2]>> {
        self.foot.clear();
        if self.d.exit_guard() {
            self.fire(w);
            return None;
        }
        for s in &self.d.stmts {
            if let Stmt::Guard { keep, .. } = s {
                let kept = keep.iter().map(|v| self.vals[v]).collect();
                self.call(w);
                return Some(kept);
            }
            self.stmt(w, s);
        }
        None
    }

    // TRLC-LINKS: REQ-TC-941
    /// The concrete budget value written back by fire `fire_ix`.
    fn next_budget(&self, fire_ix: usize) -> u32 {
        self.p
            .refill
            .get(fire_ix)
            .copied()
            .or_else(|| self.p.refill.last().copied())
            .unwrap_or(self.p.count)
    }

    // TRLC-LINKS: REQ-TC-941
    /// Write concrete budget `val` into every copy of table object `obj` in `self.out.mem`.
    fn set_budget_mem(&mut self, obj: usize, val: u32) {
        let lanes = u32::from(self.d.lanes.max(1));
        for lane in 0..lanes {
            for (a, _) in self.copies(obj, lane) {
                self.out.mem.words.insert(a, V::C(val));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-941
    /// Record concrete budget refill `val` in both `self.out.mem` and the last fire's
    /// `effects` so `symx` reads the concrete refilled budget on re-entry.
    fn refill_budget(&mut self, obj: usize, val: u32) {
        let lanes = u32::from(self.d.lanes.max(1));
        let addrs: Vec<u32> = (0..lanes)
            .flat_map(|lane| self.copies(obj, lane).into_iter().map(|x| x.0))
            .collect();
        if let Some(eff) = self.out.effects.last_mut() {
            eff.retain(|(a, _)| !addrs.contains(a));
            for &a in &addrs {
                eff.push((a, V::C(val)));
            }
        }
        for a in addrs {
            self.out.mem.words.insert(a, V::C(val));
        }
    }

    // TRLC-LINKS: REQ-TC-870
    /// A guard call fires (docs/design/ksyn.md 3.7): the routine finds the words of its
    /// objects the iteration accessed as the iteration left them, and writes fresh values
    /// to those of the objects it writes, in every copy (3.4); the iteration goes on.
    /// Without `reads` (the barrier form) it finds the whole memory and writes nothing.
    fn call(&mut self, w: &mut World) {
        let n = self.at.n;
        self.out.fired.push((n, self.out.mem.clone()));
        let Some(r) = self.d.residual() else {
            self.out.reads.push(None);
            self.out.effects.push(Vec::new());
            return;
        };
        let words = |f: &dyn Fn(usize) -> bool| {
            let mut a: Vec<u32> = self
                .foot
                .iter()
                .filter(|(o, _)| f(*o))
                .map(|x| x.1)
                .collect();
            a.sort_unstable();
            a.dedup();
            a
        };
        let read = words(&|o| r.touches(o));
        let foot = self.foot.iter().filter(|(o, _)| r.writes.contains(o));
        let mut written: Vec<(u32, String)> =
            foot.flat_map(|&(o, a)| self.word_copies(o, a)).collect();
        written.sort();
        written.dedup_by_key(|x| x.0);
        let eff: Vec<(u32, V)> = written
            .into_iter()
            .map(|(a, name)| (a, w.terms.leaf(format!("fire{n}{name}"))))
            .collect();
        for &(a, v) in &eff {
            self.out.mem.words.insert(a, v);
        }
        self.out.reads.push(Some(read));
        self.out.effects.push(eff);
    }

    // TRLC-LINKS: REQ-TC-820
    /// The exit guard fires: the routine finds the memory as it is (no store of the
    /// iteration done) and runs the exact iteration, which writes fresh values to every word
    /// it may store: the words the iteration stores and those of the objects the guard says
    /// the routine writes (every object when it does not say).
    fn fire(&mut self, w: &mut World) {
        let n = self.at.n;
        self.out.fired.push((n, self.out.mem.clone()));
        self.out.reads.push(None);
        let d = self.d;
        let mut objs: Vec<usize> = d
            .stmts
            .iter()
            .filter_map(|s| match s {
                Stmt::Store { obj, .. } => Some(*obj),
                _ => None,
            })
            .collect();
        objs.extend(self.routine_writes());
        objs.sort_unstable();
        objs.dedup();
        let lanes = 0..self.at.lanes as u32;
        let words: Vec<(u32, String)> = objs
            .into_iter()
            .flat_map(|o| lanes.clone().map(move |lane| (o, lane)))
            .flat_map(|(o, lane)| self.copies(o, lane))
            .collect();
        let eff: Vec<(u32, V)> = words
            .into_iter()
            .map(|(a, name)| (a, w.terms.leaf(format!("fire{n}{name}"))))
            .collect();
        for &(a, v) in &eff {
            self.out.mem.words.insert(a, v);
        }
        self.out.effects.push(eff);
    }

    // TRLC-LINKS: REQ-TC-820
    /// The objects the guard's routine writes (`writes`, else every object).
    fn routine_writes(&self) -> Vec<usize> {
        let w = self.d.stmts.iter().find_map(|s| match s {
            Stmt::Guard { writes, .. } => Some(writes.clone()),
            _ => None,
        });
        match w.flatten() {
            Some(list) => list,
            None => (0..self.d.objs.len()).collect(),
        }
    }

    // TRLC-LINKS: REQ-TC-893
    /// Every copy of word `a` of object `obj` with its name ([`Self::copies`]): a routine
    /// that writes the word writes each copy (docs/design/ksyn.md 3.4).
    fn word_copies(&self, obj: usize, a: u32) -> Vec<(u32, String)> {
        (0..self.at.lanes as u32)
            .map(|lane| self.copies(obj, lane))
            .find(|c| c.iter().any(|x| x.0 == a))
            .unwrap_or_else(|| vec![(a, format!("@{a:#x}"))])
    }

    // TRLC-LINKS: REQ-TC-820
    /// Every word of lane `lane` of object `obj` in the current iteration, with a name that
    /// is the same for every copy of a table or record word (`:OBJ.x`), else `@ADDR`.
    fn copies(&self, obj: usize, lane: u32) -> Vec<(u32, String)> {
        let d = self.d;
        let moving = matches!(
            d.regions[d.objs[obj].region].kind,
            RegionKind::Stream { .. } | RegionKind::Ring { .. }
        );
        if moving {
            let a = self.addr(obj, lane);
            return vec![(a, format!("@{a:#x}"))];
        }
        let name = format!(":{}.{}", d.obj_name(obj), ["x", "y"][lane as usize]);
        self.l.place[obj]
            .iter()
            .flatten()
            .map(|(b, w)| (self.p.blocks[*b] + w + lane, name.clone()))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-784
    /// Load object `obj` into value `dst` (lane x's word in both lanes when `bcast`).
    fn load(&mut self, w: &mut World, dst: usize, (obj, bcast): (usize, bool)) {
        let mut v = [V::C(0); 2];
        for (lane, x) in v.iter_mut().enumerate().take(self.at.lanes) {
            let a = self.addr(obj, if bcast { 0 } else { lane as u32 });
            self.foot.push((obj, a));
            *x = self.out.mem.read(w, a);
        }
        self.vals.insert(dst, v);
    }

    // TRLC-LINKS: REQ-TC-784
    /// Store value `src` to object `obj`: lanes exchanged when `swap`; in the last
    /// iteration, lane y left out when `junk_y`, lane x when `keep_x`; only lane `lane`'s
    /// word when given.
    fn store(
        &mut self,
        src: usize,
        obj: usize,
        (swap, junk_y, keep_x, lane): (bool, bool, bool, Option<u8>),
    ) {
        let v = self.vals[&src];
        let other = |l: usize| lane.is_some_and(|k| usize::from(k) != l);
        let left_out = [keep_x, junk_y].map(|k| k && self.at.last);
        for l in (0..self.at.lanes).filter(|&l| !left_out[l] && !other(l)) {
            let from = if swap { 1 - l } else { l };
            let a = self.addr(obj, l as u32);
            self.foot.push((obj, a));
            self.out.mem.words.insert(a, v[from]);
        }
    }

    // TRLC-LINKS: REQ-TC-819, REQ-TC-850
    /// The first word of a gather's or scatter's span: a still stream's word, or a ring's
    /// from its base.
    fn span_base(&self, obj: usize) -> u32 {
        let o = &self.d.objs[obj];
        match self.d.regions[o.region].kind {
            RegionKind::Ring { .. } => {
                let b = self.l.blocks.iter().position(|b| b.region == o.region);
                self.p.blocks[b.unwrap_or(0)] + o.at.unwrap_or(0)
            }
            _ => self.addr(obj, 0),
        }
    }

    // TRLC-LINKS: REQ-TC-784
    /// The word of lane `lane` of object `obj` in the current iteration.
    fn addr(&self, obj: usize, lane: u32) -> u32 {
        let d = self.d;
        let o = &d.objs[obj];
        let at = i64::from(o.at.unwrap_or(0));
        let n = i64::from(self.at.n);
        match d.regions[o.region].kind {
            RegionKind::Stream { step, circ } => {
                let k = n * i64::from(step) + at;
                let k = if circ {
                    k.rem_euclid(i64::from(self.p.count))
                } else {
                    k
                };
                self.p.streams[&o.region].wrapping_add(k as u32) + lane
            }
            RegionKind::Ring { len, step } => {
                let b = self
                    .l
                    .blocks
                    .iter()
                    .position(|b| b.region == o.region)
                    .unwrap_or(0);
                let ph = i64::from(self.p.phases.get(&o.region).copied().unwrap_or(0));
                let k = (ph + n * i64::from(step) + at).rem_euclid(i64::from(len));
                self.p.blocks[b] + k as u32 + lane
            }
            _ => {
                let (b, w) = [Bus::Dm, Bus::Pm]
                    .into_iter()
                    .find_map(|bus| self.l.at(obj, bus))
                    .unwrap_or((0, 0));
                self.p.blocks[b] + w + lane
            }
        }
    }

    // TRLC-LINKS: REQ-TC-784
    /// An operation in each lane (a lane exchange swaps the lanes; add-subtract gives both).
    fn op(&mut self, w: &mut World, opc: Opc, (dsts, srcs): (&[usize], &[usize])) {
        let a: Vec<[V; 2]> = srcs.iter().map(|s| self.vals[s]).collect();
        let mut res = vec![[V::C(0); 2]; dsts.len()];
        for lane in 0..self.at.lanes {
            let args: Vec<V> = a.iter().map(|x| x[lane]).collect();
            match opc {
                Opc::Swap => res[0][lane] = a[0][1 - lane],
                Opc::Copy => res[0][lane] = a[0][lane],
                Opc::Sel { float, cmp } => {
                    let x = [args[0], args[1], args[2], args[3]];
                    res[0][lane] = w.terms.select((float, cmp), x);
                }
                Opc::FAddSub => {
                    res[0][lane] = w.terms.apply(Opc::FAdd, args.clone());
                    res[1][lane] = w.terms.apply(Opc::FSub, args);
                }
                o => res[0][lane] = w.terms.apply(o, args),
            }
        }
        for (d, v) in dsts.iter().zip(res) {
            self.vals.insert(*d, v);
        }
    }
}
