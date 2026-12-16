// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! One attempt of the integrated modulo scheduler (docs/design/ksyn.md section 5): ops are
//! placed in time order into the modulo reservation table, each with its registers;
//! loads are placed backward from their use, as late as a bus slot allows.

use crate::ir::{Edge, Kind, Unit};
use crate::mrt::{Bus, Mrt};
use crate::prep::Ctx;
use crate::regs::Regs;

/// The knobs of one attempt (drawn from its seed by the search).
#[derive(Clone, Debug)]
pub struct Knobs {
    /// How many ops (program order) beyond the oldest unplaced one may be placed.
    pub window: usize,
    /// Weight of the program position against the height in the priority.
    pub prog_w: f64,
    /// Per-op priority noise.
    pub noise: Vec<f64>,
    /// Emission rotation (the loop body starts at this schedule time; at most II).
    pub rotation: i32,
    /// Table loads try the PM bus first.
    pub pm_first: bool,
    /// How far before its use a load may go.
    pub reach: i32,
    /// Per value: one load serves all its uses (else one load per use).
    pub share: Vec<bool>,
    /// Register choice: the free run that fits best (else the longest).
    pub best_fit: bool,
    /// Iterations in flight: every op is placed before `stages * II`.
    pub stages: i32,
    /// Below this many registers without an open value, ops that free registers go first.
    pub press: u32,
    /// A loaded value unread this long is dropped from its register.
    pub keep: i32,
    /// Order ops by [`Ctx::pulled`] (else description order).
    pub pull: bool,
    /// Values only take registers of their preferred group (loads: of the wanted role).
    pub strict: bool,
    /// Room a computed value needs in its register when iterations overlap.
    pub min_room: i32,
    /// How far before the kernel's first instruction a load may go (into the previous
    /// pass of the loop).
    pub pre: i32,
    /// Ops in chunks of this many (description order): a chunk goes before the next,
    /// height decides inside (0: weigh position by `prog_w` instead).
    pub chunk: usize,
    /// Per-chunk shift of its place in the chunk order.
    pub chunk_noise: Vec<f64>,
    /// Diagnostics: report idle ALU cycles.
    pub trace: bool,
    /// Extra cycles past `stages * II` (a schedule that uses them is only a score).
    pub slack: i32,
    /// Every value is loaded at most once (no reloads; for emitters that need it).
    pub single: bool,
    /// A computed value may take a register it must leave within `min_room` cycles (its
    /// uses then get that deadline); else only one free to the kernel's end.
    pub short: bool,
    /// Memory accesses prefer instructions without another one (addressed by offset, they
    /// need no modify register).
    pub lone: bool,
    /// Accesses of places at producer-given offsets (streams, fixed regions, rings) that
    /// may share an instruction with another access; the rest go alone (addressed by
    /// offset, no modify register). Negative: no limit. Set by the search when a schedule's
    /// accesses ran out of index or modify registers, never drawn.
    pub pairs: i32,
    /// The search's robustness rules (REQ-TC-840: no reload that takes a bus slot the
    /// accesses still to place need, solo accesses that start their own chains, the
    /// [`Knobs::pairs`] retries); off reproduces the kernels of the engine before them.
    pub robust: bool,
    /// Lifetime-sensitive placement (REQ-TC-844, robust only; negative: off): a compute
    /// whose operands are all loads waits while its last same-iteration consumer could not
    /// start within this many cycles of its result; ops that free registers join the
    /// candidates outside the window.
    pub late: i32,
    /// Registers [`Attempt::room`] keeps free for operand loads (REQ-TC-845; robust draw).
    pub reserve: i32,
    /// The register-pressure rules (REQ-TC-844..846: [`Knobs::late`], [`Knobs::reserve`],
    /// every operand position a use); off reproduces the attempts before them.
    pub pressure: bool,
    /// The schedule is the constructive core's with these settings (REQ-TC-878; the other
    /// knobs are unused).
    pub core: Option<crate::rows::Params>,
}

/// What a placed part occupies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartKind {
    Mul,
    Alu,
    Move,
    Mem(Bus),
    Call,
    /// A select's conditional copy (its compare is an `Alu` part of the same op).
    Cond,
}

/// A placed part of an instruction.
#[derive(Clone, Debug)]
pub struct Part {
    pub op: usize,
    pub t: i32,
    pub kind: PartKind,
    /// Operand registers in emitted order, and the value instances they hold.
    pub srcs: Vec<u8>,
    pub vsrc: Vec<usize>,
    pub dsts: Vec<u8>,
    pub vdst: Vec<usize>,
}

/// A value instance: one register holding one value from a write to its last read.
#[derive(Clone, Debug)]
pub struct VInst {
    pub val: usize,
    pub reg: u8,
    pub w: i32,
    /// Uses still to place.
    pub left: usize,
    /// Written by a compute (else a load or a pin).
    pub computed: bool,
}

impl Schedule {
    // TRLC-LINKS: REQ-TC-902
    /// Whether part `p` is a conditional lane store ([`Ctx::tf_lane`]): the lane store's
    /// one part, without the transfer to a scratch register that the other form has.
    pub fn tf_store(&self, cx: &Ctx, p: usize) -> bool {
        let op = self.parts[p].op;
        cx.tf_lane(op)
            && matches!(self.parts[p].kind, PartKind::Mem(_))
            && !(self.parts.iter()).any(|q| q.op == op && q.kind == PartKind::Move)
    }

    // TRLC-LINKS: REQ-TC-781
    /// Instructions from the first to the last occupied one.
    pub fn length(&self) -> i32 {
        self.parts.iter().map(|p| p.t + 1).max().unwrap_or(0)
    }
}

/// A failed attempt: how far it got.
#[derive(Clone, Debug)]
pub struct Fail {
    /// Ops placed when it stopped.
    pub placed: usize,
    pub msg: String,
    /// The limit that stopped it, in words (the search counts these), and the op it
    /// stopped.
    pub cause: (String, String),
    /// Values that held a register longest without a read when it stopped, as spill
    /// candidates (REQ-TC-843).
    pub wishes: Vec<Wish>,
}

/// A spill candidate of a failed attempt: a value that could not be loaded again, held in a
/// register since `age` instructions, and its uses placed by then (op indices).
#[derive(Clone, Debug)]
pub struct Wish {
    pub val: usize,
    pub age: i32,
    pub placed: Vec<usize>,
}

/// Spill candidates a failed attempt names at most.
const WISHES: usize = 4;

impl Fail {
    // TRLC-LINKS: REQ-TC-840
    /// The class of the failure the search tallies.
    pub fn class(&self) -> String {
        format!("placement: {}", self.cause.0)
    }
}

/// A finished schedule.
#[derive(Clone, Debug)]
pub struct Schedule {
    pub ii: i32,
    pub rotation: i32,
    pub parts: Vec<Part>,
    pub vis: Vec<VInst>,
    /// Bus of each region (for tables: `None`, per access).
    pub region_bus: Vec<Option<Bus>>,
    /// Made with [`Knobs::robust`] (the addressing follows it).
    pub robust: bool,
    /// Addressed with the wide forms first (the constructive core, REQ-TC-890).
    pub wide: bool,
    /// Laid out and addressed by chain steps (REQ-TC-908, [`crate::laid`]).
    pub chains: bool,
    /// Objects that count as accessed more than once in the chain-step classification
    /// (their loads were offered again, REQ-TC-909).
    pub hot: Vec<usize>,
    /// Laid out and addressed with level chains (REQ-TC-910, [`crate::laid::Run`]).
    pub levels: bool,
    /// Produced under `Params::swing` (enables shared-chain fallback in addressing, REQ-TC-977).
    pub swing: bool,
}

/// The state of one attempt.
pub struct Attempt<'c, 'a> {
    pub(crate) cx: &'c Ctx<'a>,
    pub(crate) k: &'c Knobs,
    pub(crate) ii: i32,
    pub(crate) mrt: Mrt,
    pub(crate) regs: Regs,
    pub(crate) parts: Vec<Part>,
    pub(crate) vis: Vec<VInst>,
    /// Placed times of each op (loads may have several instances).
    pub(crate) time: Vec<Vec<i32>>,
    /// The open instance of each value.
    pub(crate) live: Vec<Option<usize>>,
    /// Uses of each value still to place.
    pub(crate) left: Vec<usize>,
    pub(crate) region_bus: Vec<Option<Bus>>,
    /// Heights at this II (recurrences included).
    pub(crate) height: Vec<i32>,
    hmax: i32,
    /// Accesses at producer-given offsets that may still share an instruction
    /// ([`Knobs::pairs`]).
    pub(crate) pairs_left: i32,
}

/// Its name only: the state is large and holds references to shared data.
impl<'c, 'a> std::fmt::Debug for Attempt<'c, 'a> {
    // TRLC-LINKS: REQ-TC-781
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Attempt").finish_non_exhaustive()
    }
}

impl<'c, 'a> Attempt<'c, 'a> {
    // TRLC-LINKS: REQ-TC-781
    pub fn new(cx: &'c Ctx<'a>, ii: i32, k: &'c Knobs) -> Self {
        let left = cx.g.uses.iter().map(Vec::len).collect();
        let mut a = Attempt {
            cx,
            k,
            ii,
            mrt: Mrt::new(ii, cx.m.pm(), k.rotation.min(ii)).with_slack(k.slack),
            regs: Regs::new(ii, cx.pinned),
            parts: Vec::new(),
            vis: Vec::new(),
            time: vec![Vec::new(); cx.g.ops.len()],
            live: vec![None; cx.d.vals.len()],
            left,
            region_bus: initial_bus(cx),
            height: cx.heights_ii(ii).unwrap_or_else(|| cx.height.clone()),
            hmax: 0,
            pairs_left: if k.pairs < 0 { i32::MAX } else { k.pairs },
        };
        a.hmax = a.height.iter().copied().max().unwrap_or(0);
        a.pin_values();
        a
    }

    // TRLC-LINKS: REQ-TC-781
    /// Pinned values are instances held for the whole kernel (outside the register file).
    fn pin_values(&mut self) {
        for p in &self.cx.d.pins {
            self.vis.push(VInst {
                val: p.val,
                reg: p.reg,
                w: -1_000_000,
                left: usize::MAX,
                computed: false,
            });
            self.live[p.val] = Some(self.vis.len() - 1);
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Run the attempt: `Err` names the op that could not be placed.
    pub fn run(mut self) -> Result<Schedule, Fail> {
        let todo = self.todo();
        let horizon = self.k.stages * self.ii + self.k.slack;
        for cyc in 0..horizon {
            self.retire_stale(cyc);
            let cands = self
                .candidates(&todo, cyc)
                .inspect_err(|_| self.trace_dump())?;
            if cands.is_empty() && self.all_placed(&todo) {
                return Ok(self.finish());
            }
            for o in cands {
                self.try_op(o, cyc);
            }
            if self.k.trace {
                self.report_idle(&todo, cyc);
            }
        }
        if self.all_placed(&todo) {
            return Ok(self.finish());
        }
        let rest: Vec<usize> = todo
            .iter()
            .copied()
            .filter(|&o| self.time[o].is_empty())
            .collect();
        Err(Fail {
            placed: self.placed(),
            msg: format!("not placed by time {horizon}: ops {rest:?}"),
            cause: rest
                .first()
                .map_or(Default::default(), |&o| self.cause(o, (0, horizon - 1))),
            wishes: self.wishes(horizon),
        })
    }

    // TRLC-LINKS: REQ-TC-781
    /// The ops to place (loads go with their uses) in program order, or pulled order by
    /// the knob.
    fn todo(&self) -> Vec<usize> {
        let mut todo: Vec<usize> = (0..self.cx.g.ops.len())
            .filter(|&o| self.cx.unit(o) != Unit::Mem || self.is_store(o))
            .collect();
        if self.k.pull {
            todo.sort_by(|&a, &b| {
                self.cx.pulled[a]
                    .total_cmp(&self.cx.pulled[b])
                    .then(a.cmp(&b))
            });
        }
        todo
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-850
    /// Whether `o` writes memory (a store or a scatter).
    pub(crate) fn is_store(&self, o: usize) -> bool {
        crate::ir::writes(&self.cx.g.ops[o].kind)
    }

    // TRLC-LINKS: REQ-TC-781
    /// The latest read of `o`'s computed operands that their registers allow (a computed
    /// value cannot be loaded again).
    fn hold_limit(&self, o: usize) -> i32 {
        let free = i32::MAX / 2;
        if !self.time[o].is_empty() {
            return free;
        }
        self.cx.g.ops[o]
            .srcs
            .iter()
            .filter_map(|&v| self.live[v])
            .filter(|&vi| self.vis[vi].computed && self.vis[vi].left != usize::MAX)
            .filter_map(|vi| self.regs.hold(self.vis[vi].reg, vi).filter(|h| h.open))
            .fold(free, |t, h| t.min(h.cap))
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether op `o` is a load (placed on demand, possibly several times).
    pub(crate) fn is_load(&self, o: usize) -> bool {
        matches!(self.cx.g.ops[o].kind, Kind::Load { via: false, .. })
    }

    // TRLC-LINKS: REQ-TC-781
    /// Diagnostics: an instruction left without an ALU op while ALU ops were ready.
    fn report_idle(&self, todo: &[usize], cyc: i32) {
        let s = self.mrt.at(cyc);
        if !s.alu_open() || s.call.is_some() {
            return;
        }
        let ready: Vec<String> = todo
            .iter()
            .filter(|&&o| self.time[o].is_empty() && self.cx.unit(o) == Unit::Alu)
            .filter(|&&o| self.earliest(o, true).is_some_and(|t| t <= cyc))
            .map(|&o| self.why(o, cyc))
            .collect();
        eprintln!("idle ALU at {cyc}: {} ready {ready:?}", ready.len());
    }

    // TRLC-LINKS: REQ-TC-782
    /// With the trace knob, the parts placed so far (a failed attempt's state).
    fn trace_dump(&self) {
        if !self.k.trace {
            return;
        }
        let held = self.live.iter().flatten().map(|&vi| &self.vis[vi]);
        for x in held.filter(|x| x.left != usize::MAX) {
            let uses = self.cx.g.uses[x.val].iter().map(|u| u.0);
            let rest: Vec<usize> = uses.filter(|&u| self.time[u].is_empty()).collect();
            eprintln!(
                "held {} r{} from {} computed {} uses left {rest:?}",
                self.cx.d.vals[x.val], x.reg, x.w, x.computed
            );
        }
        let s = Schedule {
            ii: self.ii,
            rotation: self.k.rotation.min(self.ii),
            parts: self.parts.clone(),
            vis: Vec::new(),
            region_bus: Vec::new(),
            robust: self.k.robust,
            wide: false,
            chains: false,
            hot: Vec::new(),
            levels: false,
            swing: false,
        };
        dump(self.cx, &s);
    }

    // TRLC-LINKS: REQ-TC-781
    /// Ops other than loads placed so far (the progress of a failed attempt).
    fn placed(&self) -> usize {
        (0..self.time.len())
            .filter(|&o| !self.is_load(o) && !self.time[o].is_empty())
            .count()
    }

    // TRLC-LINKS: REQ-TC-843
    /// At time `cyc` of a failed attempt: the computed values (no load makes them again)
    /// with uses to place, held at least half an II, oldest first.
    fn wishes(&self, cyc: i32) -> Vec<Wish> {
        let mut w: Vec<Wish> = self
            .live
            .iter()
            .flatten()
            .map(|&vi| &self.vis[vi])
            .filter(|x| x.computed && x.left > 0 && x.left != usize::MAX)
            .filter(|x| 2 * (cyc - x.w) >= self.ii && self.renamable_use(x.val))
            .map(|x| Wish {
                val: x.val,
                age: cyc - x.w,
                placed: self.cx.g.uses[x.val]
                    .iter()
                    .map(|u| u.0)
                    .filter(|&o| !self.time[o].is_empty())
                    .collect(),
            })
            .collect();
        w.sort_by_key(|x| (std::cmp::Reverse(x.age), x.val));
        w.truncate(WISHES);
        w
    }

    // TRLC-LINKS: REQ-TC-843
    /// Whether value `v` has an unplaced use a spill's reload could serve (not a store to
    /// a scratch word, not the guard).
    fn renamable_use(&self, v: usize) -> bool {
        self.cx.g.uses[v].iter().any(|&(o, _)| {
            let spill_store =
                matches!(self.cx.g.ops[o].kind, Kind::Store { obj, .. } if self.cx.d.scratch(obj));
            self.time[o].is_empty() && !spill_store && self.cx.g.ops[o].kind != Kind::Guard
        })
    }

    // TRLC-LINKS: REQ-TC-781
    fn all_placed(&self, todo: &[usize]) -> bool {
        todo.iter().all(|&o| !self.time[o].is_empty())
    }

    // TRLC-LINKS: REQ-TC-781
    /// Unplaced ops inside the program-order window, most urgent first; `Err` when an op's
    /// deadline (from a placed op of a later iteration) has passed.
    fn candidates(&self, todo: &[usize], cyc: i32) -> Result<Vec<usize>, Fail> {
        let open: Vec<usize> = todo
            .iter()
            .copied()
            .filter(|&o| self.time[o].is_empty())
            .collect();
        let Some(&first) = open.first() else {
            return Ok(Vec::new());
        };
        if let Some(&o) = open.iter().find(|&&o| self.latest(o) < cyc) {
            let why: Vec<String> = open.iter().take(4).map(|&x| self.why(x, cyc)).collect();
            return Err(Fail {
                placed: self.placed(),
                msg: format!("op {o} missed its deadline {}; {why:?}", self.latest(o)),
                cause: self.cause(o, (self.earliest(o, true).unwrap_or(0), self.latest(o))),
                wishes: self.wishes(cyc),
            });
        }
        let rank = |o: usize| todo.iter().position(|&x| x == o).unwrap_or(0);
        let dl = self.deadlines();
        let waits = self.waiting(&open, cyc, &dl);
        let first = open
            .iter()
            .copied()
            .find(|o| !waits.contains(o))
            .unwrap_or(first);
        let lim = rank(first) + self.k.window;
        let tight = self.free_regs() < self.k.press;
        let mut c: Vec<(f64, usize)> = open
            .iter()
            .map(|&o| (o, rank(o), dl[o] - cyc))
            .filter(|&(o, r, slack)| r <= lim || slack <= self.k.reach || self.frees(o, cyc))
            .filter(|&(o, _, _)| !waits.contains(&o))
            .filter(|&(o, _, slack)| slack <= self.k.reach || self.room(o))
            .map(|(o, r, slack)| (self.prio(o, r, slack) + self.pressure(o, tight), o))
            .collect();
        c.sort_by(|a, b| a.0.total_cmp(&b.0).then(a.1.cmp(&b.1)));
        Ok(c.into_iter().map(|x| x.1).collect())
    }

    // TRLC-LINKS: REQ-TC-781
    /// The priority penalty of op `o` for the registers it leaves open when they are
    /// `tight`.
    fn pressure(&self, o: usize, tight: bool) -> f64 {
        if tight {
            1.0e4 * f64::from(self.growth(o))
        } else {
            0.0
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Priority (lower first): deadline urgency, stores (they end holds), then height,
    /// program position and noise.
    fn prio(&self, o: usize, rank: usize, slack: i32) -> f64 {
        let urgent = if slack <= 2 { -1.0e6 } else { 0.0 };
        let store = if self.is_store(o) { -1.0e5 } else { 0.0 };
        let h = self.height[o].max(self.hmax - slack.min(self.hmax));
        let pos = match self.k.chunk {
            0 => self.k.prog_w * rank as f64,
            n => {
                let c = rank / n;
                1.0e3 * (c as f64 + self.k.chunk_noise.get(c).copied().unwrap_or(0.0))
            }
        };
        urgent + store - f64::from(h) + pos + self.k.noise[o]
    }

    // TRLC-LINKS: REQ-TC-781
    /// Loaded values unread for `keep` cycles give up their register (a later use loads
    /// them again).
    fn retire_stale(&mut self, cyc: i32) {
        if self.k.single {
            return;
        }
        for v in 0..self.live.len() {
            if self.stale(v, cyc) {
                self.retire(v);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether value `v`'s live instance is a loaded one unread for `keep` cycles that may
    /// be loaded again.
    fn stale(&self, v: usize, cyc: i32) -> bool {
        let Some(vi) = self.live[v] else {
            return false;
        };
        let x = &self.vis[vi];
        let loaded = !x.computed && x.left != usize::MAX;
        let unread = self
            .regs
            .hold(x.reg, vi)
            .is_some_and(|h| h.e + self.k.keep < cyc);
        loaded && unread && self.reloadable(v)
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether value `v` may be loaded again: a load produces it, the PM bus has room when
    /// its load needs it, and no store overwrote its word first.
    fn reloadable(&self, v: usize) -> bool {
        self.cx.g.prod[v].is_some_and(|l| {
            let bus_ok = !self.pm_only(l) || self.pm_room();
            bus_ok && self.reload_safe(l, v) && self.spare_access(l)
        })
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether value `v` of load `l` may be dropped and loaded again: every store of the
    /// same iteration that overwrites its word is unplaced and comes after all of `v`'s
    /// unplaced uses.
    fn reload_safe(&self, l: usize, v: usize) -> bool {
        self.cx.outs[l].iter().all(|&e| {
            let e = self.cx.g.edges[e];
            if !self.overwrite(&e) {
                return true;
            }
            self.time[e.to].is_empty()
                && self.cx.g.uses[v]
                    .iter()
                    .all(|&(u, _)| !self.time[u].is_empty() || self.cx.precedes(u, e.to))
        })
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether edge `e` orders a store after a load of the same iteration.
    fn overwrite(&self, e: &Edge) -> bool {
        e.dist == 0 && !e.data && self.is_store(e.to)
    }

    // TRLC-LINKS: REQ-TC-781
    /// Registers holding no open value.
    pub(crate) fn free_regs(&self) -> u32 {
        (0..16u8)
            .filter(|&r| {
                self.regs.fixed >> r & 1 == 0 && self.regs.holds(r).iter().all(|h| !h.open)
            })
            .count() as u32
    }

    // TRLC-LINKS: REQ-TC-781
    /// How many more values `o` leaves open than it closes (operand loads count when their
    /// value has further uses).
    fn growth(&self, o: usize) -> i32 {
        let op = &self.cx.g.ops[o];
        let opens = op.dsts.iter().filter(|&&v| self.left[v] > 0).count() as i32;
        let mut closes = 0;
        let mut loads = 0;
        for &v in &op.srcs {
            match self.live[v] {
                Some(vi) if self.vis[vi].left == 1 => closes += 1,
                None if self.left[v] > 1 => loads += 1,
                _ => {}
            }
        }
        opens + loads - closes
    }

    // TRLC-LINKS: REQ-TC-781
    /// Deadlines of unplaced ops: their own [`Attempt::latest`], and through unplaced
    /// successors of the same iteration, the deadlines of those less the latency.
    fn deadlines(&self) -> Vec<i32> {
        let n = self.cx.g.ops.len();
        let mut d: Vec<i32> = (0..n).map(|o| self.latest(o)).collect();
        for k in (0..n).rev() {
            let succ = self.cx.outs[k]
                .iter()
                .map(|&e| self.cx.g.edges[e])
                .filter(|e| self.pending_succ(k, e));
            d[k] = succ.fold(d[k], |x, e| x.min(d[e.to] - e.lat));
        }
        d
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether edge `e` from `k` leads to an unplaced op of the same iteration whose
    /// deadline binds `k` (a load's own value use does not: it is placed on demand).
    fn pending_succ(&self, k: usize, e: &Edge) -> bool {
        let own_use = e.data && self.is_load(k);
        e.dist == 0 && self.time[e.to].is_empty() && !own_use
    }

    // TRLC-LINKS: REQ-TC-781
    /// The earliest time of `o` from its placed predecessors; `None` while a predecessor of
    /// the same iteration that is not one of its operand loads is unplaced.
    pub(crate) fn earliest(&self, o: usize, operand_loads: bool) -> Option<i32> {
        let base = if self.is_load(o) { -self.k.pre } else { 0 };
        self.cx.ins[o]
            .iter()
            .map(|&e| self.cx.g.edges[e])
            .filter(|e| !(e.data && self.is_load(e.from)))
            .try_fold(base, |t, e| {
                let times = &self.time[e.from];
                if times.is_empty() {
                    return self.may_wait(&e, o, operand_loads).then_some(t);
                }
                let at = |tp: i32| tp + e.lat - e.dist as i32 * self.ii;
                Some(times.iter().fold(t, |t, &tp| t.max(at(tp))))
            })
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether `o` may be placed before the source of edge `e` (unplaced): it belongs to a
    /// later iteration, or it is an operand load of `o` placed with it (`operand_loads`).
    fn may_wait(&self, e: &Edge, o: usize, operand_loads: bool) -> bool {
        let operand = operand_loads && self.cx.unit(e.from) == Unit::Mem;
        e.dist != 0 || (operand && self.feeds(e.from, o))
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether load `l` produces an operand of `o`.
    fn feeds(&self, l: usize, o: usize) -> bool {
        let g = &self.cx.g;
        matches!(g.ops[l].kind, Kind::Load { via: false, .. })
            && g.ops[l].dsts.iter().any(|v| g.ops[o].srcs.contains(v))
    }

    // TRLC-LINKS: REQ-TC-781
    /// The latest time of `o` allowed by its placed successors.
    pub(crate) fn latest(&self, o: usize) -> i32 {
        let own_uses = self.is_load(o);
        self.cx.outs[o]
            .iter()
            .map(|&e| self.cx.g.edges[e])
            .filter(|e| !(e.data && own_uses))
            .flat_map(|e| {
                self.time[e.to]
                    .iter()
                    .map(move |&ts| ts + e.dist as i32 * self.ii - e.lat)
            })
            .fold(self.hold_limit(o), i32::min)
    }

    // TRLC-LINKS: REQ-TC-781
    fn finish(self) -> Schedule {
        Schedule {
            ii: self.ii,
            rotation: self.k.rotation.min(self.ii),
            parts: self.parts,
            vis: self.vis,
            region_bus: self.region_bus,
            robust: self.k.robust,
            wide: false,
            chains: false,
            hot: Vec::new(),
            levels: false,
            swing: false,
        }
    }
}

// TRLC-LINKS: REQ-TC-781
/// Regions whose bus the description fixes.
fn initial_bus(cx: &Ctx) -> Vec<Option<Bus>> {
    use crate::desc::Bus as DBus;
    cx.d.regions
        .iter()
        .map(|r| match r.bus {
            DBus::Dm => Some(Bus::Dm),
            DBus::Pm => Some(Bus::Pm),
            DBus::Any => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-782
/// Diagnostics: one line per instruction, its parts as `kind[values]dsts<-srcs`.
pub fn dump(cx: &Ctx, s: &Schedule) {
    for t in 0..s.ii {
        let mut row: Vec<String> = Vec::new();
        for p in s.parts.iter().filter(|p| p.t.rem_euclid(s.ii) == t) {
            let op = &cx.g.ops[p.op];
            let names: Vec<&str> = op
                .dsts
                .iter()
                .chain(&op.srcs)
                .map(|v| cx.d.vals[*v].as_str())
                .collect();
            row.push(format!(
                "{:?}@{}[{}]{:?}<-{:?}",
                p.kind,
                p.t,
                names.join(","),
                p.dsts,
                p.srcs
            ));
        }
        eprintln!("{t:3}: {}", row.join("  "));
    }
}
