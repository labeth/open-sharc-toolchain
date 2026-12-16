// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Addressing of a scheduled kernel (docs/design/ksyn.md section 2, `layout`): every memory
//! access of the loop body goes through an index register that post-modifies to the address
//! of the next access of its chain.
//!
//! Accesses of one place (a block or a stream) on one bus are split into chains, in body
//! order; each step from one access of a chain to the next (and from its last access to its
//! first one in the next body) is a modify register value. The constant modify registers
//! (0, 1, -1) are free, five more per DAG may be loaded. Blocks and rings are circular buffers,
//! so steps count modulo their length. Broadcast loads use I1 (DM) or I9 (PM) only.
//!
//! An access alone in its instruction (no other access, register move or call), of a place
//! that does not move circularly, may instead ride on a chain of its place: `DM(imm, Ii)`
//! (type 4, no update), `imm` in -32..=31 from the chain's next post-modify access. Such
//! accesses cost no modify register; one that falls out of range joins the chain.
//!
//! With the robust rules, when that leaves the registers short, every access kind gets a
//! form that needs no modify register (REQ-TC-890): an access alone in its instruction
//! rides by offset (type 4, `-32..=31`, a data register, compute beside it; type 15, any
//! offset, any register, nothing beside it), on a chain of its place or, for a place that
//! does not move between iterations, on a *still* chain (an index register at a fixed word,
//! never post-modified). A data-register access alone among the accesses of its
//! instruction post-modifies by an immediate (type 4, `DM(Ii, imm)`, `-32..=31`, compute
//! beside it) instead of a modify register.
//!
//! The emitted loop runs prologue passes, the rotated body, and epilogue passes; an access
//! of stage `sigma` ([`crate::layout::stage_of`]) in pass `b` belongs to iteration
//! `b - sigma` (REQ-TC-841). A chain starts where the steady body would point it at its
//! first reader in the prologue (its first access or an access riding on it), so a chain
//! whose accesses run in order through the prologue needs no extra move.

mod steps;

use crate::desc::RegionKind;
use crate::ir::Kind;
use crate::layout::{body_pos, stage_of, Layout};
use crate::mrt::Bus;
use crate::prep::Ctx;
use crate::sched::{PartKind, Schedule};

/// Where a chain points.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// A block of the layout.
    Block(usize),
    /// A stream region (an argument pointer).
    Stream(usize),
}

/// One index register's walk over the accesses of one place.
#[derive(Clone, Debug)]
pub struct Chain {
    pub ireg: u8,
    pub place: Place,
    pub bus: Bus,
    /// Part indices, in body order.
    pub parts: Vec<usize>,
    /// Word offset (from the block, or from the stream's pointer) of the first access run.
    pub start: i64,
    /// Words per iteration the place moves (stream and ring step, 0 for other blocks).
    pub adv: i64,
    /// Circular length: the block's words (blocks), `None` for streams.
    pub len: Option<i64>,
    /// The word of its block the circular range starts at (0: the block's start; a level
    /// chain of chain-step addressing walks a part of its block, REQ-TC-910).
    pub base: i64,
}

/// The addressing of a kernel.
#[derive(Clone, Debug, Default)]
pub struct Addressing {
    pub chains: Vec<Chain>,
    /// Modify registers loaded by the kernel: (register, value).
    pub mloads: Vec<(u8, i64)>,
    /// (index register, modify register) of each memory part.
    pub ptr: Vec<Option<(u8, u8)>>,
    /// (index register, offset) of each memory part addressed `(imm, Ii)`.
    pub off: Vec<Option<(u8, i64)>>,
    /// (index register, step) of each memory part addressed `(Ii, imm)` (REQ-TC-890).
    pub post: Vec<Option<(u8, i64)>>,
    /// The word each access part addresses, from its place's start for its iteration.
    pub word: Vec<i64>,
}

/// One access as the chain builder sees it.
#[derive(Clone, Copy, Debug)]
struct Acc {
    part: usize,
    q: i32,
    /// The object accessed, and the access's op.
    obj: usize,
    op: usize,
    /// The access's stage (pass `b` runs it for iteration `b - sigma`).
    sigma: i64,
    off: i64,
    place: Place,
    bcast: bool,
    /// The access may be addressed `(imm, Ii)`.
    solo: bool,
    /// The offsets the access may take in the wide addressing (REQ-TC-890).
    reach: Reach,
    /// The access may post-modify by an immediate (type 4: a data register, no other
    /// access in its instruction).
    pimm: bool,
    /// A conditional store ([`crate::sched::Schedule::tf_store`]): by a type-4 offset
    /// only, on a chain of its place in reach or a still one (a conditional post-modify
    /// stalls the next use of its register, a type-15 offset has no condition).
    cond: bool,
}

/// The `(imm, Ii)` offsets an access may take, by its instruction's encodings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reach {
    /// None: the access needs a post-modify chain.
    No,
    /// Type 4: a data register, `-32..=31`, compute may share the instruction.
    Imm6,
    /// Type 15: nothing else in the instruction, a 32-bit offset.
    Any,
}

impl Reach {
    // TRLC-LINKS: REQ-TC-890
    fn admits(self, off: i64) -> bool {
        match self {
            Reach::No => false,
            Reach::Imm6 => OFFSETS.contains(&off),
            Reach::Any => i32::try_from(off).is_ok(),
        }
    }
}

/// The modify register a gather's index goes through (DAG1, not given to chains).
pub const GATHER_M: u8 = 4;

/// The type-4 offset range.
const OFFSETS: std::ops::RangeInclusive<i64> = -32..=31;

/// Modify-register state of one DAG.
#[derive(Clone, Debug)]
struct Mods {
    /// (value, register), the constants first.
    vals: Vec<(i64, u8)>,
    free: Vec<u8>,
}

impl Mods {
    // TRLC-LINKS: REQ-TC-781
    fn new(bus: Bus) -> Mods {
        let (base, k) = match bus {
            Bus::Dm => (0u8, 5u8),
            Bus::Pm => (8, 13),
        };
        Mods {
            vals: vec![(0, k), (1, k + 1), (-1, k + 2)],
            free: (base..base + 5).collect(),
        }
    }
    // TRLC-LINKS: REQ-TC-781
    fn has(&self, v: i64) -> bool {
        self.vals.iter().any(|x| x.0 == v)
    }
    // TRLC-LINKS: REQ-TC-781
    /// The register holding `v`, loading a free one if needed.
    fn get(&mut self, v: i64) -> Option<u8> {
        if let Some(x) = self.vals.iter().find(|x| x.0 == v) {
            return Some(x.1);
        }
        let r = self.free.first().copied()?;
        self.free.remove(0);
        self.vals.push((v, r));
        Some(r)
    }
}

// TRLC-LINKS: REQ-TC-781
/// The index registers a DAG may give chains: caller-saved ones first; I1 / I9 only to
/// broadcast loads.
fn i_pool(bus: Bus, bcast: bool) -> Vec<u8> {
    match (bus, bcast) {
        (Bus::Dm, true) => vec![1],
        (Bus::Pm, true) => vec![9],
        (Bus::Dm, false) => vec![4, 0, 2, 3, 5],
        (Bus::Pm, false) => vec![12, 13, 8, 10, 11, 14, 15],
    }
}

// TRLC-LINKS: REQ-TC-908
/// The index registers a DAG gives chains of accesses that do not broadcast.
pub fn chain_pool(bus: Bus) -> usize {
    i_pool(bus, false).len()
}

// TRLC-LINKS: REQ-TC-781
/// The memory accesses of the loop on `bus`, in body order.
fn accesses(cx: &Ctx, (s, l): (&Schedule, &Layout), bus: Bus) -> Result<Vec<Acc>, String> {
    let mut out = Vec::new();
    for (k, p) in s.parts.iter().enumerate() {
        if p.kind == PartKind::Mem(bus) {
            out.extend(access(cx, (s, l), (k, bus))?);
        }
    }
    out.sort_by_key(|a| (a.q, a.part));
    Ok(out)
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-902
/// The access of part `k` on `bus`, if its op is a load or a store.
fn access(
    cx: &Ctx,
    (s, l): (&Schedule, &Layout),
    (k, bus): (usize, Bus),
) -> Result<Option<Acc>, String> {
    let p = &s.parts[k];
    let kind = &cx.g.ops[p.op].kind;
    let (Kind::Load { obj, .. } | Kind::Store { obj, .. }) = *kind else {
        return Ok(None);
    };
    let (place, off) = place_of(cx, l, (obj, bus))?;
    let q = body_pos(p.t, s.ii, s.rotation);
    let fixed = fixed_place(cx, l, place);
    // a conditional lane store: its pair's first word by a type-4 offset (REQ-TC-902)
    let cond = s.tf_store(cx, k);
    let by_itself = alone(s, (k, q));
    let plain_solo = fixed && by_itself && plain_access(cx, p.op);
    Ok(Some(Acc {
        part: k,
        q,
        obj,
        op: p.op,
        sigma: stage_of(p.t, s.ii, s.rotation),
        off: off + cond_word(kind, cond),
        place,
        bcast: broadcast(kind),
        solo: cond || plain_solo,
        reach: access_reach(cx, s, (k, cond, fixed)),
        pimm: data_reg(kind) && by_itself,
        cond,
    }))
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-902
/// The word an access of kind `k` adds to its place's word: a conditional lane store
/// addresses its pair's first word, other accesses their lane's.
fn cond_word(k: &Kind, cond: bool) -> i64 {
    if cond {
        0
    } else {
        lane_word(k)
    }
}

// TRLC-LINKS: REQ-TC-781
/// Whether an access of kind `k` is a broadcast load by the broadcast index register (not
/// through a scratch DAG register).
fn broadcast(k: &Kind) -> bool {
    matches!(
        k,
        Kind::Load {
            bcast: true,
            via: false,
            ..
        }
    )
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-902
/// The immediate reach of access `k`: a conditional lane store's type-4 offset, a fixed
/// place's free fields, else none.
fn access_reach(cx: &Ctx, s: &Schedule, (k, cond, fixed): (usize, bool, bool)) -> Reach {
    match (cond, fixed) {
        (true, _) => Reach::Imm6,
        (false, true) => reach(cx, s, k),
        (false, false) => Reach::No,
    }
}

// TRLC-LINKS: REQ-TC-781
/// The place of object `obj` accessed on `bus` and its word there.
fn place_of(cx: &Ctx, l: &Layout, (obj, bus): (usize, Bus)) -> Result<(Place, i64), String> {
    let o = &cx.d.objs[obj];
    Ok(match cx.d.regions[o.region].kind {
        RegionKind::Stream { .. } => (Place::Stream(o.region), i64::from(o.at.unwrap_or(0))),
        _ => {
            let (b, w) = l.at(obj, bus).ok_or("an access without a place")?;
            (Place::Block(b), i64::from(w))
        }
    })
}

// TRLC-LINKS: REQ-TC-821
/// The word of its pair an access of kind `k` addresses: a lane store's lane, else 0.
fn lane_word(k: &Kind) -> i64 {
    match k {
        Kind::Store { lane: Some(l), .. } => i64::from(*l),
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-786
/// Whether op `op` is a load or a plain store (no lane exchange, no one-word patch, both
/// lanes).
fn plain_access(cx: &Ctx, op: usize) -> bool {
    matches!(
        cx.g.ops[op].kind,
        Kind::Load { .. }
            | Kind::Store {
                swap: false,
                junk_y: false,
                keep_x: false,
                lane: None,
                ..
            }
    )
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-786
/// Whether `place` holds its words at fixed addresses (no circular stream, no ring).
fn fixed_place(cx: &Ctx, l: &Layout, place: Place) -> bool {
    let region = match place {
        Place::Stream(r) => r,
        Place::Block(b) => l.blocks[b].region,
    };
    !matches!(
        cx.d.regions[region].kind,
        RegionKind::Stream { circ: true, .. } | RegionKind::Ring { .. }
    )
}

// TRLC-LINKS: REQ-TC-890
/// The offsets access part `k` may take (wide addressing) on a place that does not move
/// circularly: none beside another access, move or call; any alone in its instruction;
/// `-32..=31` beside compute when it transfers a data register (a lane store, a patch, a
/// lane-exchanged store or a load through a scratch register transfer another register).
fn reach(cx: &Ctx, s: &Schedule, k: usize) -> Reach {
    let q = body_pos(s.parts[k].t, s.ii, s.rotation);
    let bare = !s
        .parts
        .iter()
        .enumerate()
        .any(|(j, p)| j != k && body_pos(p.t, s.ii, s.rotation) == q);
    let dreg = data_reg(&cx.g.ops[s.parts[k].op].kind);
    match (alone(s, (k, q)), bare, dreg) {
        (false, ..) => Reach::No,
        (true, true, _) => Reach::Any,
        (true, false, true) => Reach::Imm6,
        (true, false, false) => Reach::No,
    }
}

// TRLC-LINKS: REQ-TC-890
/// Whether an access of kind `k` transfers a data register in every pass (no lane store,
/// patch, lane-exchanged store or load through a scratch register).
fn data_reg(k: &Kind) -> bool {
    matches!(
        k,
        Kind::Load { via: false, .. }
            | Kind::Store {
                swap: false,
                junk_y: false,
                lane: None,
                ..
            }
    )
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-786
/// Whether part `k` at body position `q` is the only access, move or call of its instruction.
pub(crate) fn alone(s: &Schedule, (k, q): (usize, i32)) -> bool {
    !s.parts.iter().enumerate().any(|(j, p)| {
        j != k
            && body_pos(p.t, s.ii, s.rotation) == q
            && matches!(p.kind, PartKind::Mem(_) | PartKind::Move | PartKind::Call)
    })
}

/// What an addressing miss of one bus counted: the index registers the places at
/// producer-given offsets held, and how many more registers the accesses of those places
/// and of the other places would have needed (the builder goes on past the first miss).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Shortfall {
    pub held: u32,
    pub offsets: u32,
    pub others: u32,
}

impl Shortfall {
    // TRLC-LINKS: REQ-TC-890, REQ-TC-899
    /// The miss as the emitter reports it (an "out of index registers" error).
    fn text(&self, bus: Bus) -> String {
        format!(
            "out of index registers on {bus:?}: {} short for places at producer-given offsets, \
             {} for others; {} held by places at producer-given offsets",
            self.offsets, self.others, self.held
        )
    }

    // TRLC-LINKS: REQ-TC-890, REQ-TC-899
    /// The counts of an emitter error written by [`Shortfall::text`]; `None` for any other.
    pub fn parse(e: &str) -> Option<Shortfall> {
        let rest = e.strip_prefix("out of index registers on ")?;
        let nums: Vec<u32> = rest
            .split(|c: char| !c.is_ascii_digit())
            .filter_map(|w| w.parse().ok())
            .collect();
        let [offsets, others, held] = nums[..] else {
            return None;
        };
        Some(Shortfall {
            held,
            offsets,
            others,
        })
    }

    // TRLC-LINKS: REQ-TC-890, REQ-TC-899
    /// Registers short in all.
    pub fn short(&self) -> u32 {
        self.offsets + self.others
    }
}

/// Index register numbers the builder gives chains past a miss (counted, never emitted).
const VIRTUAL: u8 = 100;

/// The chain builder of one DAG.
struct Builder<'a> {
    cx: &'a Ctx<'a>,
    l: &'a Layout,
    bus: Bus,
    /// Registers short so far ([`Shortfall`]: places at producer-given offsets, others).
    short: (u32, u32),
    mods: Mods,
    chains: Vec<Chain>,
    used_i: Vec<u8>,
    accs: Vec<Acc>,
    /// (part, chain) of the accesses addressed by offset.
    offs: Vec<(usize, usize)>,
    /// [`crate::sched::Knobs::robust`]: solo accesses latest first, starting chains of
    /// their own when out of range.
    robust: bool,
    /// Chain-step addressing of the places the engine lays out (REQ-TC-908).
    laid: Option<crate::laid::Laid>,
    /// Share index registers across hot/exact/level accesses of each laid block (REQ-TC-977).
    share_chains: bool,
    /// The wide addressing (REQ-TC-890): every access with a [`Reach`] rides by offset,
    /// on a still chain where its place does not move.
    wide: bool,
}

// TRLC-LINKS: REQ-TC-781
/// The addressing of the kernel `cx` scheduled as `s` with layout `l`; `Err` when the index
/// or modify registers run out.
pub fn addressing(cx: &Ctx, s: &Schedule, l: &Layout) -> Result<Addressing, String> {
    let mut a = Addressing {
        ptr: vec![None; s.parts.len()],
        off: vec![None; s.parts.len()],
        post: vec![None; s.parts.len()],
        word: vec![0; s.parts.len()],
        ..Addressing::default()
    };
    for bus in [Bus::Dm, Bus::Pm] {
        let accs = accesses(cx, (s, l), bus)?;
        for x in &accs {
            a.word[x.part] = x.off;
        }
        let gathers = gather_parts(cx, s, bus);
        let shape = Shape {
            bus,
            accs,
            gathers: &gathers,
            robust: s.robust,
            wide: false,
            chains: false,
            share_chains: false,
            hot: &s.hot,
            levels: s.levels,
        };
        a = bus_tries((cx, s, l), shape, &a)?;
    }
    Ok(a)
}

/// What one addressing try of a bus works on.
#[derive(Clone)]
struct Shape<'g> {
    bus: Bus,
    accs: Vec<Acc>,
    /// The gathers' parts and objects ([`gather_parts`]).
    gathers: &'g [(usize, usize)],
    /// [`Builder::robust`].
    robust: bool,
    /// [`Builder::wide`].
    wide: bool,
    /// [`Builder::laid`].
    chains: bool,
    /// [`Builder::share_chains`].
    share_chains: bool,
    /// The objects the classification keeps hot (`Schedule::hot`).
    hot: &'g [usize],
    /// Level chains (`Schedule::levels`).
    levels: bool,
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-786, REQ-TC-890
/// The addressing of one bus added to `a` by the first try that succeeds: offsets where
/// in range, then every access chained, then (robust rules) the wide forms; a schedule of
/// the constructive core tries the wide forms first, with chain-step addressing
/// (REQ-TC-908) the chain-step construction before them.
fn bus_tries(
    (cx, s, l): (&Ctx, &Schedule, &Layout),
    shape: Shape,
    a: &Addressing,
) -> Result<Addressing, String> {
    let wide = Shape {
        robust: true,
        wide: true,
        ..shape.clone()
    };
    let chained = Shape {
        accs: shape
            .accs
            .iter()
            .map(|x| Acc { solo: x.cond, ..*x })
            .collect(),
        ..shape.clone()
    };
    let steps = s.chains.then(|| Shape {
        chains: true,
        ..wide.clone()
    });
    let shared_steps = (s.chains && s.swing).then(|| Shape {
        chains: true,
        share_chains: true,
        ..wide.clone()
    });
    let first = s.wide.then(|| wide.clone());
    let last = (s.robust && !s.wide).then_some(wide);
    let tries = (steps.into_iter().chain(shared_steps).chain(first))
        .chain([shape, chained])
        .chain(last);
    let mut miss = String::new();
    for t in tries {
        let mut with = a.clone();
        match bus_addressing((cx, l), t, &mut with) {
            Ok(()) => return Ok(with),
            Err(e) => miss = fewer_short(miss, e),
        }
    }
    Err(miss)
}

// TRLC-LINKS: REQ-TC-890, REQ-TC-899
/// Of two tries' misses, the one with the fewest index registers short (a register count
/// before any other miss); else the later.
fn fewer_short(a: String, b: String) -> String {
    match (Shortfall::parse(&a), Shortfall::parse(&b)) {
        (Some(x), Some(y)) if x.short() <= y.short() => a,
        (Some(_), None) => a,
        _ => b,
    }
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-786, REQ-TC-890
/// Address the accesses of `shape` into `out`.
fn bus_addressing(
    (cx, l): (&Ctx, &Layout),
    shape: Shape,
    out: &mut Addressing,
) -> Result<(), String> {
    let mut b = Builder {
        cx,
        l,
        bus: shape.bus,
        mods: Mods::new(shape.bus),
        chains: Vec::new(),
        used_i: Vec::new(),
        accs: shape.accs,
        offs: Vec::new(),
        robust: shape.robust,
        wide: shape.wide,
        laid: (shape.chains).then(|| crate::laid::Laid::with_levels(cx, (shape.hot, shape.levels))),
        share_chains: shape.share_chains,
        short: (0, 0),
    };
    if !shape.gathers.is_empty() {
        b.mods.free.retain(|&m| m != GATHER_M);
    }
    b.build()?;
    b.gather_chains(shape.gathers, out)?;
    if b.short != (0, 0) {
        return Err(b.shortfall().text(b.bus));
    }
    b.finish(out)
}

// TRLC-LINKS: REQ-TC-819, REQ-TC-850
/// The gathers' load (scatters' store) parts on `bus`: (part, object).
fn gather_parts(cx: &Ctx, s: &Schedule, bus: Bus) -> Vec<(usize, usize)> {
    s.parts
        .iter()
        .enumerate()
        .filter(|(_, p)| p.kind == PartKind::Mem(bus))
        .filter_map(|(k, p)| match cx.g.ops[p.op].kind {
            Kind::Gather { obj, .. } => Some((k, obj)),
            _ => None,
        })
        .collect()
}

impl Builder<'_> {
    // TRLC-LINKS: REQ-TC-781
    /// The per-iteration move and circular length of a place.
    fn shape(&self, p: Place) -> (i64, Option<i64>) {
        let d = self.cx.d;
        match p {
            Place::Stream(r) => match d.regions[r].kind {
                RegionKind::Stream { step, .. } => (i64::from(step), None),
                _ => (0, None),
            },
            Place::Block(b) => {
                let blk = &self.l.blocks[b];
                let adv = match d.regions[blk.region].kind {
                    RegionKind::Ring { step, .. } => i64::from(step),
                    _ => 0,
                };
                (adv, Some(i64::from(blk.words)))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// The step from access `a` to access `b` of the same body (`next`: of the next body),
    /// as the modify value nearest a loaded one.
    fn step(&self, a: &Acc, b: &Acc, next: bool) -> i64 {
        self.step_in(self.shape(a.place), (a, b, next))
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-908
    /// [`Builder::step`] on a chain that moves `adv` words per iteration, circular over
    /// `len` words.
    fn step_in(&self, (adv, len): (i64, Option<i64>), (a, b, next): (&Acc, &Acc, bool)) -> i64 {
        let jb = i64::from(next);
        let raw = (jb - b.sigma + a.sigma) * adv + b.off - a.off;
        match len {
            Some(l) if l > 0 => {
                let lo = raw.rem_euclid(l);
                let hi = lo - l;
                if self.mods.has(hi) && !self.mods.has(lo) {
                    hi
                } else if self.mods.has(lo) || lo <= -hi {
                    lo
                } else {
                    hi
                }
            }
            _ => raw,
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Add every access to a chain: first those that need a post-modify, then the solo
    /// ones by offset where in range.
    fn build(&mut self) -> Result<(), String> {
        let wide = self.wide;
        self.laid_chains()?;
        let rest = self.accs.iter().filter(|a| !self.laid_place(a.place));
        let (mut solo, chained): (Vec<Acc>, Vec<Acc>) =
            rest.partition(|a| if wide { a.reach != Reach::No } else { a.solo });
        chained.iter().try_for_each(|a| self.chain_up(a))?;
        if self.robust {
            solo.sort_by_key(|a| std::cmp::Reverse((a.q, a.part)));
        }
        solo.iter().try_for_each(|a| self.ride(a))?;
        self.settle_offsets();
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-786
    /// Solo access `a` rides on a chain of its place in range; else it starts a chain of
    /// its own while an index register and its step's modify register are left (solo
    /// accesses come latest first, so the earlier ones of the body ride on it before it
    /// moves), else it rides on the place's first chain (settled into it if out of range).
    fn ride(&mut self, a: &Acc) -> Result<(), String> {
        let group: Vec<usize> = (0..self.chains.len())
            .filter(|c| self.chains[*c].place == a.place && self.chains[*c].ireg_bcast() == a.bcast)
            .collect();
        let in_range = group
            .iter()
            .copied()
            .find(|c| self.admits(a, self.offset(a, *c)));
        let in_range = in_range.or_else(|| self.still(a));
        let fallback = group
            .first()
            .copied()
            .filter(|_| !self.may_own(a) && !a.cond);
        match in_range.or(fallback) {
            Some(c) => self.offs.push((a.part, c)),
            None if a.cond => return Err("a conditional store without a still chain".into()),
            None => self.new_chain(a)?,
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-890
    /// Whether access `a` may ride at offset `off`: the type-4 range, or (wide) its reach.
    fn admits(&self, a: &Acc, off: i64) -> bool {
        if self.wide {
            a.reach.admits(off)
        } else {
            OFFSETS.contains(&off)
        }
    }

    // TRLC-LINKS: REQ-TC-890
    /// Wide addressing: a still chain at access `a`'s word, for a place that does not move
    /// between iterations, while an index register is left.
    fn still(&mut self, a: &Acc) -> Option<usize> {
        if !(self.wide || a.cond) || self.shape(a.place).0 != 0 {
            return None;
        }
        // a conditional store has no other form: past the registers it counts as short
        let ireg = match self.free_i(a.bcast) {
            Some(r) => {
                self.used_i.push(r);
                r
            }
            None if a.cond => self.take_i(a.bcast, a.place),
            None => return None,
        };
        let (_, len) = self.shape(a.place);
        let start = self.window_at(a);
        self.chains.push(Chain {
            ireg,
            place: a.place,
            bus: self.bus,
            parts: Vec::new(),
            start,
            adv: 0,
            len,
            base: 0,
        });
        Some(self.chains.len() - 1)
    }

    // TRLC-LINKS: REQ-TC-901
    /// Where a still chain for access `a` points: for a type-4 access (`-32..=31`), into the
    /// window of 64 words that holds its word in the least cover of its place's type-4
    /// words (the windows from the lowest word up, each starting at the lowest word left),
    /// placed so that every word of the window is in reach; else at its own word. The exact
    /// times count one index register per such window (`ims::exact`).
    fn window_at(&self, a: &Acc) -> i64 {
        if a.reach != Reach::Imm6 {
            return a.off;
        }
        let mut words: Vec<i64> = (self.accs.iter())
            .filter(|x| x.place == a.place && x.bcast == a.bcast && x.reach == Reach::Imm6)
            .map(|x| x.off)
            .collect();
        words.sort_unstable();
        words.dedup();
        let (lo, hi) = (*OFFSETS.start(), *OFFSETS.end());
        let mut k = 0;
        while k < words.len() {
            let first = words[k];
            let inside = words[k..]
                .iter()
                .take_while(|&&w| w - first <= hi - lo)
                .count();
            let last = words[k + inside - 1];
            if (first..=last).contains(&a.off) {
                return (first - lo).min(last - hi).max(first);
            }
            k += inside;
        }
        a.off
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-840
    /// Whether solo access `a` may start a chain of its own (robust rules): an index
    /// register is free and its step to the next iteration has a modify register.
    fn may_own(&self, a: &Acc) -> bool {
        let st = self.step(a, a, true);
        let m_ok = self.mods.has(st) || !self.mods.free.is_empty();
        self.robust && m_ok && self.free_i(a.bcast).is_some()
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-786
    /// Move each offset access that falls out of range into its chain until all fit.
    fn settle_offsets(&mut self) {
        while let Some(k) = self
            .offs
            .iter()
            .position(|&(p, c)| !self.admits(self.acc(p), self.offset(self.acc(p), c)))
        {
            let (p, c) = self.offs.remove(k);
            let key = |x: &Acc| (x.q, x.part);
            let at = key(self.acc(p));
            let parts = &self.chains[c].parts;
            let pos = parts
                .iter()
                .position(|&x| key(self.acc(x)) > at)
                .unwrap_or(parts.len());
            self.chains[c].parts.insert(pos, p);
        }
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-786
    /// The offset of access `a` from chain `c`'s index register at `a`: the address of the
    /// chain's next post-modify access (in this body, else the first one in the next).
    fn offset(&self, a: &Acc, c: usize) -> i64 {
        let key = (a.q, a.part);
        let parts = &self.chains[c].parts;
        if parts.is_empty() {
            return a.off - self.chains[c].start;
        }
        let next = parts
            .iter()
            .map(|&p| self.acc(p))
            .find(|b| (b.q, b.part) > key);
        let (b, wrap) = next.map_or((self.acc(parts[0]), 1), |b| (b, 0));
        let (adv, _) = self.shape(a.place);
        a.off - b.off - (wrap - b.sigma + a.sigma) * adv
    }

    // TRLC-LINKS: REQ-TC-781
    /// Add access `a` to the chain it extends at the least cost, or to a new one.
    fn chain_up(&mut self, a: &Acc) -> Result<(), String> {
        match self.best_chain(a) {
            Some(c) => {
                let last = self.last(c);
                let st = self.step(&last, a, false);
                if !self.by_imm(&last, st) {
                    self.mods.get(st).ok_or("out of modify registers")?;
                }
                self.chains[c].parts.push(a.part);
            }
            None => self.new_chain(a)?,
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-890
    /// Wide addressing: whether access `a` may post-modify by `step` as an immediate.
    fn by_imm(&self, a: &Acc, step: i64) -> bool {
        self.wide && a.pimm && OFFSETS.contains(&step)
    }

    // TRLC-LINKS: REQ-TC-781
    /// The last access of chain `c`.
    fn last(&self, c: usize) -> Acc {
        *self.acc(*self.chains[c].parts.last().expect("chains are never empty"))
    }

    // TRLC-LINKS: REQ-TC-781
    /// The access of part `p`.
    fn acc(&self, p: usize) -> &Acc {
        self.accs
            .iter()
            .find(|a| a.part == p)
            .expect("the part is an access")
    }

    // TRLC-LINKS: REQ-TC-781
    /// The chain `a` extends at the least cost: a loaded step, else a new modify value
    /// while registers remain; `None`: start a new chain.
    fn best_chain(&self, a: &Acc) -> Option<usize> {
        let same =
            |c: &Chain| c.place == a.place && c.ireg_bcast() == a.bcast && !c.parts.is_empty();
        let best = (0..self.chains.len())
            .filter(|k| same(&self.chains[*k]))
            .filter_map(|k| Some((self.chain_cost(k, a)?, k)))
            .min_by_key(|b| b.0);
        let fresh = self.free_i(a.bcast).is_some();
        match best {
            Some((1, _)) if fresh && self.mods.free.len() < 3 => None,
            b => b.map(|b| b.1),
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// The cost of extending chain `k` with `a`: 0 with a loaded step, 1 with a new modify
    /// value; `None` when no modify register is left for it.
    fn chain_cost(&self, k: usize, a: &Acc) -> Option<i32> {
        let last = self.last(k);
        let st = self.step(&last, a, false);
        match (
            self.mods.has(st) || self.by_imm(&last, st),
            self.mods.free.is_empty(),
        ) {
            (true, _) => Some(0),
            (false, false) => Some(1),
            (false, true) => None,
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// A free index register for a chain (broadcast or not).
    fn free_i(&self, bcast: bool) -> Option<u8> {
        i_pool(self.bus, bcast)
            .into_iter()
            .find(|r| !self.used_i.contains(r))
    }

    // TRLC-LINKS: REQ-TC-890, REQ-TC-899
    /// Whether `place` is at producer-given offsets (not a table, record or scratch block,
    /// whose words the engine lays out).
    fn producer_offsets(&self, place: Place) -> bool {
        let region = match place {
            Place::Stream(r) => r,
            Place::Block(b) => self.l.blocks[b].region,
        };
        !matches!(
            self.cx.d.regions[region].kind,
            RegionKind::Table | RegionKind::Record | RegionKind::Scratch
        )
    }

    // TRLC-LINKS: REQ-TC-890, REQ-TC-899
    /// A free index register for a chain of `place`; past the last one a counted register
    /// that is never emitted ([`Shortfall`]), so the miss reports all that is short.
    fn take_i(&mut self, bcast: bool, place: Place) -> u8 {
        if let Some(r) = self.free_i(bcast) {
            self.used_i.push(r);
            return r;
        }
        if self.producer_offsets(place) {
            self.short.0 += 1;
        } else {
            self.short.1 += 1;
        }
        let n = (self.short.0 + self.short.1).min(100) as u8;
        match bcast {
            true => i_pool(self.bus, true)[0],
            false => VIRTUAL + n,
        }
    }

    // TRLC-LINKS: REQ-TC-890, REQ-TC-899
    /// The registers short, and those the places at producer-given offsets hold.
    fn shortfall(&self) -> Shortfall {
        let held = self
            .chains
            .iter()
            .filter(|c| c.ireg < VIRTUAL && !c.ireg_bcast() && self.producer_offsets(c.place))
            .count() as u32;
        Shortfall {
            held,
            offsets: self.short.0,
            others: self.short.1,
        }
    }

    // TRLC-LINKS: REQ-TC-781
    fn new_chain(&mut self, a: &Acc) -> Result<(), String> {
        let ireg = self.take_i(a.bcast, a.place);
        let (adv, len) = self.shape(a.place);
        self.chains.push(Chain {
            ireg,
            place: a.place,
            bus: self.bus,
            parts: vec![a.part],
            start: 0,
            adv,
            len,
            base: 0,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-819, REQ-TC-850
    /// An index register at word `K` of each gathered (scattered) region (a chain without
    /// accesses, set at entry and never moved; a ring's from its block's base), and each
    /// gather's (index, modify) registers.
    fn gather_chains(
        &mut self,
        gathers: &[(usize, usize)],
        out: &mut Addressing,
    ) -> Result<(), String> {
        for &(part, obj) in gathers {
            let o = &self.cx.d.objs[obj];
            let ring = self.l.blocks.iter().position(|b| b.region == o.region);
            let place = match self.cx.d.regions[o.region].kind {
                RegionKind::Ring { .. } => Place::Block(ring.ok_or("a ring without a block")?),
                _ => Place::Stream(o.region),
            };
            let start = i64::from(o.at.unwrap_or(0));
            let have = self.chains.iter().find(|c| c.gathers_at(place, start));
            let ireg = match have {
                Some(c) => c.ireg,
                None => {
                    let ireg = self.take_i(false, place);
                    self.chains.push(Chain {
                        ireg,
                        place,
                        bus: self.bus,
                        parts: Vec::new(),
                        start,
                        adv: 0,
                        len: None,
                        base: 0,
                    });
                    ireg
                }
            };
            out.ptr[part] = Some((ireg, GATHER_M));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-781
    /// Close chain `c`: each access's step to the next (the last's back to the first), and
    /// the chain's start at its first access run.
    fn close(&mut self, c: usize, out: &mut Addressing) -> Result<(), String> {
        if self.chains[c].parts.is_empty() {
            return Ok(());
        }
        let accs: Vec<Acc> = self.chains[c].parts.iter().map(|p| *self.acc(*p)).collect();
        let (ireg, adv, len) = (self.chains[c].ireg, self.chains[c].adv, self.chains[c].len);
        for (k, a) in accs.iter().enumerate() {
            let (b, next) = accs.get(k + 1).map_or((&accs[0], true), |b| (b, false));
            let st = self.step_in((adv, len), (a, b, next));
            if self.by_imm(a, st) && !self.mods.has(st) {
                out.post[a.part] = Some((ireg, st));
                continue;
            }
            let m = self.mods.get(st).ok_or("out of modify registers")?;
            out.ptr[a.part] = Some((ireg, m));
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-841
    /// Where chain `c` points before body position `q` of pass `b` when every pass runs
    /// whole: its next access (from `q` on, else the first of pass `b + 1`), as a word
    /// address from its place's start for iteration 0.
    fn view(&self, c: usize, b: i64, q: i32) -> i64 {
        let parts = &self.chains[c].parts;
        let next = parts.iter().map(|&p| self.acc(p)).find(|a| a.q >= q);
        let (a, pass) = next.map_or((self.acc(parts[0]), b + 1), |a| (a, b));
        (pass - a.sigma) * self.chains[c].adv + a.off
    }

    // TRLC-LINKS: REQ-TC-841, REQ-TC-910
    /// Chain `c`'s start: where the steady body points it at its first reader in the
    /// prologue (an access of its own or one riding on it, least stage, then body order),
    /// within a block's length.
    fn start(&self, c: usize) -> i64 {
        let riders = self.offs.iter().filter(|o| o.1 == c).map(|o| o.0);
        let first = self.chains[c]
            .parts
            .iter()
            .copied()
            .chain(riders)
            .map(|p| self.acc(p))
            .min_by_key(|a| (a.sigma, a.q, a.part));
        let at = first.map_or(0, |a| self.view(c, a.sigma, a.q));
        let base = self.chains[c].base;
        self.chains[c]
            .len
            .map_or(at, |n| base + (at - base).rem_euclid(n.max(1)))
    }

    // TRLC-LINKS: REQ-TC-781
    /// Close every chain (its step back to its first access, its first access run) and
    /// record the registers.
    fn finish(mut self, out: &mut Addressing) -> Result<(), String> {
        for c in 0..self.chains.len() {
            self.close(c, out)?;
        }
        for c in 0..self.chains.len() {
            if !self.chains[c].parts.is_empty() {
                self.chains[c].start = self.start(c);
            }
        }
        for &(p, c) in &self.offs {
            out.off[p] = Some((self.chains[c].ireg, self.offset(self.acc(p), c)));
        }
        let consts = [5u8, 6, 7, 13, 14, 15];
        out.mloads.extend(
            self.mods
                .vals
                .iter()
                .filter(|v| !consts.contains(&v.1))
                .map(|v| (v.1, v.0)),
        );
        out.chains.extend(self.chains);
        Ok(())
    }
}

impl Chain {
    // TRLC-LINKS: REQ-TC-819, REQ-TC-890
    /// Whether a gather at word `start` of `place` may go through this chain: it never
    /// moves, points there and does not broadcast.
    fn gathers_at(&self, place: Place, start: i64) -> bool {
        let still = self.parts.is_empty() && !self.ireg_bcast();
        still && self.place == place && self.start == start
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether the chain is a broadcast one (I1 or I9).
    fn ireg_bcast(&self) -> bool {
        matches!(self.ireg, 1 | 9)
    }
}
