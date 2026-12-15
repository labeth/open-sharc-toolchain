// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The data layout of a scheduled kernel (docs/design/ksyn.md section 2, `layout`): the
//! memory blocks of its regions and the word of every object.
//!
//! A table gets one block per bus its loads use (DM blocks go to `.data`, PM blocks to
//! `.pmdata`), with its objects in the order the loop body reads them, so one pointer walks
//! each block with a constant step. A record gets one block on its bus, its objects in order
//! of first access. Fixed regions and rings keep the producer's offsets. Streams have no block:
//! the kernel's arguments point at them. Objects the loop never touches (used by the run-once
//! statements only) follow the others in the DM block.

use crate::desc::{Desc, RegionKind, Stmt};
use crate::ir::Kind;
use crate::mrt::Bus;
use crate::prep::Ctx;
use crate::sched::{PartKind, Schedule};

/// One block of memory the kernel owns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    /// Assembly symbol (the C name is the symbol without its leading underscore).
    pub sym: String,
    pub bus: Bus,
    pub words: u32,
    /// The region it holds.
    pub region: usize,
}

/// Where every object lives.
#[derive(Clone, Debug, Default)]
pub struct Layout {
    pub blocks: Vec<Block>,
    /// (block, word) of each object, per bus (`[dm, pm]`), where it has a copy.
    pub place: Vec<[Option<(usize, u32)>; 2]>,
}

// TRLC-LINKS: REQ-TC-781
/// The index of a bus in [`Layout::place`].
pub fn bus_ix(b: Bus) -> usize {
    match b {
        Bus::Dm => 0,
        Bus::Pm => 1,
    }
}

// TRLC-LINKS: REQ-TC-781
/// The body position of time `t` in a loop of `ii` instructions rotated by `rot`.
pub fn body_pos(t: i32, ii: i32, rot: i32) -> i32 {
    (t - rot).rem_euclid(ii)
}

// TRLC-LINKS: REQ-TC-841
/// The stage of time `t` in a loop of `ii` instructions rotated by `rot`: the pass of the
/// loop it runs in, relative to the pass where its iteration's rotation point is (-1: the
/// pass before, 1: the pass after).
pub fn stage_of(t: i32, ii: i32, rot: i32) -> i64 {
    i64::from((t - rot).div_euclid(ii))
}

/// The memory accesses of a schedule: (body position, object, bus), in body order.
type Accesses = Vec<(i32, usize, Bus)>;

// TRLC-LINKS: REQ-TC-781
/// The loop body's memory accesses in body order.
fn accesses(cx: &Ctx, s: &Schedule) -> Accesses {
    let mut a: Accesses = s
        .parts
        .iter()
        .filter_map(|p| {
            let PartKind::Mem(bus) = p.kind else {
                return None;
            };
            let (Kind::Load { obj, .. } | Kind::Store { obj, .. }) = cx.g.ops[p.op].kind else {
                return None;
            };
            Some((body_pos(p.t, s.ii, s.rotation), obj, bus))
        })
        .collect();
    a.sort();
    a
}

// TRLC-LINKS: REQ-TC-781
/// The layout of the kernel `cx` scheduled as `s`.
pub fn layout(cx: &Ctx, s: &Schedule) -> Layout {
    let d = cx.d;
    let mut b = Builder {
        d,
        acc: accesses(cx, s),
        chained: s.chains.then(|| {
            let laid = crate::laid::Laid::with_levels(cx, (&s.hot, s.levels));
            let c = centres(cx, s, &laid);
            (laid, c)
        }),
        l: Layout {
            blocks: Vec::new(),
            place: vec![[None, None]; d.objs.len()],
        },
    };
    for (r, reg) in d.regions.iter().enumerate() {
        match reg.kind {
            RegionKind::Stream { .. } => {}
            RegionKind::Table => b.table(r),
            RegionKind::Record | RegionKind::Scratch => b.ordered(r, region_bus(s, r)),
            RegionKind::Fixed | RegionKind::Ring { .. } => b.fixed(r, region_bus(s, r)),
        }
    }
    b.l
}

/// A layout being built: the description, the loop's accesses, the blocks so far.
struct Builder<'d> {
    d: &'d Desc,
    acc: Accesses,
    /// Chain-step addressing (REQ-TC-908): the objects' classification and the broadcast
    /// load's object that shares its instruction, per region and bus.
    chained: Option<(crate::laid::Laid, Centres)>,
    l: Layout,
}

/// Per (region, bus) the object of a broadcast load that shares its instruction.
type Centres = Vec<((usize, Bus), usize)>;

// TRLC-LINKS: REQ-TC-908, REQ-TC-910
/// The objects of the broadcast loads of places the engine lays out that share their
/// instruction with another access (the first per region and bus): the broadcast index
/// register points at its word, so the layout puts it where that register reaches the
/// block's hot words.
fn centres(cx: &Ctx, s: &Schedule, laid: &crate::laid::Laid) -> Centres {
    let mut out: Centres = Vec::new();
    for (k, p) in s.parts.iter().enumerate() {
        let PartKind::Mem(bus) = p.kind else {
            continue;
        };
        let Kind::Load {
            obj,
            bcast: true,
            via: false,
        } = cx.g.ops[p.op].kind
        else {
            continue;
        };
        let r = cx.d.objs[obj].region;
        let q = body_pos(p.t, s.ii, s.rotation);
        let shared = !crate::addr::alone(s, (k, q));
        let hot = crate::laid::laid(cx, r) && !laid.level[obj];
        if shared && hot && !out.iter().any(|x| x.0 == (r, bus)) {
            out.push(((r, bus), obj));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-781
/// The bus of a region's block: the schedule's choice, DM when the loop never accesses it.
fn region_bus(s: &Schedule, r: usize) -> Bus {
    s.region_bus.get(r).copied().flatten().unwrap_or(Bus::Dm)
}

// TRLC-LINKS: REQ-TC-781
/// The words one object takes (a lane pair, or one word in SISD).
fn obj_words(d: &Desc) -> u32 {
    u32::from(d.lanes.max(1))
}

impl Builder<'_> {
    // TRLC-LINKS: REQ-TC-781
    /// A new block for region `r` on `bus`; its index.
    fn block(&mut self, r: usize, bus: Bus, suffix: &str) -> usize {
        let d = self.d;
        self.l.blocks.push(Block {
            sym: format!("_{}_{}{suffix}", d.name, d.regions[r].name),
            bus,
            words: 0,
            region: r,
        });
        self.l.blocks.len() - 1
    }

    // TRLC-LINKS: REQ-TC-781
    /// Append object `o` to block `b` (on its bus).
    fn append(&mut self, b: usize, o: usize) {
        let blk = &mut self.l.blocks[b];
        self.l.place[o][bus_ix(blk.bus)] = Some((b, blk.words));
        blk.words += obj_words(self.d);
    }

    // TRLC-LINKS: REQ-TC-781
    /// Lays out table region `r`'s block on `bus`, optionally appending unaccessed objects.
    fn table_bus(&mut self, r: usize, bus: Bus, include_unused: bool) {
        let objs = first_seen(
            self.acc.iter().filter(|a| a.2 == bus).map(|a| a.1),
            self.d,
            r,
        );
        let unused = if include_unused {
            self.unplaced(r)
        } else {
            Vec::new()
        };
        if objs.is_empty() && unused.is_empty() {
            return;
        }
        let objs = self.chain_order(objs, (r, bus));
        let suffix = if bus == Bus::Dm { "_dm" } else { "_pm" };
        let b = self.block(r, bus, suffix);
        for o in objs.into_iter().chain(unused) {
            self.append(b, o);
        }
    }

    // TRLC-LINKS: REQ-TC-939
    /// Places any unaccessed objects of tracked table region `r` into a separate DM `_meta`
    /// block so they do not alter the circular length of the accessed DM table block.
    fn table_meta(&mut self, r: usize) {
        let unused = self.unplaced(r);
        if unused.is_empty() {
            return;
        }
        let b = self.block(r, Bus::Dm, "_meta");
        for o in unused {
            self.append(b, o);
        }
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-939
    /// A table: one block per bus its loads use, objects in body order; objects without a
    /// loop load go to the DM block (or to their own DM block when the guard tracks elapsed
    /// or budget, so unaccessed carried words do not change the DM table's circular length).
    fn table(&mut self, r: usize) {
        let split = self.d.track() != crate::desc::Track::None;
        self.table_bus(r, Bus::Dm, !split);
        self.table_bus(r, Bus::Pm, false);
        if split {
            self.table_meta(r);
        }
    }

    // TRLC-LINKS: REQ-TC-781
    /// Objects of region `r` the loop never accesses and not yet placed.
    fn unplaced(&self, r: usize) -> Vec<usize> {
        (0..self.d.objs.len())
            .filter(|&o| self.d.objs[o].region == r && self.l.place[o] == [None, None])
            .filter(|o| !self.acc.iter().any(|a| a.1 == *o))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-781
    /// A record: one block on `bus`, objects in order of first access, then the others.
    fn ordered(&mut self, r: usize, bus: Bus) {
        let d = self.d;
        let seen = first_seen(self.acc.iter().map(|a| a.1), d, r);
        let mut objs = self.chain_order(seen, (r, bus));
        let rest: Vec<usize> = (0..d.objs.len())
            .filter(|o| d.objs[*o].region == r && !objs.contains(o))
            .collect();
        objs.extend(rest);
        let b = self.block(r, bus, "");
        for o in objs {
            self.append(b, o);
        }
    }

    // TRLC-LINKS: REQ-TC-908, REQ-TC-910
    /// The accessed objects `objs` of region `r` on `bus` (in body order of first access) in
    /// block order: with chain-step addressing the main objects first, then those on level
    /// chains in their order (REQ-TC-910), then the hot ones ([`crate::laid`]); else as they
    /// are.
    fn chain_order(&self, objs: Vec<usize>, (r, bus): (usize, Bus)) -> Vec<usize> {
        let Some((laid, centres)) = &self.chained else {
            return objs;
        };
        let (main, hot): (Vec<usize>, Vec<usize>) = objs.into_iter().partition(|&o| laid.main[o]);
        let hot: Vec<usize> = hot.into_iter().filter(|&o| !laid.level[o]).collect();
        let centre = centres.iter().find(|x| x.0 == (r, bus)).map(|x| x.1);
        let level = laid.order[r].iter().copied();
        main.into_iter()
            .chain(level)
            .chain(crate::laid::hot_order(hot, centre, laid.w))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-781
    /// A fixed region or ring: one block on `bus`, objects at their offsets.
    fn fixed(&mut self, r: usize, bus: Bus) {
        let d = self.d;
        let b = self.block(r, bus, "");
        let ow = obj_words(d);
        let mut words = match d.regions[r].kind {
            RegionKind::Ring { len, .. } => len,
            _ => 0,
        };
        for (o, obj) in d.objs.iter().enumerate().filter(|(_, x)| x.region == r) {
            let at = obj.at.unwrap_or(0);
            self.l.place[o][bus_ix(bus)] = Some((b, at));
            words = words.max(at + ow);
        }
        self.l.blocks[b].words = words;
    }
}

impl Layout {
    // TRLC-LINKS: REQ-TC-781
    /// The (block, word) of object `o` on `bus`.
    pub fn at(&self, o: usize, bus: Bus) -> Option<(usize, u32)> {
        self.place[o][bus_ix(bus)]
    }

    // TRLC-LINKS: REQ-TC-781
    /// Any copy of object `o` (DM first): its bus, block and word.
    pub fn any(&self, o: usize) -> Option<(Bus, usize, u32)> {
        [Bus::Dm, Bus::Pm]
            .into_iter()
            .find_map(|b| self.at(o, b).map(|(k, w)| (b, k, w)))
    }

    // TRLC-LINKS: REQ-TC-781
    /// The assembly operand of object `o`'s word `lane` (absolute address).
    pub fn operand(&self, o: usize, lane: u32) -> Option<(Bus, String)> {
        let (bus, b, w) = self.any(o)?;
        Some((bus, format!("{} + {}", self.blocks[b].sym, w + lane)))
    }
}

// TRLC-LINKS: REQ-TC-781
/// The objects of region `r` among `objs`, in order of first appearance.
fn first_seen(objs: impl Iterator<Item = usize>, d: &Desc, r: usize) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    for o in objs.filter(|o| d.objs[*o].region == r) {
        if !out.contains(&o) {
            out.push(o);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-781
/// The objects the run-once statements access.
pub fn once_objs(d: &Desc) -> Vec<usize> {
    d.once
        .iter()
        .filter_map(|s| match s {
            Stmt::Load { obj, .. } | Stmt::Store { obj, .. } => Some(*obj),
            _ => None,
        })
        .collect()
}
