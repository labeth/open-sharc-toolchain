// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Chain-step addressing of the places the engine lays out (docs/design/ksyn.md 5.5,
//! REQ-TC-908): tables, records and scratch blocks, whose words the layout chooses after the
//! times.
//!
//! An object accessed once in the loop by a plain access (a load or a store of a data
//! register in both lanes, no broadcast) is a *main* object: the layout gives the main
//! objects of a block its first words in the body order of their accesses, so one index
//! register walks them all with one step (the words of an object), circular over their
//! words, whatever the form of each access. Every other accessed object is *hot*: the layout
//! puts the hot objects after the main ones, and their accesses take an index register at
//! their own word (post-modify by 0) when they share an instruction with another access or
//! cannot ride by offset, else ride by offset from one within reach (`-32..=31` beside
//! compute, any alone in an instruction). The exact times count the index registers of
//! each DAG by this construction (`ims::exact`); the layout ([`crate::layout`]) and the
//! addressing ([`crate::addr`]) build it.

use crate::desc::RegionKind;
use crate::ir::{Kind, Unit};
use crate::prep::Ctx;

/// The words one still index register reaches by a type-4 offset (`-32..=31`).
pub const WINDOW: i64 = 64;

/// The static classification of the objects of the places the engine lays out.
#[derive(Clone, Debug)]
pub struct Laid {
    /// Per object: a main object (see the module text).
    pub main: Vec<bool>,
    /// Per region: its hot objects (accessed, not main, not on level chains).
    pub hot: Vec<usize>,
    /// The words of one object (a lane pair, or one word in SISD).
    pub w: i64,
    /// Per object: on level chains (REQ-TC-910, see [`Run`]).
    pub level: Vec<bool>,
    /// Per region: its level objects in block order (after the main objects).
    pub order: Vec<Vec<usize>>,
    /// The level chains' runs.
    pub runs: Vec<Run>,
}

/// One run of a level chain (REQ-TC-910): the `k`-th plain load or the `k`-th store (from 0,
/// `store`) of each of `objs`, objects next to each other in the block order of their region;
/// `ops[j]` is the access of `objs[j]`. One index register walks a run in block order with one step, circular over its
/// words, when its accesses run in that order round the loop (one descent); each further
/// descent takes a register more. A broadcast load of a level object is on no run: it rides
/// the broadcast index register as a hot object's does.
#[derive(Clone, Debug)]
pub struct Run {
    pub region: usize,
    pub store: bool,
    pub k: usize,
    pub objs: Vec<usize>,
    pub ops: Vec<usize>,
}

impl Laid {
    // TRLC-LINKS: REQ-TC-908, REQ-TC-909
    /// The classification of the objects of `cx`'s loop, the objects `hot` (whose loads were
    /// offered again) never main.
    pub fn new(cx: &Ctx, hot: &[usize]) -> Laid {
        Laid::with_levels(cx, (hot, false))
    }

    // TRLC-LINKS: REQ-TC-908, REQ-TC-909, REQ-TC-910
    /// [`Laid::new`], with level chains (`levels`) for the objects of a record or scratch
    /// block on a bus the description fixes that are accessed more than once, each access a
    /// plain one or a broadcast load (at most one), none offered again (`hot`).
    pub fn with_levels(cx: &Ctx, (hot, levels): (&[usize], bool)) -> Laid {
        let d = cx.d;
        let ops = accesses(cx);
        let main: Vec<bool> = (0..d.objs.len())
            .map(|obj| {
                laid(cx, d.objs[obj].region) && once_plain(cx, &ops[obj]) && !hot.contains(&obj)
            })
            .collect();
        let free = |obj: usize| levels && !main[obj] && !hot.contains(&obj);
        let level: Vec<bool> = (0..d.objs.len())
            .map(|obj| free(obj) && on_levels(cx, &ops[obj]))
            .collect();
        let mut hot = vec![0; d.regions.len()];
        for obj in (0..d.objs.len()).filter(|&o| !main[o] && !level[o] && !ops[o].is_empty()) {
            let r = d.objs[obj].region;
            hot[r] += usize::from(laid(cx, r));
        }
        let order = level_order(cx, (&ops, &level));
        let runs = order
            .iter()
            .flat_map(|objs| runs_of(cx, (objs, &ops)))
            .collect();
        Laid {
            main,
            hot,
            w: i64::from(d.lanes.max(1)),
            level,
            order,
            runs,
        }
    }

    // TRLC-LINKS: REQ-TC-910
    /// The run op `o` (an access of a level object) is on.
    pub fn run_of(&self, o: usize) -> Option<usize> {
        self.runs.iter().position(|r| r.ops.contains(&o))
    }

    // TRLC-LINKS: REQ-TC-908
    /// The index registers the windows over region `r`'s hot objects take at most: its hot
    /// words over the words one register reaches.
    pub fn windows(&self, r: usize) -> usize {
        let words = self.hot[r] as i64 * self.w;
        words.div_euclid(WINDOW) as usize + usize::from(words.rem_euclid(WINDOW) != 0)
    }
}

// TRLC-LINKS: REQ-TC-908
/// Per object its access ops.
fn accesses(cx: &Ctx) -> Vec<Vec<usize>> {
    let mut ops: Vec<Vec<usize>> = vec![Vec::new(); cx.d.objs.len()];
    for o in 0..cx.g.ops.len() {
        if let Some(obj) = obj_of(cx, o) {
            ops[obj].push(o);
        }
    }
    ops
}

// TRLC-LINKS: REQ-TC-910
/// Whether the accesses `ops` of an object may walk level chains: two or more, of a record
/// or scratch block whose bus the description fixes, each a plain access or a broadcast load
/// (at most one).
fn on_levels(cx: &Ctx, ops: &[usize]) -> bool {
    use crate::desc::Bus as DBus;
    let Some(&first) = ops.first() else {
        return false;
    };
    let Some(obj) = obj_of(cx, first) else {
        return false;
    };
    let r = &cx.d.regions[cx.d.objs[obj].region];
    let block = matches!(r.kind, RegionKind::Record | RegionKind::Scratch);
    let fixed = matches!(r.bus, DBus::Dm | DBus::Pm);
    let kind = |o: &usize| (cx.unit(*o) == Unit::Mem).then(|| &cx.g.ops[*o].kind);
    let each = ops
        .iter()
        .all(|o| kind(o).is_some_and(|k| chainable(k) || bcast(k)));
    let bcasts = ops.iter().filter(|o| bcast(&cx.g.ops[**o].kind)).count();
    let place = block && fixed;
    let shape = ops.len() >= 2 && bcasts <= 1;
    place && shape && each
}

// TRLC-LINKS: REQ-TC-910
/// Whether `k` is a broadcast load through the broadcast index register.
fn bcast(k: &Kind) -> bool {
    matches!(
        k,
        Kind::Load {
            bcast: true,
            via: false,
            ..
        }
    )
}

// TRLC-LINKS: REQ-TC-910
/// Per region its level objects (`level`, accesses `ops`) in block order: in the order of
/// their first access.
fn level_order(cx: &Ctx, (ops, level): (&[Vec<usize>], &[bool])) -> Vec<Vec<usize>> {
    let d = cx.d;
    let mut out = vec![Vec::new(); d.regions.len()];
    let mut objs: Vec<usize> = (0..d.objs.len()).filter(|&o| level[o]).collect();
    objs.sort_by_key(|&o| ops[o].first().copied());
    for o in objs {
        out[d.objs[o].region].push(o);
    }
    out
}

// TRLC-LINKS: REQ-TC-910
/// The runs over the level objects `objs` of one region in block order (accesses `ops`):
/// per class (plain loads, stores) and level `k`, the objects with a `k`-th access of the
/// class, split where one without lies between.
fn runs_of(cx: &Ctx, (objs, ops): (&[usize], &[Vec<usize>])) -> Vec<Run> {
    let class = |obj: usize, store: bool| -> Vec<usize> {
        let kind = |o: usize| &cx.g.ops[o].kind;
        let of = |o: &&usize| !bcast(kind(**o)) && matches!(kind(**o), Kind::Store { .. }) == store;
        ops[obj].iter().filter(of).copied().collect()
    };
    let mut out = Vec::new();
    for store in [false, true] {
        let most = objs
            .iter()
            .map(|&o| class(o, store).len())
            .max()
            .unwrap_or(0);
        for k in 0..most {
            let level: Vec<Option<usize>> = objs
                .iter()
                .map(|&o| class(o, store).get(k).copied())
                .collect();
            out.extend(split_runs(cx, objs, (&level, store, k)));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-910
/// The runs of level `k` of the class `store` over `objs` (in block order), `level[j]` the
/// access of `objs[j]` there if it has one: split where an object has none.
fn split_runs(
    cx: &Ctx,
    objs: &[usize],
    (level, store, k): (&[Option<usize>], bool, usize),
) -> Vec<Run> {
    let mut out = Vec::new();
    let mut cur: Option<Run> = None;
    for (&obj, at) in objs.iter().zip(level) {
        let Some(&op) = at.as_ref() else {
            out.extend(cur.take());
            continue;
        };
        let run = cur.get_or_insert_with(|| Run {
            region: cx.d.objs[obj].region,
            store,
            k,
            objs: Vec::new(),
            ops: Vec::new(),
        });
        run.objs.push(obj);
        run.ops.push(op);
    }
    out.extend(cur.take());
    out
}

// TRLC-LINKS: REQ-TC-908
/// Whether the access ops `ops` of an object are one plain access that may walk a main chain.
fn once_plain(cx: &Ctx, ops: &[usize]) -> bool {
    match ops {
        [o] => cx.unit(*o) == Unit::Mem && chainable(&cx.g.ops[*o].kind),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-908
/// Whether region `r`'s words are laid out by the engine (a table, a record, a scratch block).
pub fn laid(cx: &Ctx, r: usize) -> bool {
    matches!(
        cx.d.regions[r].kind,
        RegionKind::Table | RegionKind::Record | RegionKind::Scratch
    )
}

// TRLC-LINKS: REQ-TC-908
/// The object op `o` loads or stores.
pub fn obj_of(cx: &Ctx, o: usize) -> Option<usize> {
    match cx.g.ops[o].kind {
        Kind::Load { obj, .. } | Kind::Store { obj, .. } => Some(obj),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-908
/// Whether an access of kind `k` may walk a main chain: a load or a store of a data register
/// in both lanes at the object's own word, without a broadcast.
fn chainable(k: &Kind) -> bool {
    matches!(
        k,
        Kind::Load {
            bcast: false,
            via: false,
            ..
        } | Kind::Store {
            swap: false,
            junk_y: false,
            keep_x: false,
            lane: None,
            ..
        }
    )
}

// TRLC-LINKS: REQ-TC-908
/// Where the hot objects of a block go among themselves: the order given, with the object
/// `centre` (a broadcast load's that shares its instruction, so the broadcast index register
/// points at it) moved where a register at its word reaches every hot word.
pub fn hot_order(mut objs: Vec<usize>, centre: Option<usize>, w: i64) -> Vec<usize> {
    let Some(c) = centre.and_then(|c| objs.iter().position(|&o| o == c)) else {
        return objs;
    };
    let o = objs.remove(c);
    let words = (objs.len() as i64 + 1) * w;
    let at = if words > WINDOW / 2 {
        WINDOW / 2 / w
    } else {
        0
    };
    objs.insert((at as usize).min(objs.len()), o);
    objs
}
