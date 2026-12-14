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
    /// Per region: its hot objects (accessed, not main).
    pub hot: Vec<usize>,
    /// The words of one object (a lane pair, or one word in SISD).
    pub w: i64,
}

impl Laid {
    // TRLC-LINKS: REQ-TC-908
    /// The classification of the objects of `cx`'s loop.
    pub fn new(cx: &Ctx) -> Laid {
        let d = cx.d;
        let mut ops: Vec<Vec<usize>> = vec![Vec::new(); d.objs.len()];
        for o in 0..cx.g.ops.len() {
            if let Some(obj) = obj_of(cx, o) {
                ops[obj].push(o);
            }
        }
        let main: Vec<bool> = (0..d.objs.len())
            .map(|obj| laid(cx, d.objs[obj].region) && once_plain(cx, &ops[obj]))
            .collect();
        let mut hot = vec![0; d.regions.len()];
        for obj in (0..d.objs.len()).filter(|&o| !main[o] && !ops[o].is_empty()) {
            let r = d.objs[obj].region;
            hot[r] += usize::from(laid(cx, r));
        }
        Laid {
            main,
            hot,
            w: i64::from(d.lanes.max(1)),
        }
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
