// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Frame layout, prologue/epilogue insertion and pseudo-instruction expansion
//! (docs/abi.md "Stack and frames").

use crate::mir::{Addr, Imm, MFunc, Reg, Sys, MI, SHARED_ISAVE, SHARED_SAVE};
use crate::regalloc::caller_saved;
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-456
/// True if the register must be preserved by a normal function.
fn callee_saved(r: Reg) -> bool {
    match r {
        Reg::R(_) | Reg::I(_) => !caller_saved(r) && !matches!(r, Reg::I(6) | Reg::I(7)),
        Reg::M(n) => matches!(n, 0..=3 | 8..=11),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-456
/// Registers an interrupt handler saves in its frame: everything it may change, except PX and
/// the save temporary R2, which its entry keeps ([`isr_entry`]).
fn isr_saved(r: Reg) -> bool {
    match r {
        Reg::R(_) => r != TMP,
        Reg::I(n) => n != 6 && n != 7,
        Reg::M(n) => !matches!(n, 5..=7 | 13..=15),
        Reg::Mr(_) => true,
        Reg::Sys(s) => matches!(s, Sys::Ustat1 | Sys::Ustat2 | Sys::Ustat3 | Sys::Ustat4),
        Reg::V(_) | Reg::LoopImm(_) => false,
    }
}

// TRLC-LINKS: REQ-TC-456
/// `used` with the combined PX as its two halves (what saving it takes).
fn px_halves(used: &BTreeSet<Reg>) -> BTreeSet<Reg> {
    let mut u = used.clone();
    if u.iter()
        .any(|r| matches!(r, Reg::Sys(Sys::Px | Sys::Px1 | Sys::Px2)))
    {
        u.remove(&Reg::Sys(Sys::Px));
        u.insert(Reg::Sys(Sys::Px1));
        u.insert(Reg::Sys(Sys::Px2));
    }
    u
}

/// MODE1 bits a fast interrupt handler sets (docs/abi.md): SRCU, SRD1L, SRD2H, SRD2L, SRRFH,
/// SRRFL (PGR A-4).
pub const FAST_ISR_MODE1: u32 = 1 << 2 | 1 << 4 | 1 << 5 | 1 << 6 | 1 << 7 | 1 << 10;

/// MODE1 RND32 (bit 16, PGR A-5): 32-bit float boundary, the ABI mode.
const RND32: u32 = 1 << 16;

/// After allocation of a fast interrupt handler: the scratch M4 (DAG1 high half, primary and
/// shared with the interrupted code) becomes M3 (low half, alternate); I4/I5 were kept free
/// by the allocator.
// TRLC-LINKS: REQ-TC-052, REQ-TC-456
pub fn fast_interrupt_registers(mf: &mut MFunc) -> Result<(), crate::legalize::Unsupported> {
    for mi in &mut mf.insts {
        mi.map_regs(&mut |r, _| if r == Reg::M(4) { Reg::M(3) } else { r });
        if let Some(r) = shared_index_use(mi) {
            return Err(crate::legalize::Unsupported(format!(
                "{}: fast interrupt handler uses the shared register {:?}",
                mf.name, r
            )));
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The first of I4/I5 an instruction (other than a register marker) defines or uses.
fn shared_index_use(mi: &MI) -> Option<Reg> {
    if matches!(mi, MI::Def(_) | MI::Use(_)) {
        return None;
    }
    let (d, u) = mi.defs_uses();
    d.iter()
        .chain(&u)
        .find(|r| matches!(r, Reg::I(4) | Reg::I(5)))
        .copied()
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-140
/// Whether the packing knob `var` is on (the default; `var=0` turns it off, for
/// measurements): `SHARC_CC_FRAME_HOT` (hot-first layout), `SHARC_CC_SLOT_SHARE` (slot
/// sharing), `SHARC_CC_FRAME_CONSTS` (crate::cpool::frame_constants). (The straight-line
/// pair preferences, crate::bundle::straight_prefs, are off unless `SHARC_CC_PAIR_PREFS`.)
pub fn knob(var: &str) -> bool {
    std::env::var_os(var).is_none_or(|v| v != "0")
}

/// Words an imm6 offset reaches on each side of the frame (docs/abi.md "Stack and frames"):
/// `I6 - 2 .. I6 - 32` (window A, `I6 - 1` is the return address) and `I7 + 1 .. I7 + 31`
/// (window B, above the outgoing stack arguments).
pub const WINDOW: u32 = 31;

/// The frame's placement: save word k at `DM(-save_top - k, I6)`, word w of slot s at
/// `DM(off + w, base)` for `slot[s] = (base, off)`, base I6 or I7.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Layout {
    pub save_top: i32,
    pub slot: Vec<(Reg, i32)>,
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-140
/// The memory addresses of a machine instruction (also inside a bundle).
fn addrs(mi: &MI) -> Vec<&Addr> {
    match mi {
        MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) => vec![a],
        MI::Multi(v) => v.iter().flat_map(addrs).collect(),
        _ => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-140
/// Estimated accesses of every slot per function entry (regalloc::frequencies).
pub fn slot_weights(mf: &MFunc) -> Vec<u64> {
    let freq = crate::regalloc::frequencies(mf);
    let mut w = vec![0u64; mf.slots.len()];
    let refs = mf.insts.iter().zip(&freq).flat_map(|(mi, f)| {
        addrs(mi).into_iter().filter_map(move |a| match a {
            Addr::Slot(s, _) => Some((*s as usize, *f)),
            _ => None,
        })
    });
    for (s, f) in refs {
        w[s] += f;
    }
    w
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-140
/// Slots whose address the function takes (`SlotAddr`): they stay out of the windows.
fn address_taken(mf: &MFunc) -> BTreeSet<u32> {
    mf.insts
        .iter()
        .filter_map(|m| match m {
            MI::SlotAddr(_, s, _) => Some(*s),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-140, REQ-TC-463
/// Hot-first frame layout (docs/abi.md "Stack and frames"), None when the save area and the
/// slots fit window A anyway. Slots by accesses per word, densest first, fill window A
/// (`I6 - 2` downwards), then window B (`I7 + 1 + out_args` upwards: I7 stays at
/// `I6 - 2 - below` throughout the body, since calls restore it and nothing else moves it);
/// the save area, address-taken and cold slots lie between them. An imm6 offset lets the
/// packer put a slot access beside a computation (type 4a, PGR 9-17).
pub fn hot_layout(mf: &MFunc, nsaved: u32) -> Option<Layout> {
    let w = slot_weights(mf);
    let mut taken = address_taken(mf);
    // A frame stream's loop reaches its words through the stream register (crate::fstream).
    taken.extend(mf.fstreams.iter().map(|f| f.slot));
    let taken_flags: Vec<bool> = (0..mf.slots.len())
        .map(|s| taken.contains(&(s as u32)))
        .collect();
    place_hot_slots((&mf.slots, &w), &taken_flags, (nsaved, mf.out_args))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-140
/// Compares two slot indices by descending access density (`w / size`), breaking ties by
/// creation order.
fn denser_slot((slots, w): (&[u32], &[u64]), a: usize, b: usize) -> std::cmp::Ordering {
    let sa = u64::from(slots[a].max(1));
    let sb = u64::from(slots[b].max(1));
    (w[b] * sa).cmp(&(w[a] * sb)).then(a.cmp(&b))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-140
/// Picks the unplaced eligible slot with highest access density (`w / size`, tie-broken by
/// index), if any remains.
fn next_hottest((slots, w): (&[u32], &[u64]), taken: &[bool], seen: &[bool]) -> Option<usize> {
    let mut best: Option<usize> = None;
    for s in 0..slots.len() {
        if w[s] == 0 || taken[s] || seen[s] {
            continue;
        }
        if best.is_none_or(|b| denser_slot((slots, w), s, b).is_lt()) {
            best = Some(s);
        }
    }
    best
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-140
/// Places every slot of `place` matching `want` downwards from `top` into `slot`.
fn place_zone(
    (slots, place, want): (&[u32], &[u8], u8),
    (below, top): (i32, &mut i32),
    slot: &mut [(Reg, i32)],
) {
    for s in 0..slots.len() {
        if place[s] != want {
            continue;
        }
        let o = *top - slots[s] as i32 + 1;
        slot[s] = if want == 2 {
            (Reg::I(7), o + 2 + below)
        } else {
            (Reg::I(6), o)
        };
        *top -= slots[s] as i32;
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-140, REQ-TC-463
/// Zero-allocation slot-placement core of [`hot_layout`]: fills `out` with `(base, off)`
/// for each slot and returns `Some(save_top)`, or `None` when `nsaved + total <= WINDOW`.
/// `place` and `seen` are caller-provided scratch slices of length `slots.len()`.
pub(crate) fn place_hot_slots_in(
    (slots, w, taken): (&[u32], &[u64], &[bool]),
    (nsaved, out_args): (u32, u32),
    (place, seen, out): (&mut [u8], &mut [bool], &mut [(Reg, i32)]),
) -> Option<i32> {
    let total: u32 = slots.iter().sum();
    if nsaved + total <= WINDOW {
        return None;
    }
    let below = (nsaved + total + out_args) as i32;
    let (mut cap_a, mut cap_b) = (WINDOW, WINDOW.saturating_sub(out_args));
    for _ in 0..slots.len() {
        let Some(s) = next_hottest((slots, w), taken, seen) else {
            break;
        };
        seen[s] = true;
        let n = slots[s];
        if n <= cap_a {
            place[s] = 1;
            cap_a -= n;
        } else if n <= cap_b {
            place[s] = 2;
            cap_b -= n;
        }
    }
    let mut top = -2i32;
    place_zone((slots, place, 1), (below, &mut top), out);
    let save_top = -top;
    top -= nsaved as i32;
    place_zone((slots, place, 0), (below, &mut top), out);
    place_zone((slots, place, 2), (below, &mut top), out);
    debug_assert_eq!(top, -2 - (below - out_args as i32));
    Some(save_top)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-140, REQ-TC-463
/// Pure slot-placement core of [`hot_layout`]: places non-`taken` slots with positive weight
/// by descending access density (`w / size`) into window A (`I6 - 2` downwards) and window B
/// (`I7 + 1 + out_args` upwards), and everything else (save area, address-taken, cold) in
/// between. Returns `None` when `nsaved + total <= WINDOW`.
pub(crate) fn place_hot_slots(
    (slots, w): (&[u32], &[u64]),
    taken: &[bool],
    (nsaved, out_args): (u32, u32),
) -> Option<Layout> {
    let mut place = vec![0u8; slots.len()];
    let mut seen = vec![false; slots.len()];
    let mut slot = vec![(Reg::I(6), 0); slots.len()];
    let save_top = place_hot_slots_in(
        (slots, w, taken),
        (nsaved, out_args),
        (&mut place, &mut seen, &mut slot),
    )?;
    Some(Layout { save_top, slot })
}

// TRLC-LINKS: REQ-TC-142
/// The slot words an instruction reads and writes: (word, killed) for stores (a conditional
/// store does not kill), and the words loaded; `var` numbers the words.
fn slot_effects(
    mi: &MI,
    var: &dyn Fn(u32, i32) -> Option<usize>,
) -> (Vec<(usize, bool)>, Vec<usize>) {
    let (mut defs, mut uses) = (Vec::new(), Vec::new());
    let parts = match mi {
        MI::Multi(v) => v.iter().collect(),
        m => vec![m],
    };
    for m in parts {
        match m {
            MI::St(_, _, Addr::Slot(s, w)) => defs.extend(var(*s, *w).map(|v| (v, true))),
            MI::StC(_, _, Addr::Slot(s, w)) => defs.extend(var(*s, *w).map(|v| (v, false))),
            MI::Ld(_, _, Addr::Slot(s, w)) | MI::LdC(_, _, Addr::Slot(s, w)) => {
                uses.extend(var(*s, *w))
            }
            _ => {}
        }
    }
    (defs, uses)
}

/// The slot words as liveness variables: the first variable of each slot (None if
/// skipped) and the slot of each variable.
struct SlotVars {
    base: Vec<Option<usize>>,
    owner: Vec<u32>,
}

impl SlotVars {
    // TRLC-LINKS: REQ-TC-142
    fn new(mf: &MFunc, skip: &BTreeSet<u32>) -> Self {
        let mut v = SlotVars {
            base: Vec::new(),
            owner: Vec::new(),
        };
        for (s, n) in mf.slots.iter().enumerate() {
            let keep = !skip.contains(&(s as u32));
            v.base.push(keep.then_some(v.owner.len()));
            let words = if keep { *n as usize } else { 0 };
            v.owner.extend(std::iter::repeat_n(s as u32, words));
        }
        v
    }

    // TRLC-LINKS: REQ-TC-142
    /// The variable of word `w` of slot `s`.
    fn var(&self, mf: &MFunc, s: u32, w: i32) -> Option<usize> {
        let b = self.base.get(s as usize).copied().flatten()?;
        (0..mf.slots[s as usize] as i32)
            .contains(&w)
            .then_some(b + w as usize)
    }
}

/// Per instruction: the slot words it stores (killed or not) and loads.
type Effects = Vec<(Vec<(usize, bool)>, Vec<usize>)>;

// TRLC-LINKS: REQ-TC-142
/// Live words before the instructions `s..e` given those live after them (`live`).
fn live_through(effects: &Effects, (s, e): (usize, usize), live: &mut BTreeSet<usize>) {
    for (d, u) in effects[s..e].iter().rev() {
        for (v, _) in d.iter().filter(|(_, kill)| *kill) {
            live.remove(v);
        }
        live.extend(u.iter().copied());
    }
}

// TRLC-LINKS: REQ-TC-142
/// The words live after block `b`: those live into its successors.
fn live_out(g: &crate::regalloc::Cfg, live_in: &[BTreeSet<usize>], b: usize) -> BTreeSet<usize> {
    g.succs[b]
        .iter()
        .flat_map(|x| live_in[*x].iter().copied())
        .collect()
}

// TRLC-LINKS: REQ-TC-142
/// Live words at the start of every block (backward dataflow to a fixed point).
fn slot_live_in(g: &crate::regalloc::Cfg, effects: &Effects) -> Vec<BTreeSet<usize>> {
    let nb = g.blocks.len();
    let mut live_in: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nb];
    let mut changed = true;
    while changed {
        changed = false;
        for b in (0..nb).rev() {
            let mut live = live_out(g, &live_in, b);
            live_through(effects, g.blocks[b], &mut live);
            changed |= live != live_in[b];
            live_in[b] = live;
        }
    }
    live_in
}

// TRLC-LINKS: REQ-TC-142
/// Adds the slot pair (a, b) to `out` unless a == b.
fn clash(out: &mut BTreeSet<(u32, u32)>, a: u32, b: u32) {
    if a != b {
        out.insert((a.min(b), a.max(b)));
    }
}

// TRLC-LINKS: REQ-TC-142
/// The clashes of the stores in block `(s, e)` (`fx`: the instructions' effects and the
/// slot of each word): a stored word against every word live after the store.
fn block_clashes(
    fx: (&Effects, &[u32]),
    (s, e): (usize, usize),
    mut live: BTreeSet<usize>,
) -> BTreeSet<(u32, u32)> {
    let (effects, owner) = fx;
    let mut out = BTreeSet::new();
    for k in (s..e).rev() {
        let stored = effects[k].0.iter().map(|(v, _)| owner[*v]);
        for (a, l) in stored.flat_map(|a| live.iter().map(move |l| (a, *l))) {
            clash(&mut out, a, owner[l]);
        }
        live_through(effects, (k, k + 1), &mut live);
    }
    out
}

// TRLC-LINKS: REQ-TC-142
/// Pairs of slots that are live at the same time (by word liveness over the CFG): a store
/// to one while the other is live, or both live on entry (read before any store).
pub fn slot_interference(mf: &MFunc, skip: &BTreeSet<u32>) -> BTreeSet<(u32, u32)> {
    let vars = SlotVars::new(mf, skip);
    let var = |s: u32, w: i32| vars.var(mf, s, w);
    let g = crate::regalloc::cfg(mf);
    let effects: Effects = mf.insts.iter().map(|m| slot_effects(m, &var)).collect();
    let live_in = slot_live_in(&g, &effects);
    let mut out = BTreeSet::new();
    for b in 0..g.blocks.len() {
        let live = live_out(&g, &live_in, b);
        out.extend(block_clashes((&effects, &vars.owner), g.blocks[b], live));
    }
    let entry: Vec<u32> = live_in
        .first()
        .map(|e| e.iter().map(|v| vars.owner[*v]).collect())
        .unwrap_or_default();
    for a in &entry {
        for b in &entry {
            clash(&mut out, *a, *b);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-142
/// Greedy colouring of the slots, most accessed first: a slot joins the first group of its
/// size whose members it never clashes with; address-taken slots stay alone. The group of
/// every slot and the groups.
fn colour_slots(mf: &MFunc, taken: &BTreeSet<u32>) -> (Vec<u32>, Vec<Vec<u32>>) {
    let clashes = slot_interference(mf, taken);
    let w = slot_weights(mf);
    let mut order: Vec<u32> = (0..mf.slots.len() as u32).collect();
    order.sort_by_key(|s| (std::cmp::Reverse(w[*s as usize]), *s));
    let mut groups: Vec<Vec<u32>> = Vec::new();
    let mut map = vec![0u32; mf.slots.len()];
    for s in order {
        let free = !taken.contains(&s);
        let fits = |g: &Vec<u32>| {
            let same = !taken.contains(&g[0]) && mf.slots[g[0] as usize] == mf.slots[s as usize];
            same && g.iter().all(|x| !clashes.contains(&(s.min(*x), s.max(*x))))
        };
        let k = groups
            .iter()
            .position(|g| free && fits(g))
            .unwrap_or(groups.len());
        if k == groups.len() {
            groups.push(Vec::new());
        }
        groups[k].push(s);
        map[s as usize] = k as u32;
    }
    (map, groups)
}

// TRLC-LINKS: REQ-TC-142
/// The slot a slot reference names, if any.
fn slot_ref(m: &mut MI) -> Option<&mut u32> {
    match m {
        MI::Ld(_, _, Addr::Slot(s, _))
        | MI::St(_, _, Addr::Slot(s, _))
        | MI::LdC(_, _, Addr::Slot(s, _))
        | MI::StC(_, _, Addr::Slot(s, _))
        | MI::SlotAddr(_, s, _) => Some(s),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-142, REQ-TC-463
/// Spill-slot sharing: slots of one size that are never live at the same time share one
/// slot ([`colour_slots`]), so more of them fit the frame windows ([`hot_layout`]).
/// Address-taken slots keep their own.
pub fn share_slots(mf: &mut MFunc) {
    let taken = address_taken(mf);
    let (map, groups) = colour_slots(mf, &taken);
    if groups.len() == mf.slots.len() {
        return;
    }
    let sizes: Vec<u32> = groups.iter().map(|g| mf.slots[g[0] as usize]).collect();
    for f in &mut mf.fstreams {
        f.slot = map[f.slot as usize];
    }
    for mi in &mut mf.insts {
        let parts: Vec<&mut MI> = match mi {
            MI::Multi(v) => v.iter_mut().collect(),
            m => vec![m],
        };
        for s in parts.into_iter().filter_map(slot_ref) {
            *s = map[*s as usize];
        }
    }
    mf.slots = sizes;
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-140, REQ-TC-142
/// The frame layout of a function with `nsaved` save words ([`hot_layout`] for a normal
/// function unless `SHARC_CC_FRAME_HOT=0`, else the slots in creation order below the
/// save area), after sharing its slots when the frame exceeds window A.
fn plan_frame(mf: &mut MFunc, nsaved: u32) -> Layout {
    let special = [
        mf.interrupt,
        mf.fast_interrupt,
        mf.opt_size,
        mf.compact_calls,
    ];
    let normal = !special.contains(&true);
    // Sharing changes nothing a function whose frame fits window A could gain from.
    if normal && nsaved + mf.slots.iter().sum::<u32>() > WINDOW && knob("SHARC_CC_SLOT_SHARE") {
        share_slots(mf);
    }
    let hot = (normal && knob("SHARC_CC_FRAME_HOT"))
        .then(|| hot_layout(mf, nsaved))
        .flatten();
    hot.unwrap_or_else(|| {
        let mut off = 0u32;
        let slot = mf
            .slots
            .iter()
            .map(|n| {
                off += n;
                (Reg::I(6), -1 - nsaved as i32 - off as i32)
            })
            .collect();
        Layout { save_top: 2, slot }
    })
}

/// Fewest saved data registers of the shared set for which a -Os function calls the shared
/// save routine (one CALL instead of that many stores). Every -Os function returns through
/// the shared restore routine (`__sharc_restore_r0` when nothing is saved): one JUMP
/// instead of the restores and the four-instruction return.
pub const SHARED_MIN: usize = 1;

/// Fewest saved index registers of [`SHARED_ISAVE`] for the shared index-register routines
/// (`I4 = MODIFY(I6, ..); CALL` on each side instead of that many stores and loads).
pub const SHARED_IMIN: usize = 3;

/// A set of registers the -Os shared save and restore routines handle: their numbers in the
/// routines' order, the fewest saved ones for which the routines are used, the register of
/// a number and the number of a register of the set's class.
struct SharedSet {
    regs: &'static [u8],
    min: usize,
    reg: fn(u8) -> Reg,
    num: fn(Reg) -> Option<u8>,
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The number of a data register.
fn r_num(r: Reg) -> Option<u8> {
    match r {
        Reg::R(n) => Some(n),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The number of an index register.
fn i_num(r: Reg) -> Option<u8> {
    match r {
        Reg::I(n) => Some(n),
        _ => None,
    }
}

/// The data registers of the shared routines.
const SHARED_R: SharedSet = SharedSet {
    regs: &SHARED_SAVE,
    min: SHARED_MIN,
    reg: Reg::R,
    num: r_num,
};

/// The index registers of the shared routines.
const SHARED_I: SharedSet = SharedSet {
    regs: &SHARED_ISAVE,
    min: SHARED_IMIN,
    reg: Reg::I,
    num: i_num,
};

impl SharedSet {
    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// How many registers of the set the shared routines take for `saved`: up to the last
    /// saved one when at least `min` of the set are saved, else none.
    fn count(&self, saved: &[Reg]) -> usize {
        let nums = || saved.iter().filter_map(|r| (self.num)(*r));
        let last = nums()
            .filter_map(|n| self.regs.iter().position(|x| *x == n))
            .max();
        let in_set = nums().filter(|n| self.regs.contains(n)).count();
        match last {
            Some(k) if in_set >= self.min => k + 1,
            _ => 0,
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// Whether `r` is one of the first `k` registers of the set.
    fn in_prefix(&self, r: Reg, k: usize) -> bool {
        (self.num)(r).is_some_and(|n| self.regs[..k].contains(&n))
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// The first `k` registers of the set.
    fn prefix(&self, k: usize) -> impl Iterator<Item = Reg> + '_ {
        self.regs[..k].iter().map(|n| (self.reg)(*n))
    }
}

/// What a function saves in its frame.
struct Saves {
    /// The saved registers in save-area order (the shared routines' ones first).
    saved: Vec<Reg>,
    /// The L registers an interrupt handler saves and clears.
    lregs: Vec<u8>,
    /// The data registers are saved with all 40 bits: an interrupt handler's, because the
    /// interrupted code may compute with 40.
    wide: bool,
    /// Data registers the shared routine saves (the first of `SHARED_SAVE`).
    shared: usize,
    /// Index registers the shared routines save (the first of `SHARED_ISAVE`).
    shared_i: usize,
    /// -Os: the function returns through the shared restore routine.
    shared_ret: bool,
}

impl Saves {
    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// The words of the save area (an accumulator needs three, all 40 bits of a data
    /// register two).
    fn words(&self) -> u32 {
        let words = |r: &Reg| match r {
            Reg::Mr(_) => 3,
            Reg::R(_) if self.wide => 2,
            _ => 1,
        };
        self.saved.iter().map(words).sum::<u32>() + self.lregs.len() as u32
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// The offset from I6 of the index-register part (addressed through I4, caller-saved
    /// and not an argument).
    fn i_base(&self) -> i32 {
        -2 - self.shared as i32
    }

    // With a full data prefix, the DAG1 slots have fixed I6 offsets. The
    // extended entries can jump directly to the ten-register routines.
    fn combined(&self) -> bool {
        self.shared == SHARED_SAVE.len()
            && (3..=5).contains(&self.shared_i)
            && crate::target::five_stage()
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The registers and L registers a function saves, the shared-routine counts and the
/// return kind.
fn plan_saves(mf: &MFunc, used: &BTreeSet<Reg>) -> Saves {
    let mut saved = saved_regs(mf, used);
    saved.sort();
    // -Os: the data registers go through the shared routines of libsharc-rt when that
    // saves at least SHARED_MIN instructions: the first `shared` registers of SHARED_SAVE
    // (a superset of the used ones up to the last) at the start of the save area, the
    // others as before (docs/abi.md). The index registers likewise, right after the data
    // registers. -Os returns through the shared routine also without saved data registers.
    let handler = mf.interrupt || mf.fast_interrupt;
    let small = mf.opt_size || mf.compact_calls;
    let shared_ret = small && !handler && !hot_leaf(mf, &saved);
    let (shared, shared_i) = if shared_ret {
        (SHARED_R.count(&saved), SHARED_I.count(&saved))
    } else {
        (0, 0)
    };
    Saves {
        saved: shared_first(&saved, shared, shared_i),
        lregs: isr_lregs(mf, used),
        wide: mf.interrupt && !mf.fast_interrupt,
        shared,
        shared_i,
        shared_ret,
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// In a speed-selected leaf kernel, the two out-of-line transfers can
/// cost more than an iteration. Limit expansion to register-only loops
/// with one return, so the inline restore is never duplicated.
fn hot_leaf(mf: &MFunc, saved: &[Reg]) -> bool {
    if !mf.compact_calls || !crate::target::five_stage() {
        return false;
    }
    let count = |is: fn(&MI) -> bool| mf.insts.iter().filter(|m| is(m)).count();
    let calls = count(|m| matches!(m, MI::Call(_) | MI::CallInd(_)));
    let loops = count(|m| matches!(m, MI::Do(..)));
    let returns = count(|m| matches!(m, MI::Ret));
    let registers_only = mf.slots.is_empty() && saved.iter().all(|r| matches!(r, Reg::R(_)));
    registers_only && loops > 0 && (calls, returns) == (0, 1)
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The registers a function saves, in register order.
fn saved_regs(mf: &MFunc, used: &BTreeSet<Reg>) -> Vec<Reg> {
    if mf.fast_interrupt {
        // Alternate registers: only the multiplier results are shared (SRCU swaps MRF and
        // MRB, so the handler's MRF is the interrupted code's MRB). R2, the save temporary, is
        // an alternate register itself.
        used.iter()
            .copied()
            .filter(|r| {
                matches!(*r, Reg::Mr(_) | PX1 | PX2) || matches!(r, Reg::Sys(_)) && isr_saved(*r)
            })
            .collect()
    } else if mf.interrupt {
        used.iter().copied().filter(|r| isr_saved(*r)).collect()
    } else {
        // A fire's routine does not keep its scratch data registers (REQ-TC-1150).
        let scratch = |r: &Reg| matches!(r, Reg::R(n) if mf.fire_scratch >> n & 1 != 0);
        let kept = |r: &Reg| callee_saved(*r) && !scratch(r);
        used.iter().copied().filter(kept).collect()
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// `saved` with the first `shared` registers of `SHARED_SAVE` and then the first
/// `shared_i` of `SHARED_ISAVE` at its start, the others after them in their order.
fn shared_first(saved: &[Reg], shared: usize, shared_i: usize) -> Vec<Reg> {
    let rest = saved
        .iter()
        .copied()
        .filter(|r| !SHARED_R.in_prefix(*r, shared) && !SHARED_I.in_prefix(*r, shared_i));
    let mut out: Vec<Reg> = SHARED_R.prefix(shared).collect();
    out.extend(SHARED_I.prefix(shared_i));
    out.extend(rest);
    out
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// Interrupt handlers also save and clear the L register of every I register that they use,
/// so interrupted circular buffers do not leak in.
fn isr_lregs(mf: &MFunc, used: &BTreeSet<Reg>) -> Vec<u8> {
    if !mf.interrupt || mf.fast_interrupt {
        return Vec::new();
    }
    (0u8..16)
        .filter(|n| *n != 6 && *n != 7)
        .filter(|n| used.contains(&Reg::I(*n)))
        .collect()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The entry of a fast interrupt handler: docs/abi.md: SRCU | SRD1L | SRD2H | SRD2L |
/// SRRFH | SRRFL (MODE1 bits 2, 4, 5, 6, 7, 10, PGR A-4); one instruction of latency
/// before the alternates are accessible (PGR 6-29). The DAG1 high half (I4-I7, M4-M7)
/// stays primary: stack, frame and constant M registers are shared.
fn fast_isr_entry() -> Vec<MI> {
    vec![
        MI::PushSts,
        // RND32 too: the interrupted code may be in an f40 region (MMASK can only clear).
        MI::Bit("SET", Sys::Mode1, FAST_ISR_MODE1 | RND32),
        MI::Nop,
        // I6 cannot be the data of an I7 access (same DAG, PGR 9-13): through R2, an
        // alternate register here.
        MI::Mov(None, Reg::R(2), Reg::I(6)),
        MI::St(Reg::R(2), false, Addr::Post(Reg::I(7), Reg::M(7))),
        MI::Modify(Reg::I(6), Reg::I(7), 1),
        MI::Modify(Reg::I(7), Reg::I(7), -1),
    ]
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The entry of an interrupt handler. Above the frame it keeps PX and then, through PX, all 40
/// bits of R2, the save temporary; [`isr_return`] takes them back.
fn isr_entry() -> Vec<MI> {
    let push = |r| MI::St(r, false, Addr::Post(Reg::I(7), Reg::M(7)));
    vec![
        MI::PushSts,
        // MMASK cleared the temporary modes on the push; RND32 (cleared around f40 code)
        // must be set again (PGR A-5).
        MI::Bit("SET", Sys::Mode1, RND32),
        MI::Nop,
        push(PX1),
        push(PX2),
        MI::Mov(None, PX, TMP),
        push(PX1),
        push(PX2),
        // I6 through R2 (same-DAG transfers are not allowed, PGR 9-13).
        MI::Mov(None, TMP, Reg::I(6)),
        push(TMP),
        MI::Modify(Reg::I(6), Reg::I(7), 1),
        MI::Modify(Reg::I(7), Reg::I(7), -1),
    ]
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// Whether a prologue may allocate its frame by pushing the saved registers
/// ([`sharc_isa::chip::Chip::frames_by_push`]).
fn saves_by_push() -> bool {
    crate::target::cpu().chip().frames_by_push
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The prologue up to the save area: the handler entry, the frame allocation of `below`
/// words and the calls of the shared save routines.
fn frame_entry(mf: &MFunc, sv: &Saves, below: u32) -> Vec<MI> {
    let mut pro = if mf.fast_interrupt {
        fast_isr_entry()
    } else if mf.interrupt {
        isr_entry()
    } else {
        Vec::new()
    };
    if below > 0 {
        pro.push(MI::Modify(Reg::I(7), Reg::I(7), -(below as i32)));
    }
    // At most two pushes can replace MODIFY + CALL without growing the
    // prologue. Keep the shared restore: the slot order is unchanged.
    let few = (1..=2).contains(&sv.shared) && saves_by_push();
    if few && below == sv.shared as u32 {
        return SHARED_R
            .prefix(sv.shared)
            .map(|r| MI::St(r, false, Addr::Post(Reg::I(7), Reg::M(7))))
            .collect();
    }
    pro.extend(shared_saves(sv));
    pro
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The calls that fill the start of the save area of an allocated frame.
fn shared_saves(sv: &Saves) -> Vec<MI> {
    if sv.combined() {
        return vec![MI::SaveRegs((sv.shared + sv.shared_i) as u8)];
    }
    let mut pro = Vec::new();
    match sv.shared {
        0 => {}
        1 if crate::target::five_stage() => pro.push(MI::St(
            Reg::R(SHARED_SAVE[0]),
            false,
            Addr::Off(Reg::I(6), -2),
        )),
        n => pro.push(MI::SaveRegs(n as u8)),
    }
    if sv.shared_i > 0 {
        pro.push(MI::Modify(Reg::I(4), Reg::I(6), sv.i_base()));
        pro.push(MI::SaveIRegs(sv.shared_i as u8));
    }
    pro
}

/// One saved word: its index in the save area, the register, and how it is restored
/// back.
type Restore = (i32, Reg, Way);

/// How a saved register goes to and from its words.
#[derive(Clone, Copy, PartialEq)]
enum Way {
    Direct,
    /// Through R2.
    Tmp,
    /// An accumulator, its three parts through R2, in this word and the next two.
    Parts,
    /// All 40 bits through PX, in this word and the next one.
    Px,
}

/// The save area as the prologue fills it: word k at I6 - save_top - k.
struct SaveArea {
    st: i32,
    k: i32,
    wide: bool,
    pro: Vec<MI>,
    restore: Vec<Restore>,
}

/// The save temporary.
const TMP: Reg = Reg::R(2);
const PX: Reg = Reg::Sys(Sys::Px);
const PX1: Reg = Reg::Sys(Sys::Px1);
const PX2: Reg = Reg::Sys(Sys::Px2);

impl SaveArea {
    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// The address of the current save word.
    fn at(&self) -> Addr {
        Addr::Off(Reg::I(6), -self.st - self.k)
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// Saves one register (`skip`: the words the shared routines fill).
    fn save(&mut self, r: Reg, skip: usize) {
        match r {
            Reg::Mr(_) => self.save_mr(r),
            Reg::R(_) if self.wide => self.save_wide(r),
            _ if (self.k as usize) < skip => self.k += 1,
            // DAG registers through R2 (not the data of an I6 access, PGR 9-13); R2 is
            // free here (caller-saved, or already saved by an interrupt handler).
            r if crate::dagsplit::dag(r) == Some(0) => self.save_via_tmp(r),
            _ => self.save_direct(r),
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// An accumulator, its three parts through R2, which is saved first when the handler
    /// saves Mr (R regs sort before Mr in `saved`).
    fn save_mr(&mut self, r: Reg) {
        self.restore.push((self.k, r, Way::Parts));
        for p in 0..3u8 {
            self.pro
                .push(MI::Comp(None, crate::mir::Comp::MrRead(TMP, r, p)));
            self.pro.push(MI::St(TMP, false, self.at()));
            self.k += 1;
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// A register stored through R2.
    fn save_via_tmp(&mut self, r: Reg) {
        self.pro.push(MI::Mov(None, TMP, r));
        self.pro.push(MI::St(TMP, false, self.at()));
        self.restore.push((self.k, r, Way::Tmp));
        self.k += 1;
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// A register stored directly.
    fn save_direct(&mut self, r: Reg) {
        self.pro.push(MI::St(r, false, self.at()));
        self.restore.push((self.k, r, Way::Direct));
        self.k += 1;
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// All 40 bits of a data register, through PX.
    fn save_wide(&mut self, r: Reg) {
        self.restore.push((self.k, r, Way::Px));
        self.pro.push(MI::Mov(None, PX, r));
        for half in [PX1, PX2] {
            self.pro.push(MI::St(half, false, self.at()));
            self.k += 1;
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// An L register of an interrupt handler: saved, then cleared.
    fn save_l(&mut self, n: u8) {
        let l = Reg::Sys(Sys::L(n));
        if crate::dagsplit::dag(l) == Some(0) {
            self.save_via_tmp(l);
        } else {
            self.save_direct(l);
        }
        self.pro.push(MI::Li(l, Imm::Num(0)));
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The instructions a callee-saved register costs per call: its save in the prologue and its
/// restore in the epilogue ([`SaveArea::save`], [`restore_code`]). A DAG1 register goes
/// through R2 both ways (a move and a store, a load and a move, unless the restore may
/// load it directly), any other one is stored and loaded directly.
pub(crate) fn save_restore_cost(r: Reg) -> u64 {
    if crate::dagsplit::dag(r) != Some(0) {
        return 2;
    }
    if crate::dagsplit::strict_loads() {
        4
    } else {
        3
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The loads of the epilogue: the ones through R2 or PX (in reverse save order), before R2
/// itself is restored, then the direct ones.
fn restore_code(restore: &[Restore], st: i32) -> Vec<MI> {
    let mut epi = Vec::new();
    for e in restore.iter().rev() {
        restore_indirect(&mut epi, *e, st);
    }
    for (k, r, _) in restore.iter().filter(|e| e.2 == Way::Direct) {
        epi.push(MI::Ld(*r, false, Addr::Off(Reg::I(6), -st - k)));
    }
    epi
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The epilogue loads of one saved register that goes through R2 or PX (none for a direct one).
fn restore_indirect(epi: &mut Vec<MI>, (k, r, way): Restore, st: i32) {
    let at = |k: i32| Addr::Off(Reg::I(6), -st - k);
    match way {
        Way::Tmp if !crate::dagsplit::strict_loads() => {
            epi.push(MI::Ld(r, false, at(k)));
        }
        Way::Tmp => {
            epi.push(MI::Ld(TMP, false, at(k)));
            epi.push(MI::Mov(None, r, TMP));
        }
        // MR2 last: a write to MR1 extends its sign into MR2 (PGR 3-15).
        Way::Parts => {
            for p in 0..3u8 {
                epi.push(MI::Ld(TMP, false, at(k + i32::from(p))));
                epi.push(MI::Comp(None, crate::mir::Comp::MrWrite(r, p, TMP)));
            }
        }
        Way::Px => epi.extend(wide_load(r, at(k), at(k + 1))),
        Way::Direct => {}
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// All 40 bits of `r` from the two words that hold the halves of PX.
fn wide_load(r: Reg, px1: Addr, px2: Addr) -> [MI; 3] {
    [
        MI::Ld(PX1, false, px1),
        MI::Ld(PX2, false, px2),
        MI::Mov(None, r, PX),
    ]
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The return sequence after the restores.
fn return_code(mf: &MFunc, sv: &Saves) -> Vec<MI> {
    if mf.interrupt {
        isr_return(mf)
    } else if sv.shared > 0 || sv.shared_ret {
        shared_return(sv)
    } else {
        vec![
            MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1)),
            MI::JumpInd(Reg::M(14), Reg::I(12), true),
            MI::Nop,
            MI::Rframe,
        ]
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The return of an interrupt handler.
fn isr_return(mf: &MFunc) -> Vec<MI> {
    let mut epi = vec![MI::Rframe];
    if !mf.fast_interrupt {
        // R2 and PX as isr_entry pushed them.
        let at = |k| Addr::Off(Reg::I(7), k);
        epi.extend(wide_load(TMP, at(2), at(1)));
        epi.push(MI::Ld(PX1, false, at(4)));
        epi.push(MI::Ld(PX2, false, at(3)));
        epi.push(MI::Modify(Reg::I(7), Reg::I(7), 4));
    }
    epi.push(MI::PopSts);
    epi.push(MI::Rti);
    epi
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The return through the shared restore routines (-Os).
fn shared_return(sv: &Saves) -> Vec<MI> {
    if sv.combined() {
        return vec![MI::RestoreRet((sv.shared + sv.shared_i) as u8)];
    }
    let mut epi = Vec::new();
    if sv.shared_i > 0 {
        epi.push(MI::Modify(Reg::I(4), Reg::I(6), sv.i_base()));
        epi.push(MI::RestoreIRegs(sv.shared_i as u8));
    }
    epi.push(MI::RestoreRet(sv.shared as u8));
    epi
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The frame code of a function: its prologue and the epilogue that replaces each return.
fn frame_code(mf: &MFunc, sv: &Saves, (below, st): (u32, i32)) -> (Vec<MI>, Vec<MI>) {
    let mut area = SaveArea {
        st,
        k: 0,
        wide: sv.wide,
        pro: frame_entry(mf, sv, below),
        restore: Vec::new(),
    };
    for r in &sv.saved {
        area.save(*r, sv.shared + sv.shared_i);
    }
    for n in &sv.lregs {
        area.save_l(*n);
    }
    // After the two linkage pushes I7 is I6-2 (docs/abi.md). A single data
    // register save can allocate its own word by post-decrementing I7.
    if saves_by_push() {
        if let [MI::Modify(Reg::I(7), Reg::I(7), -1), MI::St(r @ Reg::R(_), false, Addr::Off(Reg::I(6), -2))] =
            area.pro.as_slice()
        {
            area.pro = vec![MI::St(*r, false, Addr::Post(Reg::I(7), Reg::M(7)))];
        }
    }
    let mut epi = restore_code(&area.restore, st);
    epi.extend(return_code(mf, sv));
    (area.pro, epi)
}

// TRLC-LINKS: REQ-TC-052
/// A slot address in the frame layout.
fn fix_slot(mi: &mut MI, layout: &Layout) {
    match mi {
        MI::Multi(v) => v.iter_mut().for_each(|p| fix_slot(p, layout)),
        MI::Ld(_, _, a) | MI::St(_, _, a) => {
            if let Addr::Slot(s, w) = a {
                let (b, o) = layout.slot[*s as usize];
                *a = Addr::Off(b, o + *w);
            }
        }
        _ => {}
    }
}

// TRLC-LINKS: REQ-TC-052
/// A call followed by the two linkage stores of its delay slots, R2 and the PC
/// (docs/abi.md).
fn push_call(out: &mut Vec<MI>, s: MI) {
    out.push(s);
    out.push(MI::St(Reg::R(2), false, Addr::Post(Reg::I(7), Reg::M(7))));
    out.push(MI::St(
        Reg::Sys(Sys::Pc),
        false,
        Addr::Post(Reg::I(7), Reg::M(7)),
    ));
}

// TRLC-LINKS: REQ-TC-052
/// One instruction of the body with its slot addresses, returns, calls and register
/// markers expanded.
fn expand_inst(mut mi: MI, (layout, epi): (&Layout, &[MI]), out: &mut Vec<MI>) {
    fix_slot(&mut mi, layout);
    match mi {
        MI::SlotAddr(d, s, w) => {
            let (b, o) = layout.slot[s as usize];
            out.push(MI::Modify(d, b, o + w));
        }
        MI::Ret => out.extend(epi.iter().cloned()),
        MI::Call(s) => push_call(out, MI::Call(s)),
        MI::CallInd(r) => {
            out.push(MI::Mov(None, Reg::R(2), Reg::I(6)));
            out.push(MI::Mov(None, Reg::I(6), Reg::I(7)));
            push_call(out, MI::JumpInd(Reg::M(13), r, true));
        }
        MI::Use(_) | MI::Def(_) => {}
        m => out.push(m),
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-140, REQ-TC-456
/// Lays out the frame and expands `Ret`, `Call`, `CallInd`, slot addresses.
pub fn finish(mf: &mut MFunc, used: &BTreeSet<Reg>) {
    let used = &px_halves(used);
    let sv = plan_saves(mf, used);
    mf.frame_saves = sv.saved.clone();
    let nsaved = sv.words();
    // Hot slots first in the two imm6 windows, or creation order (plan_frame).
    let layout = plan_frame(mf, nsaved);
    for f in &mut mf.fstreams {
        f.at = Some(layout.slot[f.slot as usize]);
    }
    let below = nsaved + mf.slots.iter().sum::<u32>() + mf.out_args;
    let (pro, epi) = frame_code(mf, &sv, (below, layout.save_top));
    let old = std::mem::take(&mut mf.insts);
    let mut out = Vec::with_capacity(old.len() + pro.len() + 8);
    out.extend(pro);
    for mi in old {
        expand_inst(mi, (&layout, &epi), &mut out);
    }
    mf.insts = out;
}

#[cfg(test)]
mod layout_tests {
    use super::*;
    use crate::mir::{Cc, Imm};

    /// A function with `n` one-word slots: slot k stored once at the entry, then a loop
    /// (label 1 .. conditional jump back) that loads the slots in `hot` and stores them.
    // TRLC-LINKS: REQ-TC-053, REQ-TC-140
    fn func(n: u32, hot: &[u32], out_args: u32) -> MFunc {
        let mut insts = Vec::new();
        for k in 0..n {
            insts.push(MI::St(Reg::R(4), false, Addr::Slot(k, 0)));
        }
        insts.push(MI::Label(1));
        for k in hot {
            insts.push(MI::Ld(Reg::R(4), false, Addr::Slot(*k, 0)));
            insts.push(MI::St(Reg::R(4), false, Addr::Slot(*k, 0)));
        }
        insts.push(MI::Jump(Some(Cc::Ne), 1, false));
        for k in 0..n {
            insts.push(MI::Ld(Reg::R(4), false, Addr::Slot(k, 0)));
        }
        insts.push(MI::Ret);
        MFunc {
            name: "f".into(),
            insts,
            slots: vec![1; n as usize],
            out_args,
            ..Default::default()
        }
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-140
    /// Every word of the frame (save area and slots) exactly once, as an offset from I6.
    fn words(l: &Layout, mf: &MFunc, nsaved: u32) -> Vec<i32> {
        let below = (nsaved + mf.slots.iter().sum::<u32>() + mf.out_args) as i32;
        let mut v: Vec<i32> = (0..nsaved as i32).map(|k| -l.save_top - k).collect();
        for (s, (b, o)) in l.slot.iter().enumerate() {
            let at = if *b == Reg::I(7) { o - 2 - below } else { *o };
            v.extend((0..mf.slots[s] as i32).map(|w| at + w));
        }
        v.sort();
        v
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-140
    #[test]
    fn small_frames_keep_the_old_layout() {
        assert!(hot_layout(&func(20, &[19], 0), 11).is_none());
        assert!(hot_layout(&func(20, &[19], 0), 12).is_some());
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-140
    #[test]
    fn hot_slots_go_into_the_windows() {
        let hot: Vec<u32> = (40..80).collect();
        let mf = func(90, &hot, 3);
        let l = hot_layout(&mf, 5).unwrap();
        // The frame is a permutation of I6-2 .. I6-1-(5+90).
        assert_eq!(words(&l, &mf, 5), (-96..=-2).collect::<Vec<_>>());
        let near = |(b, o): (Reg, i32)| match b {
            Reg::I(6) => (-32..=-2).contains(&o),
            _ => (4..=31).contains(&o),
        };
        // 31 + 28 window words: 40 hot slots all near, then the colder ones partly.
        assert!(hot.iter().all(|s| near(l.slot[*s as usize])), "{:?}", l);
        assert_eq!(l.save_top, 33);
        assert_eq!(l.slot.iter().filter(|x| near(**x)).count(), 59);
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-140
    #[test]
    fn address_taken_slots_stay_out() {
        let mut mf = func(40, &[0, 1, 2], 0);
        mf.insts.insert(0, MI::SlotAddr(Reg::I(4), 1, 0));
        let l = hot_layout(&mf, 0).unwrap();
        assert_eq!(l.slot[0], (Reg::I(6), -2));
        assert!(
            l.slot[1].0 == Reg::I(6) && l.slot[1].1 < -32,
            "{:?}",
            l.slot[1]
        );
    }

    // TRLC-LINKS: REQ-TC-142
    #[test]
    fn slots_live_apart_share() {
        // Slot 0 lives from its store to its load, then slot 1, then slot 2 overlaps 1.
        let st = |s| MI::St(Reg::R(4), false, Addr::Slot(s, 0));
        let ld = |s| MI::Ld(Reg::R(4), false, Addr::Slot(s, 0));
        let mut mf = MFunc {
            name: "f".into(),
            insts: vec![st(0), ld(0), st(1), st(2), ld(1), ld(2), ld(3), MI::Ret],
            slots: vec![1, 1, 1, 1],
            ..Default::default()
        };
        let clash = slot_interference(&mf, &BTreeSet::new());
        assert!(clash.contains(&(1, 2)));
        assert!(!clash.contains(&(0, 1)) && !clash.contains(&(0, 2)));
        // Slot 3 is read before any store: live on entry, so it clashes with nothing
        // stored... except what is live with it (everything up to its load).
        assert!(clash.contains(&(0, 3)) && clash.contains(&(1, 3)));
        share_slots(&mut mf);
        assert_eq!(mf.slots.len(), 3);
        let ids: Vec<u32> = mf
            .insts
            .iter()
            .filter_map(|m| match m {
                MI::St(_, _, Addr::Slot(s, _)) | MI::Ld(_, _, Addr::Slot(s, _)) => Some(*s),
                _ => None,
            })
            .collect();
        assert_eq!(ids[0], ids[2], "slots 0 and 1 share: {:?}", ids);
        assert_ne!(ids[2], ids[3]);
    }

    // TRLC-LINKS: REQ-TC-142
    #[test]
    fn a_loop_keeps_its_slots_live() {
        // Slot 0 is stored before the loop and loaded in it: live around the back edge, so
        // the slot stored and loaded inside the loop clashes with it.
        let mf = MFunc {
            name: "f".into(),
            insts: vec![
                MI::St(Reg::R(4), false, Addr::Slot(0, 0)),
                MI::Label(1),
                MI::St(Reg::R(5), false, Addr::Slot(1, 0)),
                MI::Ld(Reg::R(4), false, Addr::Slot(1, 0)),
                MI::Ld(Reg::R(4), false, Addr::Slot(0, 0)),
                MI::Jump(Some(Cc::Ne), 1, false),
                MI::Li(Reg::R(0), Imm::Num(0)),
                MI::Ret,
            ],
            slots: vec![1, 1],
            ..Default::default()
        };
        assert!(slot_interference(&mf, &BTreeSet::new()).contains(&(0, 1)));
    }

    // TRLC-LINKS: REQ-TC-142
    #[test]
    fn slot_sharing_triggers_when_saves_plus_slots_exceed_window() {
        // 20 disjoint 1-word slots (<= WINDOW alone), but with 16 saved registers
        // nsaved + slots == 36 > WINDOW so plan_frame must share them down to 1 slot.
        let mut insts = Vec::new();
        for s in 0..20u32 {
            insts.push(MI::St(Reg::R(4), false, Addr::Slot(s, 0)));
            insts.push(MI::Ld(Reg::R(4), false, Addr::Slot(s, 0)));
        }
        insts.push(MI::Ret);
        let mut mf = MFunc {
            name: "f".into(),
            insts,
            slots: vec![1; 20],
            ..Default::default()
        };
        let _layout = plan_frame(&mut mf, 16);
        assert_eq!(
            mf.slots.len(),
            1,
            "disjoint slots should share: {:?}",
            mf.slots
        );
    }
}

/// Instructions between the return-address load and the return jump that hide its DAG-load
/// stall: four on SHARC+ (PRM table 4-40 row 3), two on ADSP-2146x (PGR 4-111).
const RETURN_LEAD_SHARC_PLUS: usize = 4;
const RETURN_LEAD_2146X: usize = 2;

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// Use the free ALU of the first push to clear a register. The push reads the old
/// value, and no flags are live on entry to an ordinary C function. Cross only
/// independent immediate loads, never a label, mode change or other computation.
pub(crate) fn pack_entry_zero(mf: &mut MFunc) {
    use crate::mir::{Comp, Op2};
    let Some(push @ MI::St(Reg::R(_), false, Addr::Post(Reg::I(7), Reg::M(7)))) = mf.insts.first()
    else {
        return;
    };
    let assembly = |m: &MI| matches!(m, MI::Raw(_) | MI::Asm(_));
    if mf.interrupt || mf.fast_interrupt || mf.insts.iter().any(assembly) {
        return;
    }
    let Some((k, r)) = first_zero(&mf.insts[1..]) else {
        return;
    };
    let zero = MI::Comp(None, Comp::Op2(Op2::Xor, r, r, r));
    if let Some(parts) = crate::bundle::realize(mf, &[zero, push.clone()]) {
        mf.insts[0] = MI::Multi(parts);
        mf.insts.remove(1 + k);
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-456
/// The first data register that the immediate loads at the start of `code` clear, before any
/// other load of it, and the index of that load.
fn first_zero(code: &[MI]) -> Option<(usize, Reg)> {
    let mut written = BTreeSet::new();
    code.iter()
        .map_while(|m| match m {
            MI::Li(r @ (Reg::R(_) | Reg::I(_) | Reg::M(_)), imm) => Some((*r, imm)),
            _ => None,
        })
        .enumerate()
        .filter(|(_, (r, _))| written.insert(*r))
        .find(|(_, (r, imm))| matches!((r, imm), (Reg::R(_), Imm::Num(0))))
        .map(|(k, (r, _))| (k, r))
}

// TRLC-LINKS: REQ-TC-171, REQ-TC-620
/// Moves the return-address load `I12 = DM(-1, I6)` of each return ahead of its
/// `JUMP (M14, I12) (DB)` to hide the DAG-load stall (up to 4 instructions on SHARC+, 2 on
/// 2146x). Also hoists `I12 = DM(-1, I6)` across pure store-free instructions preceding a
/// conditional branch into a return block when `I12` is unused elsewhere in the function.
pub fn hoist_return_address(mf: &mut MFunc) {
    let data = if crate::target::five_stage() {
        crate::slotfill::data_bases(mf)
    } else {
        BTreeMap::new()
    };
    let want = if crate::target::cpu().has_dp() {
        RETURN_LEAD_SHARC_PLUS
    } else {
        RETURN_LEAD_2146X
    };
    let returns: Vec<usize> = (1..mf.insts.len())
        .filter(|&k| is_return(&mf.insts[k - 1..=k]))
        .collect();
    for k in returns {
        let lead = (1..=want.min(k - 1))
            .take_while(|&d| may_pass(&mf.insts, k - 1 - d, &data))
            .count();
        let ld = mf.insts.remove(k - 1);
        mf.insts.insert(k - 1 - lead, ld);
    }
    hoist_return_before_branch(mf, want);
}

// TRLC-LINKS: REQ-TC-620
/// `I12 = DM(-1, I6)`: the return-address load.
fn is_ret_load(mi: &MI) -> bool {
    matches!(mi, MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1)))
}

// TRLC-LINKS: REQ-TC-620
/// `JUMP (M14, I12) (DB)`: the indirect return jump.
fn is_ret_jump(mi: &MI) -> bool {
    matches!(mi, MI::JumpInd(Reg::M(14), Reg::I(12), true))
}

// TRLC-LINKS: REQ-TC-620
/// Whether `mi` references `I12` outside a return-address load or indirect return jump.
fn touches_i12_non_ret(mi: &MI) -> bool {
    if is_ret_load(mi) || is_ret_jump(mi) {
        return false;
    }
    let (d, u) = mi.defs_uses();
    d.contains(&Reg::I(12)) || u.contains(&Reg::I(12))
}

// TRLC-LINKS: REQ-TC-620
/// Whether `mf` never uses `I12` except for return-address loads and indirect return jumps
/// (and has no calls, inline asm, raw asm, or interrupt prologue/epilogue).
fn i12_reserved_for_return(mf: &MFunc) -> bool {
    if mf.interrupt || mf.fast_interrupt {
        return false;
    }
    mf.insts.iter().all(|m| {
        let opaque = matches!(
            m,
            MI::Call(..) | MI::CallInd(..) | MI::Asm(..) | MI::Raw(..) | MI::Rti
        );
        !opaque && !touches_i12_non_ret(m)
    })
}

// TRLC-LINKS: REQ-TC-620
/// Position of the `JUMP (M14, I12) (DB)` immediately after `Label(l); I12 = DM(-1, I6)`,
/// if `l` begins a return sequence that starts with the unhoisted return-address load.
fn return_jump_after_label(insts: &[MI], l: u32) -> Option<usize> {
    let pos = insts
        .iter()
        .position(|m| matches!(m, MI::Label(x) if *x == l))?;
    let mut i = pos + 1;
    while i < insts.len() && matches!(insts[i], MI::Label(_) | MI::Loc(..)) {
        i += 1;
    }
    (i + 1 < insts.len() && is_return(&insts[i..=i + 1])).then_some(i + 1)
}

// TRLC-LINKS: REQ-TC-620
/// Hoists `I12 = DM(-1, I6)` across up to `want` store-free, mode-free instructions before
/// a conditional jump into `L: I12 = DM(-1, I6); JUMP (M14, I12) (DB)`, retargeting that
/// jump to a fresh label right after `I12 = DM(-1, I6)` while keeping the original reload
/// at `L` intact for all other paths.
fn hoist_return_before_branch(mf: &mut MFunc, want: usize) {
    if !i12_reserved_for_return(mf) {
        return;
    }
    let Some((br_idx, target, lead)) = find_hoistable_ret_branch(&mf.insts, want) else {
        return;
    };
    let Some(jump_idx) = return_jump_after_label(&mf.insts, target) else {
        return;
    };
    let loaded = mf.new_label();
    if let MI::Jump(Some(cc), _, false) = mf.insts[br_idx] {
        mf.insts[br_idx] = MI::Jump(Some(cc), loaded, false);
    }
    let insert_at = br_idx - lead;
    let load = MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1));
    if jump_idx > insert_at {
        mf.insts.insert(jump_idx, MI::Label(loaded));
        mf.insts.insert(insert_at, load);
    } else {
        mf.insts.insert(insert_at, load);
        mf.insts.insert(jump_idx, MI::Label(loaded));
    }
}

// TRLC-LINKS: REQ-TC-620
/// Finds a post-loop conditional branch into an unhoisted return block preceded by at least
/// 2 safe instructions that `I12 = DM(-1, I6)` may pass.
fn find_hoistable_ret_branch(insts: &[MI], want: usize) -> Option<(usize, u32, usize)> {
    let min_k = insts
        .iter()
        .rposition(|m| matches!(m, MI::Do(..)))
        .map_or(0, |d| d + 1);
    for (k, mi) in insts.iter().enumerate().skip(min_k) {
        let MI::Jump(Some(_), target, false) = *mi else {
            continue;
        };
        if return_jump_after_label(insts, target).is_none() {
            continue;
        }
        let lead = (1..=want.min(k))
            .take_while(|&d| may_pass(insts, k - d, &BTreeMap::new()))
            .count();
        if lead >= 2 {
            return Some((k, target, lead));
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-171
/// `I12 = DM(-1, I6); JUMP (M14, I12) (DB)`: a return (docs/abi.md).
fn is_return(w: &[MI]) -> bool {
    let load = matches!(w[0], MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1)));
    load && matches!(w[1], MI::JumpInd(Reg::M(14), Reg::I(12), true))
}

// TRLC-LINKS: REQ-TC-171
/// Whether the return-address load may move above `insts[j]`: a simple instruction (or
/// bundle of them) that neither touches I12 nor writes I6 or memory (other than non-return
/// frame slots or proven global objects), and is not in the delay slots of a branch.
fn may_pass(insts: &[MI], j: usize, data: &BTreeMap<Reg, bool>) -> bool {
    let slot = (1..=2).any(|d| j >= d && insts[j - d].is_branch());
    if slot || ends_loop(insts, j) {
        return false;
    }
    simple(&insts[j]) && leaves_return_alone(&insts[j], data)
}

// TRLC-LINKS: REQ-TC-171
/// Whether `insts[j]` is the last instruction of a hardware loop: a DO's end label stands
/// right before it (pseudo instructions aside; `peep::finish_loops`). An instruction moved
/// above it would take its place at the loop end and push it out of the loop.
fn ends_loop(insts: &[MI], j: usize) -> bool {
    let pseudo = |m: &MI| matches!(m, MI::Label(_) | MI::Use(_) | MI::Def(_) | MI::Loc(..));
    let names_loop = |l: u32| insts.iter().any(|m| matches!(m, MI::Do(_, x) if *x == l));
    insts[..j]
        .iter()
        .rev()
        .take_while(|m| pseudo(m))
        .any(|m| matches!(m, MI::Label(l) if names_loop(*l)))
}

// TRLC-LINKS: REQ-TC-171
/// A simple instruction or a bundle of them (crate::sched::straight_op).
fn simple(mi: &MI) -> bool {
    match mi {
        MI::Multi(v) => v.iter().all(crate::sched::straight_op),
        m => crate::sched::straight_op(m),
    }
}

// TRLC-LINKS: REQ-TC-620
/// Whether `mi` performs any store that could alias the return-address word `DM(-1, I6)`.
fn may_store_return_word(mi: &MI, data: &BTreeMap<Reg, bool>) -> bool {
    match mi {
        MI::St(_, _, Addr::Off(Reg::I(6), off)) | MI::StC(_, _, Addr::Off(Reg::I(6), off)) => {
            *off == -1
        }
        MI::St(_, _, Addr::Post(i, _) | Addr::PostImm(i, _) | Addr::Off(i, _)) => {
            !data.contains_key(i)
        }
        MI::St(..) | MI::StC(..) => true,
        MI::Multi(v) => v.iter().any(|m| may_store_return_word(m, data)),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-171, REQ-TC-620
/// `mi` neither touches I12 nor writes I6 or any memory location that may alias `DM(-1, I6)`.
fn leaves_return_alone(mi: &MI, data: &BTreeMap<Reg, bool>) -> bool {
    let (defs, uses) = mi.defs_uses();
    let i12 = defs.iter().chain(&uses).any(|r| *r == Reg::I(12));
    !i12 && !defs.contains(&Reg::I(6)) && !may_store_return_word(mi, data)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sharc_isa::target::Cpu;

    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    #[test]
    fn hot_register_loop_avoids_frame_calls_only_for_a_single_exit() {
        let used = BTreeSet::from([Reg::R(3), Reg::R(9), Reg::R(15)]);
        let kernel = MFunc {
            compact_calls: true,
            insts: vec![MI::Do(Reg::R(4), 1), MI::Label(1), MI::Nop, MI::Ret],
            ..MFunc::default()
        };
        let shared = |mut f: MFunc| {
            crate::target::with(Cpu::Adsp2137x, || finish(&mut f, &used));
            f.insts.iter().any(|m| matches!(m, MI::SaveRegs(_)))
        };
        assert!(!shared(kernel.clone()));
        let mut cold = kernel.clone();
        cold.compact_calls = false;
        cold.opt_size = true;
        assert!(shared(cold));
        let mut two_exits = kernel;
        two_exits.insts.push(MI::Ret);
        assert!(shared(two_exits));
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-456
    /// A DAG1 register goes through R2 both ways (four instructions by default), any other
    /// one is stored and loaded directly (two).
    #[test]
    fn save_restore_costs() {
        let costs = [
            (Reg::R(3), 2),
            (Reg::M(9), 2),
            (Reg::I(9), 2),
            (Reg::M(1), 4),
            (Reg::I(3), 4),
        ];
        for (r, cost) in costs {
            assert_eq!(save_restore_cost(r), cost, "{r:?}");
        }
    }

    // TRLC-LINKS: REQ-TC-171
    fn ld(r: Reg, off: i32) -> MI {
        MI::Ld(r, false, Addr::Off(Reg::I(6), off))
    }

    // TRLC-LINKS: REQ-TC-171
    /// The return-address load moves four instructions ahead of the jump on SHARC+, not past
    /// a write of I12 or I6, a label or a branch's delay slots; the 2146x keeps the epilogue.
    #[test]
    fn return_address_hoist() {
        let ret = [
            ld(Reg::I(12), -1),
            MI::JumpInd(Reg::M(14), Reg::I(12), true),
            ld(Reg::R(5), -3),
            MI::Rframe,
        ];
        let body = |pre: Vec<MI>| {
            let mut insts = pre;
            insts.extend(ret.iter().cloned());
            MFunc {
                insts,
                ..MFunc::default()
            }
        };
        let restores: Vec<MI> = (2..8).map(|k| ld(Reg::R(k as u8), -2 - k)).collect();
        let mut f = body(restores.clone());
        crate::target::with(Cpu::Adsp2156x, || hoist_return_address(&mut f));
        assert_eq!(f.insts[2], ret[0]);
        assert_eq!(f.insts[7], ret[1]);
        let mut old = body(restores.clone());
        crate::target::with(Cpu::Adsp2146x, || hoist_return_address(&mut old));
        assert_eq!(old.insts[4], ret[0]);
        assert_eq!(old.insts[7], ret[1]);
        let barrier = vec![
            MI::Label(1),
            ld(Reg::R(3), -2),
            MI::Mov(None, Reg::I(12), Reg::R(3)),
            ld(Reg::R(4), -3),
        ];
        let mut g = body(barrier);
        crate::target::with(Cpu::Adsp2156x, || hoist_return_address(&mut g));
        assert_eq!(g.insts[3], ret[0], "stops below the I12 write");
        let slots = vec![MI::Jump(None, 1, true), MI::Nop, MI::Nop, ld(Reg::R(3), -2)];
        let mut h = body(slots);
        crate::target::with(Cpu::Adsp2156x, || hoist_return_address(&mut h));
        assert_eq!(h.insts[3], ret[0], "not into delay slots");

        // A post-modified global output cannot overwrite the saved return PC. A
        // pointer received from the caller has no such proof.
        let output = Reg::I(13);
        let store = MI::St(Reg::R(1), true, Addr::PostImm(output, 1));
        for cpu in [Cpu::Adsp2137x, Cpu::Adsp21489] {
            let mut global = body(vec![
                MI::Li(output, Imm::Sym("_out".into(), 0)),
                ld(Reg::R(5), -2),
                store.clone(),
            ]);
            global.data_syms.insert("_out".into(), false);
            crate::target::with(cpu, || hoist_return_address(&mut global));
            assert_eq!(global.insts[1], ret[0]);
            let mut unknown = body(vec![MI::Mov(None, output, Reg::R(4)), store.clone()]);
            crate::target::with(cpu, || hoist_return_address(&mut unknown));
            assert_eq!(unknown.insts[2], ret[0]);
        }
    }

    // TRLC-LINKS: REQ-TC-171
    /// The load does not pass a hardware loop's last instruction (the instruction after the
    /// DO's end label): it would become the loop end and push that instruction out of the
    /// loop (sim sharcplus_mem far_code.c `l2_poly`: `R1 = R1 + 1` left the loop).
    #[test]
    fn return_address_stays_out_of_a_loop_end() {
        let incr = MI::Mov(None, Reg::R(1), Reg::R(2));
        let mut f = MFunc {
            insts: vec![
                MI::Do(Reg::R(2), 7),
                MI::Mov(None, Reg::R(0), Reg::R(3)),
                MI::Label(7),
                incr,
                ld(Reg::I(12), -1),
                MI::JumpInd(Reg::M(14), Reg::I(12), true),
                MI::Rframe,
            ],
            ..MFunc::default()
        };
        let before = f.insts.clone();
        crate::target::with(Cpu::Adsp2156x, || hoist_return_address(&mut f));
        assert_eq!(f.insts, before);
    }

    // TRLC-LINKS: REQ-TC-620
    /// Hoists `I12 = DM(-1, I6)` across pure store-free ALU instructions preceding a
    /// conditional jump into a return block, while leaving the reload intact after a store.
    #[test]
    fn hoist_return_before_branch_skips_reload() {
        let mut mf = MFunc {
            insts: vec![
                MI::Label(1),
                MI::Li(Reg::R(1), Imm::Num(1)),
                MI::Mov(None, Reg::R(2), Reg::R(1)),
                MI::Jump(Some(crate::mir::Cc::Eq), 2, false),
                MI::St(Reg::R(0), false, Addr::PostImm(Reg::I(4), 1)),
                MI::Label(2),
                ld(Reg::I(12), -1),
                MI::JumpInd(Reg::M(14), Reg::I(12), true),
                MI::Nop,
                MI::Rframe,
            ],
            ..MFunc::default()
        };
        crate::target::with(Cpu::Adsp2146x, || hoist_return_address(&mut mf));
        assert_eq!(mf.insts[1], ld(Reg::I(12), -1));
        assert!(matches!(mf.insts[4], MI::Jump(Some(crate::mir::Cc::Eq), l, false) if l != 2));
        assert_eq!(mf.insts[7], ld(Reg::I(12), -1));
        assert!(matches!(mf.insts[8], MI::Label(l) if l != 2));
    }
}
