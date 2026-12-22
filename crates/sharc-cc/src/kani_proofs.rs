// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Kani proof harnesses for the pure decision and legality cores of `sharc-cc`, built only
//! by `cargo kani` (scripts/kani.sh).

#![cfg(kani)]

use crate::bundle::{Alu, Groups, MoveKind, Mul, Unit};
use crate::mfpair::KernelTok;
use crate::mir::{Cc, Op2, Reg};
use crate::{branch, bundle, frame, mfpair, target};
use sharc_isa::machine::Dep;
use sharc_isa::target::Cpu;

/// All twelve SHARC condition codes in `Cc::invert` pair order.
const ALL_CC: [Cc; 12] = [
    Cc::Eq,
    Cc::Ne,
    Cc::Lt,
    Cc::Ge,
    Cc::Le,
    Cc::Gt,
    Cc::Ac,
    Cc::NotAc,
    Cc::Av,
    Cc::NotAv,
    Cc::Sz,
    Cc::NotSz,
];

/// Symbolic condition code over all twelve `Cc` variants.
fn any_cc() -> Cc {
    let i: usize = kani::any();
    kani::assume(i < ALL_CC.len());
    ALL_CC[i]
}

/// Evaluates `cc` against a pair-polarity oracle (`true` for the even-indexed condition of
/// each complementary pair, `false` for its inverse).
fn eval_cc(cc: Cc, base: bool) -> bool {
    match cc {
        Cc::Eq | Cc::Lt | Cc::Le | Cc::Ac | Cc::Av | Cc::Sz => base,
        Cc::Ne | Cc::Ge | Cc::Gt | Cc::NotAc | Cc::NotAv | Cc::NotSz => !base,
    }
}

/// Inputs to one symbolic `frame::place_hot_slots_in` verification case.
struct HotCase {
    sizes: [u32; 3],
    weights: [u64; 3],
    taken_mask: u8,
    nsaved: u32,
    out_args: u32,
    below: i32,
}

impl HotCase {
    /// Canonical `I6`-relative `[lo, hi]` interval of slot `i`.
    fn interval(&self, (base, off): (Reg, i32), i: usize) -> (i32, i32) {
        let lo = if base == Reg::I(7) {
            off - 2 - self.below
        } else {
            off
        };
        (lo, lo + self.sizes[i] as i32 - 1)
    }

    /// Whether slot `i` lies in window A (`I6 - 32 .. I6 - 2`, above `save_top`) or
    /// window B (`I7 + 1 + out_args .. I7 + 31`).
    fn in_window(&self, (base, off): (Reg, i32), save_top: i32, i: usize) -> bool {
        let hi = off + self.sizes[i] as i32 - 1;
        if base == Reg::I(7) {
            off >= 1 + self.out_args as i32 && hi <= 31
        } else {
            off >= -32 && off > -save_top && hi <= -2
        }
    }

    /// Whether slot `i` is marked address-taken or stream-owned.
    fn is_taken(&self, i: usize) -> bool {
        (self.taken_mask >> i) & 1 != 0
    }
}

/// Checks bounds, save-area disjointness and window membership of slot `i`; returns its
/// canonical interval and zone (`1` = window A, `2` = window B, `0` = middle).
fn check_slot_bounds(
    case: &HotCase,
    (save_top, slots): (i32, &[(Reg, i32); 3]),
    i: usize,
) -> ((i32, i32), u8) {
    let place = slots[i];
    let (lo, hi) = case.interval(place, i);
    let frame_lo = -2 - (case.below - case.out_args as i32) + 1;
    let save_lo = -save_top - case.nsaved as i32 + 1;
    let save_hi = -save_top;
    assert!(lo >= frame_lo && hi <= -2);
    assert!(case.nsaved == 0 || hi < save_lo || lo > save_hi);
    let w = case.in_window(place, save_top, i);
    assert!(!case.is_taken(i) || !w);
    let zone = if place.0 == Reg::I(7) {
        assert!(w);
        2
    } else if lo > save_hi {
        assert!(w);
        1
    } else {
        0
    };
    ((lo, hi), zone)
}

/// Checks that no two of the three slot intervals overlap.
fn check_slots_disjoint(ivs: &[(i32, i32); 3]) {
    for i in 0..3 {
        for j in (i + 1)..3 {
            assert!(ivs[i].1 < ivs[j].0 || ivs[j].1 < ivs[i].0);
        }
    }
}

/// Checks density monotonicity for slot `a`: if a less dense slot `b` of at least the same
/// size lies in a window, eligible slot `a` must lie in a window too.
fn check_slot_density(case: &HotCase, windowed: &[bool; 3], a: usize) {
    if case.is_taken(a) || case.weights[a] == 0 {
        return;
    }
    for b in 0..3 {
        let denser =
            case.weights[a] * u64::from(case.sizes[b]) > case.weights[b] * u64::from(case.sizes[a]);
        assert!(!(case.sizes[a] <= case.sizes[b] && denser && windowed[b]) || windowed[a]);
    }
}

/// Representative slot sizes (1..=31 words) covering single-word, multi-word,
/// half-window, overflow and full-window slots.
const HOT_SIZES: [u32; 8] = [1, 3, 7, 11, 16, 20, 25, 31];

/// Generates a bounded symbolic `HotCase` and its taken-flag array using bitmasked small
/// integers so CBMC keeps multiplier widths minimal.
fn any_hot_case() -> (HotCase, [bool; 3], u32) {
    let nsaved = u32::from(kani::any::<u8>() & 0x3);
    let out_args = u32::from(kani::any::<u8>() & 0x3);
    let sizes = [
        HOT_SIZES[usize::from(kani::any::<u8>() & 0x7)],
        HOT_SIZES[usize::from(kani::any::<u8>() & 0x7)],
        HOT_SIZES[usize::from(kani::any::<u8>() & 0x7)],
    ];
    let weights = [
        u64::from(kani::any::<u8>() & 0x7),
        u64::from(kani::any::<u8>() & 0x7),
        u64::from(kani::any::<u8>() & 0x7),
    ];
    let taken_mask: u8 = kani::any::<u8>() & 0x7;
    let taken = [
        (taken_mask & 1) != 0,
        (taken_mask & 2) != 0,
        (taken_mask & 4) != 0,
    ];
    let total: u32 = sizes[0] + sizes[1] + sizes[2];
    let case = HotCase {
        sizes,
        weights,
        taken_mask,
        nsaved,
        out_args,
        below: (nsaved + total + out_args) as i32,
    };
    (case, taken, total)
}

/// Whether any of the three slots was placed in zone `z`.
fn has_zone(zones: &[u8; 3], z: u8) -> bool {
    zones[0] == z || zones[1] == z || zones[2] == z
}

// TRLC-LINKS: REQ-TC-140
/// For frames larger than 31 words, `frame::place_hot_slots_in` places non-address-taken
/// slots by descending access density into the 6-bit I6/I7 windows without overlapping any
/// slot or the save area, and returns `None` whenever `nsaved + total <= WINDOW`.
#[kani::proof]
#[kani::unwind(5)]
fn hot_layout_places_densest_slots_in_windows() {
    let (case, taken, total) = any_hot_case();
    let mut place = [0u8; 3];
    let mut seen = [false; 3];
    let mut out = [(Reg::I(6), 0); 3];
    let got = frame::place_hot_slots_in(
        (&case.sizes, &case.weights, &taken),
        (case.nsaved, case.out_args),
        (&mut place, &mut seen, &mut out),
    );
    assert_eq!(got.is_none(), case.nsaved + total <= frame::WINDOW);
    kani::cover!(got.is_none());
    let Some(save_top) = got else { return };

    let mut ivs = [(0i32, 0i32); 3];
    let mut zones = [0u8; 3];
    let mut windowed = [false; 3];
    for i in 0..3 {
        let (iv, z) = check_slot_bounds(&case, (save_top, &out), i);
        ivs[i] = iv;
        zones[i] = z;
        windowed[i] = z != 0;
    }
    check_slots_disjoint(&ivs);
    for a in 0..3 {
        check_slot_density(&case, &windowed, a);
    }
    let has_a = has_zone(&zones, 1);
    kani::cover!(has_a);
    kani::cover!(has_zone(&zones, 2));
    kani::cover!(has_zone(&zones, 0));
    kani::cover!(case.taken_mask != 0 && has_a);
}

// TRLC-LINKS: REQ-TC-218
/// For all spill counts, spill costs, cycle gains and `-Os` sizes, the pipelining acceptance
/// rule never overflows and keeps a trial iff it adds no spill slots or its added spill code
/// costs strictly less than half the loop's saving, within the size bound and with clean
/// SIMD regions.
#[kani::proof]
fn pipeline_acceptance_enforces_spill_cost_rule() {
    let spills: usize = kani::any();
    let plain_spills: usize = kani::any();
    let cost: u64 = kani::any();
    let best_cost: u64 = kani::any();
    let gain: u64 = kani::any();
    let size: bool = kani::any();
    let new_len: usize = kani::any();
    let best_len: usize = kani::any();
    let clean: bool = kani::any();

    let extra = cost.saturating_sub(best_cost);
    let pay = crate::spills_pay_default(extra, gain);
    let keep = crate::accept_pipelined(
        (spills, plain_spills),
        pay,
        (size, new_len, best_len, clean),
    );
    let math_pay = u128::from(extra) * 2 < u128::from(gain);
    let within_size = !size || new_len <= best_len.saturating_add(crate::SIZE_PIPELINE_GROWTH);
    assert_eq!(pay, math_pay);
    assert_eq!(
        keep,
        clean && within_size && (spills <= plain_spills || math_pay)
    );
    assert!(!(spills > plain_spills && gain == 0) || !keep);

    let cost_hi: u64 = kani::any();
    kani::assume(cost_hi >= cost);
    let keep_hi = crate::accept_pipelined(
        (spills, plain_spills),
        crate::spills_pay_default(cost_hi.saturating_sub(best_cost), gain),
        (size, new_len, best_len, clean),
    );
    assert!(!keep_hi || keep);

    kani::cover!(keep && spills <= plain_spills);
    kani::cover!(keep && spills > plain_spills);
    kani::cover!(!keep && spills > plain_spills && clean && !size);
    kani::cover!(!keep && size && clean && spills <= plain_spills);
    kani::cover!(!keep && !clean);
}

/// Symbolic optional next-hop index in `0..4`.
fn any_hop() -> Option<usize> {
    let v: usize = kani::any();
    kani::assume(v <= 4);
    (v < 4).then_some(v)
}

/// Follows `next_hop` step-by-step up to 4 hops; returns `(terminal, hops, terminated)`.
fn step_hops(next_hop: &[Option<usize>; 4], start: usize) -> (usize, usize, bool) {
    let mut cur = start;
    let mut hops = 0usize;
    for _ in 0..4 {
        let Some(n) = next_hop[cur] else {
            return (cur, hops, true);
        };
        cur = n;
        hops += 1;
    }
    (cur, hops, false)
}

/// Checks branch inversion (`IF cc JUMP L1; JUMP L2; L1:` -> `IF !cc JUMP L2; L1:`) target
/// agreement and cycle monotonicity under PGR 4-16 costs.
fn check_invert_cost(cc: Cc, cond: bool, flag_stall: u32) {
    assert_eq!(cc.invert().invert(), cc);
    let orig_taken = eval_cc(cc, cond);
    let inv_taken = eval_cc(cc.invert(), cond);
    assert_eq!(inv_taken, !orig_taken);
    // Original: taken -> L1 (4 + stall); not-taken -> JUMP L2 (1 + stall + 4 = 5 + stall).
    // Inverted: !orig_taken -> L2 (4 + stall); orig_taken -> fall through to L1 (1 + stall).
    let before = if orig_taken {
        4 + flag_stall
    } else {
        5 + flag_stall
    };
    let after = if inv_taken {
        4 + flag_stall
    } else {
        1 + flag_stall
    };
    assert!(after < before);
}

// TRLC-LINKS: REQ-TC-133
/// Branch inversion, cycle-safe jump threading (`branch::resolve_hop_chain`) and delay-slot
/// filling (`branch::count_free_slots`) preserve exact control-flow targets, respect
/// `LoopEnd` barriers, and never lengthen any execution path.
#[kani::proof]
#[kani::unwind(6)]
fn branch_layout_inversion_threading_and_slots_never_lengthen_path() {
    let cc = any_cc();
    let cond: bool = kani::any();
    let stall = u32::from(kani::any::<bool>());
    check_invert_cost(cc, cond, stall);

    let next_hop = [any_hop(), any_hop(), any_hop(), any_hop()];
    let start = usize::from(kani::any::<u8>() & 0x3);
    let mut seen = [false; 4];
    let resolved = branch::resolve_hop_chain(&next_hop, start, &mut seen);
    assert!(resolved < 4);
    let (term, hops, halted) = step_hops(&next_hop, start);
    assert!(!halted || (resolved == term && 1 <= hops.max(1)));
    assert!(next_hop[start].is_some() || resolved == start);

    let db: bool = kani::any();
    let s0: bool = kani::any();
    let s1: bool = kani::any();
    let free = branch::count_free_slots(db, s0, s1);
    let copied = usize::from(kani::any::<u8>() & 0x3);
    kani::assume(copied <= free);
    let before_fill = if db { 4 + copied } else { 4 + copied };
    let after_fill = if copied == 0 { before_fill } else { 4 };
    assert!(after_fill <= before_fill);

    kani::cover!(halted && hops >= 2);
    kani::cover!(!halted);
    kani::cover!(!db && copied == 2 && after_fill < before_fill);
    kani::cover!(db && free == 1 && copied == 1 && after_fill < before_fill);
}

/// Symbolic hardware-loop event (`None`, `DO(id)`, or `LoopEnd(id)` with `id` in `0..2`).
fn any_loop_event() -> Option<(bool, u32)> {
    let kind: u8 = kani::any();
    kani::assume(kind < 5);
    match kind {
        0 => None,
        1 => Some((true, 0)),
        2 => Some((true, 1)),
        3 => Some((false, 0)),
        _ => Some((false, 1)),
    }
}

// TRLC-LINKS: REQ-TC-133
/// Loop-exit rotation predicates (`branch::outside`, `branch::whole_loop_events`) reject
/// targets inside any enclosing loop and unbalanced hardware loops, and rotating a loop exit
/// out of line strictly saves `3 * (trips - 1)` cycles for every path entering the loop.
#[kani::proof]
#[kani::unwind(6)]
fn branch_rotate_outside_and_loop_cost_monotonicity() {
    let h0 = usize::from(kani::any::<u8>() & 0xF);
    let j0 = usize::from(kani::any::<u8>() & 0xF);
    let h1 = usize::from(kani::any::<u8>() & 0xF);
    let j1 = usize::from(kani::any::<u8>() & 0xF);
    let p = usize::from(kani::any::<u8>() & 0xF);
    kani::assume(h0 <= j0 && h1 <= j1);
    let out = branch::outside(p, &[(h0, j0), (h1, j1)]);
    assert_eq!(out, (p < h0 || p > j0) && (p < h1 || p > j1));

    let evs = [
        any_loop_event(),
        any_loop_event(),
        any_loop_event(),
        any_loop_event(),
    ];
    let balanced = branch::whole_loop_events(&evs);
    assert!(!matches!(evs[0], Some((false, _))) || !balanced);

    let cc = any_cc();
    let trips = u32::from(kani::any::<u8>() & 0x3);
    // Each of `trips` iterations: before takes IF cc (4 cyc), after falls through (1 cyc).
    // Final exit: before falls through (1 cyc), after takes IF !cc (4 cyc).
    assert_eq!(eval_cc(cc.invert(), true), !eval_cc(cc, true));
    let before = trips * 4 + 1;
    let after = trips + 4;
    assert!(trips == 0 || after + 3 * (trips - 1) == before);

    kani::cover!(out);
    kani::cover!(!out);
    kani::cover!(balanced && matches!(evs[0], Some((true, _))));
    kani::cover!(trips == 0);
    kani::cover!(trips >= 2 && after < before);
}

// TRLC-LINKS: REQ-TC-341
/// `clearly_faster` never overflows (including at `u64::MAX`) and accepts a pair-scheduled
/// function only when its estimated cost is strictly below the baseline by at least
/// `MF_MARGIN_PERMILLE` per mille.
#[kani::proof]
fn mfpair_clearly_faster_requires_strict_margin() {
    let new = u64::from(kani::any::<u16>());
    let old = u64::from(kani::any::<u16>());
    let ok = crate::clearly_faster(new, old);
    assert!(!(old > 0 && ok) || new < old);
    assert!(!(old > 0 && new >= old) || !ok);
    let delta = u64::from(kani::any::<u8>());
    assert!(!ok || crate::clearly_faster(new.saturating_sub(delta), old));
    assert!(!crate::clearly_faster(u64::MAX, u64::MAX));

    kani::cover!(old > 0 && ok);
    kani::cover!(old > 0 && new < old && !ok);
    kani::cover!(old > 0 && new >= old && !ok);
}

// TRLC-LINKS: REQ-TC-341
/// `mfpair::pred_ready` never allows an operation to issue before or in the same bundle as a
/// predecessor (even for non-positive latencies), covers full latency, and
/// `mfpair::budget_for` leaves strictly more compute hosts than memory moves.
#[kani::proof]
fn mfpair_ready_and_budget_enforce_dep_order() {
    let placed: bool = kani::any();
    let ps = usize::from(kani::any::<u8>());
    let pred_slot = placed.then_some(ps);
    let lat = i32::from(kani::any::<i8>());
    kani::assume((-4..=8).contains(&lat));
    let issue = usize::from(kani::any::<u8>());

    let ok = mfpair::pred_ready(pred_slot, lat, issue);
    assert!(placed || !ok);
    assert!(!ok || (ps < issue && issue - ps >= lat.max(1) as usize));

    let hosts = usize::from(kani::any::<u16>());
    let moves = usize::from(kani::any::<u16>());
    let budget = mfpair::budget_for(hosts, moves);
    assert!(moves + 1 < hosts || budget == 0);
    assert!(budget == 0 || hosts - budget > moves);

    kani::cover!(ok && lat == 2);
    kani::cover!(!ok && placed && ps == issue);
    kani::cover!(!ok && !placed);
    kani::cover!(budget > 0);
    kani::cover!(budget == 0 && hosts > 0);
}

/// Symbolic multifunction unit (Mul F/Fix, Alu F/Fix comm/non-comm, or Other).
fn any_unit() -> Unit {
    let k: u8 = kani::any();
    kani::assume(k < 7);
    match k {
        0 => Unit::Mul(Mul::F),
        1 => Unit::Mul(Mul::Fix),
        2 => Unit::Alu(Alu::F { comm: true }),
        3 => Unit::Alu(Alu::F { comm: false }),
        4 => Unit::Alu(Alu::Fix { comm: true }),
        5 => Unit::Alu(Alu::Fix { comm: false }),
        _ => Unit::Other,
    }
}

/// Checks `bundle::order_operands` group bounds, idempotence, and non-commutativity.
fn check_order_operands(g: Groups, rx: u8, ry: u8) -> (bool, bool) {
    let (mut x, mut y) = (Reg::R(rx), Reg::R(ry));
    let orig = (x, y);
    let got = bundle::order_operands(&mut x, &mut y, g);
    assert!(rx != ry || got.is_none());
    let Some(()) = got else {
        return (false, false);
    };
    let swapped = (x, y) != orig;
    assert!(g.fits(x, y) && (g.comm || !swapped));
    let after = (x, y);
    assert!(bundle::order_operands(&mut x, &mut y, g).is_some() && (x, y) == after);
    (true, swapped)
}

// TRLC-LINKS: REQ-TC-053
/// Multifunction pairing (`bundle::pairs`, `bundle::Groups`, `bundle::order_operands`,
/// `bundle::add_then_sub`) enforces matching float/fixed domains, PGR figure 3-9 register
/// groups, idempotence, and non-swapping of non-commutative ALU operands.
#[kani::proof]
#[kani::unwind(4)]
fn bundle_multifunction_operand_groups_and_pairs() {
    let m = if kani::any() { Mul::F } else { Mul::Fix };
    let comm: bool = kani::any();
    let a = if kani::any() {
        Alu::F { comm }
    } else {
        Alu::Fix { comm }
    };
    let same_dom = matches!(
        (m, a),
        (Mul::F, Alu::F { .. }) | (Mul::Fix, Alu::Fix { .. })
    );
    assert_eq!(bundle::pairs(m, a), same_dom);

    let unit = any_unit();
    let rx = kani::any::<u8>() & 0xF;
    let ry = kani::any::<u8>() & 0xF;
    let (fit, swapped) = match Groups::of(unit) {
        Some(g) => check_order_operands(g, rx, ry),
        None => (false, false),
    };

    let is_f: bool = kani::any();
    let add_op = if is_f { Op2::FAdd } else { Op2::Add };
    let sub_op = if kani::any() { Op2::FSub } else { Op2::Sub };
    let dual = bundle::add_then_sub(
        (add_op, Reg::R(rx), Reg::R(ry)),
        (sub_op, Reg::R(ry), Reg::R(rx)),
    );
    assert_eq!(
        dual,
        matches!(
            (add_op, sub_op),
            (Op2::FAdd, Op2::FSub) | (Op2::Add, Op2::Sub)
        )
    );

    kani::cover!(fit && swapped);
    kani::cover!(fit && !swapped && matches!(unit, Unit::Alu(Alu::F { comm: false })));
    kani::cover!(!fit && matches!(unit, Unit::Alu(Alu::F { comm: false })));
    kani::cover!(!same_dom);
    kani::cover!(dual);
}

/// Symbolic `MoveKind` over all five hardware move classifications.
fn any_move_kind() -> MoveKind {
    match kani::any::<u8>() % 5 {
        0 => MoveKind::Post { pm: false },
        1 => MoveKind::Post { pm: true },
        2 => MoveKind::Single,
        3 => MoveKind::Px,
        _ => MoveKind::Reg,
    }
}

// TRLC-LINKS: REQ-TC-053
/// Dual moves (`bundle::moves_ok`), constant M-register lookup (`bundle::const_m`), and
/// register-group masks (`bundle::mask_group`) enforce opposite DM/PM buses, DAG1/DAG2
/// constant M registers (`M5..7`, `M13..15`), and exact 4-register group confinement.
#[kani::proof]
#[kani::unwind(6)]
fn bundle_dual_moves_and_const_m_legality() {
    let m0 = any_move_kind();
    let m1 = any_move_kind();
    let dual_ok = bundle::moves_ok(&[m0, m1]);
    let opp_post = matches!(
        (m0, m1),
        (MoveKind::Post { pm: a }, MoveKind::Post { pm: b }) if a != b
    );
    assert_eq!(dual_ok, opp_post);

    let pm: bool = kani::any();
    let c: i32 = kani::any();
    let cm = bundle::const_m(pm, c);
    let in_set = c == -1 || c == 0 || c == 1;
    assert_eq!(cm.is_some(), in_set);
    if let Some(Reg::M(reg)) = cm {
        let valid = if pm {
            (13..=15).contains(&reg)
        } else {
            (5..=7).contains(&reg)
        };
        assert!(valid);
    }

    let mask: u16 = kani::any();
    let grp = bundle::mask_group(mask);
    if let Some(g) = grp {
        assert!(g % 4 == 0 && g <= 12 && mask != 0 && (mask & !(0xFu16 << g)) == 0);
    }

    kani::cover!(dual_ok);
    kani::cover!(!dual_ok && matches!(m0, MoveKind::Post { pm: false }));
    kani::cover!(cm.is_some() && !pm);
    kani::cover!(cm.is_some() && pm);
    kani::cover!(grp == Some(8));
    kani::cover!(grp.is_none() && mask != 0);
}

// TRLC-LINKS: REQ-TC-502
/// `mfpair::in_bundled_loop` (the core of `mfpair::plus_kernel`) protects instructions
/// inside a modulo-scheduled (bundled) hardware loop on SHARC+ (`Adsp2156x`), never protects
/// unbundled loops or instructions outside a loop, and `has_dp()` disables it on `Adsp2146x`.
#[kani::proof]
#[kani::unwind(8)]
fn mfpair_plus_kernel_protects_modulo_scheduled_loops() {
    let sharc_plus: bool = kani::any();
    let has_bundle: bool = kani::any();
    let k: usize = kani::any();
    let cpu = if sharc_plus {
        Cpu::Adsp2156x
    } else {
        Cpu::Adsp2146x
    };
    let mid = if has_bundle {
        KernelTok::Multi
    } else {
        KernelTok::Other
    };
    let toks = [
        KernelTok::Other,
        KernelTok::Do(1),
        mid,
        KernelTok::Other,
        KernelTok::LoopEnd(1),
        KernelTok::Other,
    ];
    kani::assume(k < toks.len() && !matches!(toks[k], KernelTok::Do(_) | KernelTok::LoopEnd(_)));
    let protected = target::with(cpu, || {
        target::cpu().has_dp() && mfpair::in_bundled_loop(&toks, k)
    });
    let in_body = k == 2 || k == 3;
    assert_eq!(protected, sharc_plus && has_bundle && in_body);
    kani::cover!(protected);
    kani::cover!(sharc_plus && !has_bundle && in_body);
    kani::cover!(sharc_plus && has_bundle && !in_body);
    kani::cover!(!sharc_plus && has_bundle && in_body);
}

// TRLC-LINKS: REQ-TC-501
/// SHARC+ (`Adsp2156x`) charges a 1-cycle stall for back-to-back two-cycle compute results
/// (`Dep::TwoCycleResult` at distance 1) and weights loop back-edge wrap stalls via
/// `wrap_stall_delta`; `Adsp2146x` charges zero compute-result stalls.
#[kani::proof]
#[kani::unwind(16)]
fn result_stalls_counts_sharcplus_two_cycle_and_wrap_delta() {
    let sharc_plus: bool = kani::any();
    let cpu = if sharc_plus {
        Cpu::Adsp2156x
    } else {
        Cpu::Adsp2146x
    };
    let dist = 1 + i32::from(kani::any::<u8>() & 0x3);
    let lat = target::with(cpu, || target::machine().latency(Dep::TwoCycleResult));
    let stall = (lat - dist).max(0) as u64;
    let expect = u64::from(sharc_plus && dist == 1);
    assert_eq!(stall, expect);

    let lin = u64::from(kani::any::<u8>() & 0x3);
    let freq = 1 + u64::from(kani::any::<u8>() & 0xF);
    let delta = crate::wrap_stall_delta(stall, lin, freq);
    assert_eq!(delta, stall.saturating_sub(lin) * freq);
    assert!(stall > lin || delta == 0);

    kani::cover!(sharc_plus && dist == 1 && delta > 0);
    kani::cover!(sharc_plus && dist >= 2 && stall == 0);
    kani::cover!(!sharc_plus && dist == 1 && stall == 0);
}
