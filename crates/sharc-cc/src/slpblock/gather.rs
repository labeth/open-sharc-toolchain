// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Gather pairs in a region: two lanes reading one delay line at their own taps,
//! `r0 = DM(M0, I)` and `r1 = DM(M1, I)` (the same base `I`, the lanes' own indices `M0`, `M1`
//! computed by paired operations and moved into modify registers). In SIMD mode an access
//! reads the word at its address for PEx and the next word for PEy (PGR table 6-4), and
//! a modify register written from a data register takes PEx's value only (PGR 6-28). So the
//! pair becomes, with `I' = I - 1`:
//!
//! ```text
//!     M0 = Rx;  M1 = Sx            (the index pair x: lane 0's move, lane 1's from PEy)
//!     r0 = DM(M1, I')              (PEy: lane 1's word; PEx: the word below, unused)
//!     u  = DM(M0, I')              (PEy: lane 0's word)
//!     Rr0 <-> Su                   (PEx's r0 takes lane 0's word, PGR 9-22)
//! ```
//!
//! The word below each tap is read and dropped. It lies in the same object: the address is a
//! root register (a pointer argument) plus at least one word ([`crate::addrspan`]), and C
//! pointer arithmetic stays inside its object, so `root + lo - 1` is between `root` and the
//! tap. The pair costs one instruction more than the two SISD loads; it pays through the
//! operations around it that run paired.

use super::{is_lane_word, is_rv, Run};
use crate::mir::{Addr, Class, MFunc, Reg, MI};

/// A load of a data register through `DM(index, base)` (MIR `PreM(base, index)`).
#[derive(Clone, Copy, Debug)]
pub(super) struct Gather {
    base: Reg,
    index: Reg,
    pm: bool,
    /// The word below the tap is in the object (the address is root + at least 1).
    below_ok: bool,
}

// TRLC-LINKS: REQ-TC-353, REQ-TC-595
/// The gather form of `mi`, if it is one (`span`: the address span of `mi`).
pub(super) fn gather_of(
    mf: &MFunc,
    mi: &MI,
    (span, orig): (Option<super::deps::Span>, &crate::addrspan::Spans),
) -> Option<Gather> {
    let MI::Ld(r, pm, a @ Addr::PreM(base, index)) = mi else {
        return None;
    };
    // A circular-buffer base would wrap the `base - 1` MODIFY of the region (crate::circ).
    let linear = |x: &Reg| matches!(x, Reg::V(n) if !mf.circ.contains(n));
    let ok = is_lane_word(mf, *r) && linear(base) && linear(index);
    ok.then(|| Gather {
        base: *base,
        index: *index,
        pm: *pm,
        below_ok: span.is_some_and(|s| s.rooted_from(1))
            || orig.of(a).is_some_and(|s| s.rooted_from(1)),
    })
}

// TRLC-LINKS: REQ-TC-353
/// `mi` moves a virtual data register into a virtual DAG register (an index of a gather).
pub(super) fn is_dag_move(mf: &MFunc, mi: &MI) -> bool {
    let MI::Mov(None, x, a) = mi else {
        return false;
    };
    let dag = matches!(
        mf.class_of(*x),
        Some(Class::I1 | Class::I2 | Class::M1 | Class::M2)
    );
    dag && x.is_virtual() && is_rv(mf, *a)
}

// TRLC-LINKS: REQ-TC-353
/// Gathers `x` (lane 0) and `y` (lane 1) can pair: one base and space, two indices.
pub(super) fn pairs(run: &Run, x: usize, y: usize) -> bool {
    let (Some(a), Some(b)) = (run.gather[x], run.gather[y]) else {
        return false;
    };
    let one_line = (a.base, a.pm) == (b.base, b.pm);
    one_line && a.index != b.index && [a, b].iter().all(|g| g.below_ok)
}

// TRLC-LINKS: REQ-TC-353
/// The index registers of gather `k`.
pub(super) fn index(run: &Run, k: usize) -> Option<Reg> {
    run.gather[k].map(|g| g.index)
}

// TRLC-LINKS: REQ-TC-353
/// The base register of gather `k`.
pub(super) fn base(run: &Run, k: usize) -> Option<Reg> {
    run.gather[k].map(|g| g.base)
}

// TRLC-LINKS: REQ-TC-353
/// The region code of the gather pair `x`, `y`: `r0` is lane 0's (renamed) result register,
/// `low` the base minus one, `u` a fresh data register.
pub(super) fn code(run: &Run, (x, y): (usize, usize), (r0, low, u): (Reg, Reg, Reg)) -> Vec<MI> {
    let (Some(a), Some(b)) = (run.gather[x], run.gather[y]) else {
        return Vec::new();
    };
    vec![
        MI::Ld(r0, b.pm, Addr::PreM(low, b.index)),
        MI::Ld(u, a.pm, Addr::PreM(low, a.index)),
        MI::Swap(r0, u),
    ]
}

// TRLC-LINKS: REQ-TC-353
/// The region code of the index move pair `x` (lane 0, `M0 = a`), `y` (lane 1): PEx's move,
/// then lane 1's register from PEy of the (renamed) source `src`.
pub(super) fn move_code(run: &Run, (x, y): (usize, usize), src: Reg) -> Vec<MI> {
    let (MI::Mov(None, m0, _), MI::Mov(None, m1, _)) = (&run.ops[x], &run.ops[y]) else {
        return Vec::new();
    };
    vec![MI::Mov(None, *m0, src), MI::FromS(*m1, src)]
}
