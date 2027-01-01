// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! The largest magnitude of a block of samples, one running peak per processing element.

use super::emit::{exact_trip, used_outside, LoopSite};
use super::is_r;
use crate::mir::{Addr, Cc, Comp, MFunc, Op1, Op2, Reg, MI};
use std::collections::BTreeSet;

/// The registers of `mag = |x|; tmp = acc; if (acc < mag) tmp = mag; acc = tmp` and the load
/// of `x`.
struct Peak {
    x: Reg,
    pm: bool,
    p: Reg,
    mag: Reg,
    tmp: Reg,
    acc: Reg,
}

// TRLC-LINKS: REQ-TC-054
/// SHARC FABS returns all ones for NaN and nonnegative magnitudes otherwise.
/// Signed integer MAX orders these as -1 below every numeric result. Seed
/// each lane from its first sample, then compare once with the original
/// seed: an all-NaN block, a NaN seed and zero ties all keep the seed.
pub(super) fn pair_peak(
    mf: &mut MFunc,
    site: LoopSite,
    (body, locs): (&[MI], &[MI]),
) -> Option<u32> {
    let Peak {
        x,
        pm,
        p,
        mag,
        tmp,
        acc,
    } = match_peak(mf, site, body)?;
    let n = exact_trip(mf, site.d, site.cnt).filter(|n| *n >= 12 && n.is_multiple_of(2))?;
    let pairs = Reg::LoopImm(u16::try_from(n / 2 - 2).ok()?);
    let load = MI::Ld(x, pm, Addr::PostImm(p, 2));
    let reduce = MI::Comp(None, Comp::Op2(Op2::Max, tmp, tmp, mag));
    let first = MI::Comp(None, Comp::Op1(Op1::FAbs, tmp, x));
    let mut code = vec![
        MI::SimdOn(Vec::new(), 0),
        load.clone(),
        MI::Multi(vec![first, load.clone()]),
        MI::Do(pairs, site.end),
    ];
    code.extend_from_slice(locs);
    code.extend([
        MI::Multi(vec![body[1].clone(), load]),
        reduce.clone(),
        MI::LoopEnd(site.end),
        body[1].clone(),
        reduce,
        MI::SimdOff(0),
        MI::FromS(x, tmp),
        MI::Comp(None, Comp::Op2(Op2::Max, tmp, tmp, x)),
        MI::Comp(None, Comp::FComp(acc, tmp)),
        MI::Mov(Some(Cc::Lt), acc, tmp),
    ]);
    mf.insts.splice(site.d..=site.e, code);
    Some(site.end)
}

// TRLC-LINKS: REQ-TC-054
fn match_peak(mf: &MFunc, site: LoopSite, body: &[MI]) -> Option<Peak> {
    let [MI::Ld(x, pm, Addr::PostImm(p, 1)), MI::Comp(None, Comp::Op1(Op1::FAbs, mag, src)), MI::Mov(None, tmp, acc), MI::Comp(None, Comp::FComp(a, b)), MI::Mov(Some(Cc::Lt), dst, val), MI::Mov(None, out, next)] =
        *body
    else {
        return None;
    };
    if (src, a, b, dst, val, out, next) != (x, acc, mag, tmp, mag, acc, tmp) || !p.is_virtual() {
        return None;
    }
    let plain = |r: &Reg| r.is_virtual() && is_r(mf, *r) && !mf.is_wide(*r);
    let regs = BTreeSet::from([x, mag, tmp, acc]);
    let separate = regs.len() == 4 && regs.iter().all(plain);
    if !separate || used_outside(mf, &BTreeSet::from([x, mag, tmp]), (site.d, site.e)) {
        return None;
    }
    Some(Peak {
        x,
        pm,
        p,
        mag,
        tmp,
        acc,
    })
}
