// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Deinterleave a block of frames into one row per channel, two frames at a time.

use super::emit::{used_outside, LoopSite};
use super::is_r;
use crate::mir::{Addr, Class, Imm, MFunc, Reg, MI};
use std::collections::BTreeSet;

/// A loop that copies `n` frames of `width` words from `src` to the rows at `dst`, which lie
/// `pitch` words apart.
#[derive(Clone, Copy)]
struct Tiles {
    src: Reg,
    dst: Reg,
    width: i32,
    pitch: i32,
    n: u32,
}

// TRLC-LINKS: REQ-TC-054
/// Transpose two frames at a time. The C restrict proof permits reading
/// the second frame early; the word offsets of [`match_tiles`] prove the physical layout.
pub(super) fn deinterleave(mf: &mut MFunc, site: LoopSite) -> Option<()> {
    let LoopSite { d, e, end, .. } = site;
    if !mf.streams.contains(&end) || !crate::target::five_stage() {
        return None;
    }
    let (body, locs) = crate::sched::body_ops_pub(mf, d, e)?;
    let tiles = match_tiles(mf, site, &body)?;
    let mut code = Vec::new();
    let last_store = tiles.rewind(mf, &mut code)?;
    let temps = [mf.vreg(Class::R), mf.vreg(Class::R)];
    code.extend([
        MI::SimdOn(Vec::new(), 0),
        MI::Do(Reg::LoopImm((tiles.n / 2) as u16), end),
    ]);
    code.extend(locs);
    for k in (0..tiles.width).step_by(2) {
        let last = k + 2 == tiles.width;
        code.extend(tiles.transpose(temps, last.then_some(&last_store)));
    }
    code.extend([MI::LoopEnd(end), MI::SimdOff(0)]);
    mf.insts.splice(d..=e, code);
    Some(())
}

// TRLC-LINKS: REQ-TC-054
fn match_tiles(mf: &MFunc, site: LoopSite, body: &[MI]) -> Option<Tiles> {
    let [ref copies @ .., MI::Modify(src, s, width), MI::Modify(dst, t, 1)] = *body else {
        return None;
    };
    let [_, _, _, MI::St(_, false, Addr::Off(_, pitch)), ..] = *copies else {
        return None;
    };
    let n = crate::sched::const_reg(mf, site.cnt)?;
    let tiles = Tiles {
        src,
        dst,
        width,
        pitch,
        n,
    };
    if (s, t) != (src, dst) || !tiles.fits() || copies.len() != 2 * width as usize {
        return None;
    }
    let temps = copies
        .chunks_exact(2)
        .enumerate()
        .map(|(k, pair)| tiles.copied(mf, k as i32, pair))
        .collect::<Option<BTreeSet<_>>>()?;
    (!used_outside(mf, &temps, (site.d, site.e))).then_some(tiles)
}

impl Tiles {
    // TRLC-LINKS: REQ-TC-054
    /// Whether every offset fits its instruction and no two rows overlap.
    fn fits(&self) -> bool {
        let frames = (2..=30).contains(&self.width) && self.width % 2 == 0;
        let rows = (4..=31).contains(&self.pitch)
            && (4..=self.pitch as u32).contains(&self.n)
            && self.n.is_multiple_of(2);
        self.src != self.dst && frames && rows
    }

    // TRLC-LINKS: REQ-TC-054
    /// The register through which `pair` copies word `k` of a frame to its row.
    fn copied(&self, mf: &MFunc, k: i32, pair: &[MI]) -> Option<Reg> {
        let [MI::Ld(x, false, Addr::Off(p, i)), MI::St(y, false, Addr::Off(q, j))] = *pair else {
            return None;
        };
        let in_place = (p, q, i, j) == (self.src, self.dst, k, k * self.pitch);
        let single = x.is_virtual() && is_r(mf, x) && !mf.is_wide(x);
        (in_place && x == y && single).then_some(x)
    }

    // TRLC-LINKS: REQ-TC-054
    /// The address of the last store of two frames, which steps to the next two samples of the
    /// first row.
    fn rewind(&self, mf: &mut MFunc, code: &mut Vec<MI>) -> Option<Addr> {
        let rewind = 2 - (self.width - 1) * self.pitch;
        if rewind >= -32 {
            return Some(Addr::PostImm(self.dst, rewind));
        }
        if crate::isel::FIXED_M.with(|c| c.get()) {
            return None;
        }
        let m = mf.vreg(Class::M1);
        code.push(MI::Li(m, Imm::Num(rewind as u32)));
        Some(Addr::Post(self.dst, m))
    }

    // TRLC-LINKS: REQ-TC-054
    /// Exchange Rb with Sa (PGR 2-7, 9-22): [a0,b0], [a1,b1] become [a0,a1], [b0,b1].
    /// The final tile advances the cursors by two frames and two samples.
    fn transpose(&self, [a, b]: [Reg; 2], last_store: Option<&Addr>) -> [MI; 5] {
        let back = if last_store.is_some() {
            2
        } else {
            2 - self.width
        };
        let next_row = Addr::PostImm(self.dst, self.pitch);
        let second = last_store.unwrap_or(&next_row).clone();
        [
            MI::Ld(a, false, Addr::PostImm(self.src, self.width)),
            MI::Ld(b, false, Addr::PostImm(self.src, back)),
            MI::Swap(b, a),
            MI::St(a, false, next_row),
            MI::St(b, false, second),
        ]
    }
}
