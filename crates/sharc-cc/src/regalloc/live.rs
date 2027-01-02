// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Block liveness for [`super::segments`]: the registers live out of every block, as the
//! least fixpoint of `in = gen ∪ (out − kill)`, `out = ∪ in(successors)`, computed on bit sets
//! over the function's registers. The fixpoint does not depend on how it is computed, so the
//! sets are those of the earlier set-of-registers version.

use super::{tracked, Cfg};
use crate::mir::{MFunc, Reg};
use crate::regs::Regs;
use std::collections::BTreeMap;

/// Dense numbers for the tracked registers of a function.
#[derive(Default)]
struct Ids {
    regs: Vec<Reg>,
    virt: Vec<Option<usize>>,
    phys: BTreeMap<Reg, usize>,
}

impl Ids {
    // TRLC-LINKS: REQ-TC-544
    /// The number of `r`, given one if it has none yet.
    fn of(&mut self, r: Reg) -> usize {
        if let Some(k) = self.known(r) {
            return k;
        }
        let k = self.regs.len();
        self.regs.push(r);
        match r {
            Reg::V(n) => {
                let n = n as usize;
                if self.virt.len() <= n {
                    self.virt.resize(n + 1, None);
                }
                self.virt[n] = Some(k);
            }
            p => {
                self.phys.insert(p, k);
            }
        }
        k
    }

    // TRLC-LINKS: REQ-TC-544
    fn known(&self, r: Reg) -> Option<usize> {
        match r {
            Reg::V(n) => self.virt.get(n as usize).copied().flatten(),
            p => self.phys.get(&p).copied(),
        }
    }
}

/// A set of register numbers.
#[derive(Clone, PartialEq, Eq)]
struct Bits(Vec<u64>);

impl Bits {
    // TRLC-LINKS: REQ-TC-544
    fn new(n: usize) -> Bits {
        Bits(vec![0; n.div_ceil(64)])
    }

    // TRLC-LINKS: REQ-TC-544
    fn set(&mut self, k: usize) {
        self.0[k / 64] |= 1 << (k % 64);
    }

    // TRLC-LINKS: REQ-TC-544
    fn has(&self, k: usize) -> bool {
        self.0[k / 64] & (1 << (k % 64)) != 0
    }

    // TRLC-LINKS: REQ-TC-544
    fn ones(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(w, x)| {
            (0..64)
                .filter(move |b| x & (1 << b) != 0)
                .map(move |b| w * 64 + b)
        })
    }
}

/// Per instruction, the numbers of the tracked registers it uses and defines.
type Refs = Vec<(Vec<usize>, Vec<usize>)>;

// TRLC-LINKS: REQ-TC-544
/// The tracked registers every instruction of `mf` uses and defines, numbered by `ids`.
fn numbered(mf: &MFunc, ids: &mut Ids) -> Refs {
    mf.insts
        .iter()
        .map(|mi| {
            let (d, u) = mi.defs_uses();
            let mut num = |v: Regs| -> Vec<usize> {
                v.into_iter()
                    .filter(|r| tracked(*r))
                    .map(|r| ids.of(r))
                    .collect()
            };
            let u = num(u);
            (u, num(d))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-544
/// The registers block `(s, e)` uses before any definition there (gen) and those it defines
/// (kill), of `n` numbered registers.
fn gen_kill(refs: &Refs, (s, e): (usize, usize), n: usize) -> (Bits, Bits) {
    let (mut gen, mut kill) = (Bits::new(n), Bits::new(n));
    for (u, d) in &refs[s..e] {
        u.iter()
            .filter(|k| !kill.has(**k))
            .for_each(|k| gen.set(*k));
        d.iter().for_each(|k| kill.set(*k));
    }
    (gen, kill)
}

// TRLC-LINKS: REQ-TC-544
/// (live in, live out) of block `bi` from its successors' live-in sets and its gen and kill.
fn flow(g: &Cfg, (live_in, gen, kill): (&[Bits], &Bits, &Bits), bi: usize) -> (Bits, Bits) {
    let mut out = Bits::new(gen.0.len() * 64);
    for s in &g.succs[bi] {
        out.0
            .iter_mut()
            .zip(&live_in[*s].0)
            .for_each(|(o, x)| *o |= x);
    }
    let inn = Bits(
        out.0
            .iter()
            .zip(&kill.0)
            .zip(&gen.0)
            .map(|((o, k), g)| (o & !k) | g)
            .collect(),
    );
    (inn, out)
}

// TRLC-LINKS: REQ-TC-544
/// Recomputes the (live-in, live-out) sets `live` of block `bi` ([`flow`]); whether they changed.
fn update(
    (g, gen, kill): (&Cfg, &[Bits], &[Bits]),
    live: &mut (Vec<Bits>, Vec<Bits>),
    bi: usize,
) -> bool {
    let (inn, out) = flow(g, (&live.0, &gen[bi], &kill[bi]), bi);
    if inn == live.0[bi] && out == live.1[bi] {
        return false;
    }
    live.0[bi] = inn;
    live.1[bi] = out;
    true
}

// TRLC-LINKS: REQ-TC-544
/// The tracked registers live out of every block of `g`.
pub(super) fn live_out(mf: &MFunc, g: &Cfg) -> Vec<Vec<Reg>> {
    let mut ids = Ids::default();
    let refs = numbered(mf, &mut ids);
    let n = ids.regs.len();
    let (gen, kill): (Vec<Bits>, Vec<Bits>) =
        g.blocks.iter().map(|b| gen_kill(&refs, *b, n)).unzip();
    let nb = g.blocks.len();
    let mut live = (vec![Bits::new(n); nb], vec![Bits::new(n); nb]);
    while (0..nb).rev().fold(false, |changed, bi| {
        update((g, &gen, &kill), &mut live, bi) || changed
    }) {}
    live.1
        .iter()
        .map(|b| b.ones().map(|k| ids.regs[k]).collect())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Imm, MI};

    // TRLC-LINKS: REQ-TC-544
    #[test]
    fn bits_hold_their_members() {
        let mut b = Bits::new(130);
        for k in [0, 63, 64, 129] {
            b.set(k);
        }
        assert!(b.has(64) && !b.has(65));
        assert_eq!(b.ones().collect::<Vec<_>>(), vec![0, 63, 64, 129]);
    }

    // TRLC-LINKS: REQ-TC-544
    /// A loop: `%v0` is live around the back edge, `%v1` only into the exit block.
    #[test]
    fn live_out_of_a_loop() {
        let v = Reg::V;
        let mut mf = MFunc {
            insts: vec![
                MI::Li(v(0), Imm::Num(1)),
                MI::Li(v(1), Imm::Num(2)),
                MI::Label(1),
                MI::Mov(None, v(0), v(0)),
                MI::Jump(Some(crate::mir::Cc::Eq), 1, false),
                MI::Mov(None, Reg::R(0), v(1)),
                MI::Ret,
            ],
            ..Default::default()
        };
        mf.vclass = vec![crate::mir::Class::R; 2];
        let g = super::super::cfg(&mf);
        let out = live_out(&mf, &g);
        assert_eq!(out.len(), g.blocks.len());
        assert!(out[0].contains(&v(0)) && out[0].contains(&v(1)));
        assert!(out[1].contains(&v(0)) && out[1].contains(&v(1)));
        assert!(out[2].is_empty());
    }
}
