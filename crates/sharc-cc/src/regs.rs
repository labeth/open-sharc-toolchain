// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The registers an instruction reads or writes ([`crate::mir::MI::defs_uses`]), in order.
//!
//! Nearly every pass asks for them, for every instruction and again in every trial, and an
//! instruction names few: the first [`INLINE`] lie in the value itself, so asking allocates
//! nothing. A longer list (calls, register saves, large bundles) goes to the heap.

use crate::mir::Reg;
use std::collections::BTreeSet;

/// The registers held without an allocation.
const INLINE: usize = 6;

/// A list of registers; reads as a slice.
#[derive(Clone)]
pub struct Regs {
    /// The registers while there are at most [`INLINE`] (`len` of them).
    near: [Reg; INLINE],
    len: u8,
    /// All of them once there are more (empty before).
    far: Vec<Reg>,
}

impl Default for Regs {
    // TRLC-LINKS: REQ-TC-056
    fn default() -> Regs {
        Regs {
            near: [Reg::R(0); INLINE],
            len: 0,
            far: Vec::new(),
        }
    }
}

impl Regs {
    // TRLC-LINKS: REQ-TC-056
    /// Appends `r`.
    pub fn push(&mut self, r: Reg) {
        let n = usize::from(self.len);
        if !self.far.is_empty() {
            self.far.push(r);
        } else if n < INLINE {
            self.near[n] = r;
            self.len += 1;
        } else {
            self.far.reserve(2 * INLINE);
            self.far.extend_from_slice(&self.near);
            self.far.push(r);
        }
    }

    // TRLC-LINKS: REQ-TC-056
    /// The registers in order.
    pub fn as_slice(&self) -> &[Reg] {
        self
    }

    // TRLC-LINKS: REQ-TC-056
    /// Keeps the registers `keep` holds for, in order.
    pub fn retain(&mut self, mut keep: impl FnMut(&Reg) -> bool) {
        *self = self.iter().copied().filter(|r| keep(r)).collect();
    }
}

impl std::ops::Deref for Regs {
    type Target = [Reg];

    // TRLC-LINKS: REQ-TC-056
    fn deref(&self) -> &[Reg] {
        if self.far.is_empty() {
            &self.near[..usize::from(self.len)]
        } else {
            &self.far
        }
    }
}

impl Extend<Reg> for Regs {
    // TRLC-LINKS: REQ-TC-056
    fn extend<T: IntoIterator<Item = Reg>>(&mut self, regs: T) {
        for r in regs {
            self.push(r);
        }
    }
}

impl FromIterator<Reg> for Regs {
    // TRLC-LINKS: REQ-TC-056
    fn from_iter<T: IntoIterator<Item = Reg>>(regs: T) -> Regs {
        let mut out = Regs::default();
        out.extend(regs);
        out
    }
}

impl From<Regs> for Vec<Reg> {
    // TRLC-LINKS: REQ-TC-056
    fn from(r: Regs) -> Vec<Reg> {
        r.to_vec()
    }
}

/// The registers of a [`Regs`], by value.
#[derive(Debug, Clone)]
pub struct IntoIter {
    regs: Regs,
    at: usize,
}

impl Iterator for IntoIter {
    type Item = Reg;

    // TRLC-LINKS: REQ-TC-056
    fn next(&mut self) -> Option<Reg> {
        let r = self.regs.get(self.at).copied();
        self.at += usize::from(r.is_some());
        r
    }
}

impl IntoIterator for Regs {
    type Item = Reg;
    type IntoIter = IntoIter;

    // TRLC-LINKS: REQ-TC-056
    fn into_iter(self) -> IntoIter {
        IntoIter { regs: self, at: 0 }
    }
}

impl<'a> IntoIterator for &'a Regs {
    type Item = &'a Reg;
    type IntoIter = std::slice::Iter<'a, Reg>;

    // TRLC-LINKS: REQ-TC-056
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl std::fmt::Debug for Regs {
    // TRLC-LINKS: REQ-TC-056
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self[..].fmt(f)
    }
}

impl PartialEq for Regs {
    // TRLC-LINKS: REQ-TC-056
    fn eq(&self, other: &Regs) -> bool {
        self[..] == other[..]
    }
}

impl<const N: usize> PartialEq<[Reg; N]> for Regs {
    // TRLC-LINKS: REQ-TC-056
    fn eq(&self, other: &[Reg; N]) -> bool {
        self[..] == other[..]
    }
}

/// A set of registers. The physical data, index and modify registers are bits of one word:
/// liveness walks copy and compare such sets at every instruction. Any other register
/// (few) is kept in a tree.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RegSet {
    near: u64,
    far: BTreeSet<Reg>,
}

// TRLC-LINKS: REQ-TC-600
/// The bit of `r` in [`RegSet::near`].
fn bit(r: Reg) -> Option<u64> {
    match r {
        Reg::R(n) if n < 16 => Some(1 << n),
        Reg::I(n) if n < 16 => Some(1 << (16 + n)),
        Reg::M(n) if n < 16 => Some(1 << (32 + n)),
        _ => None,
    }
}

impl RegSet {
    // TRLC-LINKS: REQ-TC-600
    /// Every data, index and modify register.
    pub fn data_and_dag() -> RegSet {
        RegSet {
            near: (1 << 48) - 1,
            far: BTreeSet::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-600
    pub fn contains(&self, r: &Reg) -> bool {
        bit(*r).map_or_else(|| self.far.contains(r), |b| self.near & b != 0)
    }

    // TRLC-LINKS: REQ-TC-600
    pub fn insert(&mut self, r: Reg) {
        match bit(r) {
            Some(b) => self.near |= b,
            None => {
                self.far.insert(r);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-600
    pub fn remove(&mut self, r: &Reg) {
        match bit(*r) {
            Some(b) => self.near &= !b,
            None => {
                self.far.remove(r);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-600
    /// Takes the registers of `other` out.
    pub fn leave(&mut self, other: &RegSet) {
        self.near &= !other.near;
        if !self.far.is_empty() {
            self.far.retain(|r| !other.far.contains(r));
        }
    }

    // TRLC-LINKS: REQ-TC-600
    /// Adds the registers of `other`.
    pub fn join(&mut self, other: &RegSet) {
        self.near |= other.near;
        self.far.extend(other.far.iter().copied());
    }
}

impl Extend<Reg> for RegSet {
    // TRLC-LINKS: REQ-TC-600
    fn extend<T: IntoIterator<Item = Reg>>(&mut self, regs: T) {
        for r in regs {
            self.insert(r);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-056
    /// The same registers in the same order, below, at and past the inline length.
    #[test]
    fn reads_as_what_was_pushed() {
        for n in 0..3 * INLINE as u32 {
            let want: Vec<Reg> = (0..n).map(Reg::V).collect();
            let got: Regs = want.iter().copied().collect();
            assert_eq!(got[..], want[..]);
            assert_eq!(got.clone().into_iter().collect::<Vec<Reg>>(), want);
            let odd = |r: &Reg| matches!(r, Reg::V(k) if k % 2 == 1);
            let mut some = got.clone();
            some.retain(odd);
            assert_eq!(
                some[..],
                want.iter().copied().filter(odd).collect::<Vec<_>>()
            );
            assert_eq!(Vec::from(got), want);
        }
    }

    // TRLC-LINKS: REQ-TC-600
    /// A register set answers as a tree of registers does, for registers of every kind.
    #[test]
    fn a_register_set_is_a_set() {
        let kinds = |n: u8| [Reg::R(n), Reg::I(n), Reg::M(n), Reg::Mr(n % 2 == 1)];
        let all: Vec<Reg> = (0..16).flat_map(kinds).chain([Reg::V(3)]).collect();
        let (mut set, mut tree) = (RegSet::default(), BTreeSet::new());
        for (k, r) in all.iter().enumerate() {
            set.insert(*r);
            tree.insert(*r);
            if k % 3 == 2 {
                set.remove(&all[k / 2]);
                tree.remove(&all[k / 2]);
            }
            assert!(all.iter().all(|x| set.contains(x) == tree.contains(x)));
        }
        let mut both = RegSet::default();
        both.extend([Reg::V(9), Reg::R(0)]);
        both.join(&set);
        tree.extend([Reg::V(9), Reg::R(0)]);
        assert!(tree.iter().all(|x| both.contains(x)));
        both.leave(&set);
        assert!(all.iter().all(|x| !(both.contains(x) && set.contains(x))));
        assert!(both.contains(&Reg::V(9)));
        both.join(&RegSet::data_and_dag());
        assert!((0..16).all(|n| both.contains(&Reg::M(n))));
    }
}
