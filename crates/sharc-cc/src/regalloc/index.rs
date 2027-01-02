// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Lookup structures of one linear-scan round ([`super::allocate`]) that answer its frequent
//! questions without scanning every value: the live segments of a register by number, the
//! values holding each register, and the preferring intervals starting in a range. They give
//! the same answers as the scans they replace, so the allocation is unchanged.

use crate::mir::Reg;
use std::collections::{BTreeMap, BTreeSet};

/// Live segments (sorted, merged) of one register.
type Segs = [(usize, usize)];

/// The live segments of every register: virtual registers by number, physical ones in a map.
pub(super) struct SegIndex<'a> {
    virt: Vec<Option<&'a Segs>>,
    phys: BTreeMap<Reg, &'a Segs>,
}

impl<'a> SegIndex<'a> {
    // TRLC-LINKS: REQ-TC-541
    /// The index of `vseg` (every register with its merged live segments).
    pub(super) fn new(vseg: &'a BTreeMap<Reg, Vec<(usize, usize)>>) -> SegIndex<'a> {
        let top = vseg
            .keys()
            .filter_map(|r| match r {
                Reg::V(n) => Some(*n as usize + 1),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        let mut virt = vec![None; top];
        let mut phys = BTreeMap::new();
        for (r, s) in vseg {
            match r {
                Reg::V(n) => virt[*n as usize] = Some(s.as_slice()),
                p => {
                    phys.insert(*p, s.as_slice());
                }
            }
        }
        SegIndex { virt, phys }
    }

    // TRLC-LINKS: REQ-TC-541
    /// The segments of `r`, if it is live anywhere (`vseg.get(&r)`).
    pub(super) fn get(&self, r: Reg) -> Option<&'a Segs> {
        match r {
            Reg::V(n) => self.virt.get(n as usize).copied().flatten(),
            p => self.phys.get(&p).copied(),
        }
    }

    // TRLC-LINKS: REQ-TC-541
    /// The segments of virtual register `v` (empty if it is live nowhere).
    pub(super) fn of(&self, v: u32) -> &'a Segs {
        self.get(Reg::V(v)).unwrap_or(&[])
    }
}

// TRLC-LINKS: REQ-TC-541
/// The lists of `m` by the number of their value (empty for a value without one).
pub(super) fn by_number(m: &BTreeMap<u32, Vec<usize>>) -> Vec<&[usize]> {
    let top = m.keys().next_back().map_or(0, |v| *v as usize + 1);
    let mut out: Vec<&[usize]> = vec![&[]; top];
    for (v, list) in m {
        out[*v as usize] = list;
    }
    out
}

// TRLC-LINKS: REQ-TC-541
/// Whether some value of `vals` satisfies `f` (`Iterator::any` for an iterator object).
pub(super) fn any_of(vals: &mut dyn Iterator<Item = u32>, mut f: impl FnMut(u32) -> bool) -> bool {
    for v in vals {
        if f(v) {
            return true;
        }
    }
    false
}

/// The registers assigned so far, and for each register the values holding it (and, when
/// made [`Assign::with_ends`], the interval ends of those values, counted by end).
#[derive(Default)]
pub(super) struct Assign {
    map: BTreeMap<u32, Reg>,
    holders: BTreeMap<Reg, BTreeSet<u32>>,
    /// The interval end of each value (None: no end index).
    end_of: Option<BTreeMap<u32, usize>>,
    /// For each register, how many of its holders end at each position.
    ends: BTreeMap<Reg, BTreeMap<usize, usize>>,
}

impl std::ops::Deref for Assign {
    type Target = BTreeMap<u32, Reg>;

    // TRLC-LINKS: REQ-TC-541
    fn deref(&self) -> &BTreeMap<u32, Reg> {
        &self.map
    }
}

impl Assign {
    // TRLC-LINKS: REQ-TC-052, REQ-TC-541
    /// An empty assignment that also indexes its holders by the interval ends `end_of`
    /// ([`Assign::freed_before`]).
    pub(super) fn with_ends(end_of: BTreeMap<u32, usize>) -> Assign {
        Assign {
            end_of: Some(end_of),
            ..Assign::default()
        }
    }

    // TRLC-LINKS: REQ-TC-541
    /// Value `v` takes register `r` (leaving the one it held).
    pub(super) fn insert(&mut self, v: u32, r: Reg) {
        if let Some(old) = self.map.insert(v, r) {
            self.unhold(old, v);
        }
        if self.holders.entry(r).or_default().insert(v) {
            if let Some(&e) = self.end_of.as_ref().and_then(|m| m.get(&v)) {
                *self.ends.entry(r).or_default().entry(e).or_insert(0) += 1;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-541
    /// One past the latest interval end before `s` among the values holding `r` that have an
    /// end (0 if none); None without an end index ([`Assign::with_ends`]).
    pub(super) fn freed_before(&self, r: Reg, s: usize) -> Option<usize> {
        self.end_of.as_ref()?;
        Some(
            self.ends
                .get(&r)
                .and_then(|m| m.range(..s).next_back())
                .map_or(0, |(e, _)| e + 1),
        )
    }

    // TRLC-LINKS: REQ-TC-541
    /// Value `v` loses its register.
    pub(super) fn remove(&mut self, v: &u32) {
        if let Some(old) = self.map.remove(v) {
            self.unhold(old, *v);
        }
    }

    // TRLC-LINKS: REQ-TC-541
    fn unhold(&mut self, r: Reg, v: u32) {
        let held = self.holders.get_mut(&r).is_some_and(|h| h.remove(&v));
        let Some(&e) = self.end_of.as_ref().and_then(|m| m.get(&v)) else {
            return;
        };
        let Some(m) = self.ends.get_mut(&r).filter(|_| held) else {
            return;
        };
        if let Some(c) = m.get_mut(&e) {
            *c -= 1;
            if *c == 0 {
                m.remove(&e);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-541
    /// The assignment as a map, to be changed by a caller that asks no more about holders
    /// (crate::recolor works on the map after the scan).
    pub(super) fn map_mut(&mut self) -> &mut BTreeMap<u32, Reg> {
        self.holders.clear();
        self.ends.clear();
        self.end_of = None;
        &mut self.map
    }

    // TRLC-LINKS: REQ-TC-541
    /// The values holding register `r`.
    pub(super) fn holding(&self, r: Reg) -> impl Iterator<Item = u32> + '_ {
        self.holders.get(&r).into_iter().flatten().copied()
    }
}

/// The intervals with a register preference: (value, start, mask), sorted by start.
pub(super) struct PrefStarts<'a> {
    ivals: &'a [(u32, usize, u16)],
}

impl<'a> PrefStarts<'a> {
    // TRLC-LINKS: REQ-TC-541
    /// `ivals` must be sorted by start (they come from the intervals in start order).
    pub(super) fn new(ivals: &'a [(u32, usize, u16)]) -> PrefStarts<'a> {
        debug_assert!(ivals.windows(2).all(|w| w[0].1 <= w[1].1));
        PrefStarts { ivals }
    }

    // TRLC-LINKS: REQ-TC-541
    /// The preferring intervals other than `v` that start in `s..=e`.
    pub(super) fn starting_in(
        &self,
        v: u32,
        (s, e): (usize, usize),
    ) -> impl Iterator<Item = u16> + '_ {
        let lo = self.ivals.partition_point(|x| x.1 < s);
        let hi = self.ivals.partition_point(|x| x.1 <= e).max(lo);
        self.ivals[lo..hi]
            .iter()
            .filter(move |x| x.0 != v)
            .map(|x| x.2)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-541
    #[test]
    fn assign_tracks_holders() {
        let mut a = Assign::default();
        a.insert(1, Reg::R(2));
        a.insert(2, Reg::R(2));
        a.insert(1, Reg::R(3));
        a.remove(&2);
        assert_eq!(a.holding(Reg::R(2)).count(), 0);
        assert_eq!(a.holding(Reg::R(3)).collect::<Vec<_>>(), vec![1]);
        assert_eq!(a.get(&1), Some(&Reg::R(3)));
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-541
    #[test]
    fn assign_indexes_holder_ends() {
        let mut a = Assign::with_ends([(1, 5), (2, 9), (3, 7)].into_iter().collect());
        a.insert(1, Reg::R(2));
        a.insert(2, Reg::R(2));
        a.insert(3, Reg::R(3));
        a.insert(4, Reg::R(2));
        assert_eq!(a.freed_before(Reg::R(2), 10), Some(10));
        assert_eq!(a.freed_before(Reg::R(2), 9), Some(6));
        assert_eq!(a.freed_before(Reg::R(2), 5), Some(0));
        a.insert(2, Reg::R(3));
        assert_eq!(a.freed_before(Reg::R(2), 10), Some(6));
        assert_eq!(a.freed_before(Reg::R(3), 10), Some(10));
        a.remove(&1);
        assert_eq!(a.freed_before(Reg::R(2), 10), Some(0));
        assert_eq!(Assign::default().freed_before(Reg::R(2), 10), None);
    }

    // TRLC-LINKS: REQ-TC-541
    #[test]
    fn prefs_in_range_match_a_scan() {
        let iv = [(1, 0, 1), (2, 3, 2), (3, 3, 4), (4, 7, 8), (5, 9, 16)];
        let p = PrefStarts::new(&iv);
        let cases = (0..6).flat_map(|v| (0..11).flat_map(move |s| (s..11).map(move |e| (v, s, e))));
        for (v, s, e) in cases {
            let scan: Vec<u16> = iv
                .iter()
                .filter(|x| x.0 != v && x.1 >= s && x.1 <= e)
                .map(|x| x.2)
                .collect();
            assert_eq!(p.starting_in(v, (s, e)).collect::<Vec<_>>(), scan);
        }
    }

    // TRLC-LINKS: REQ-TC-541
    #[test]
    fn segments_by_number_match_the_map() {
        let mut m: BTreeMap<Reg, Vec<(usize, usize)>> = BTreeMap::new();
        m.insert(Reg::V(3), vec![(1, 4)]);
        m.insert(Reg::R(4), vec![(0, 2)]);
        let ix = SegIndex::new(&m);
        for r in [Reg::V(0), Reg::V(3), Reg::V(9), Reg::R(4), Reg::R(5)] {
            assert_eq!(ix.get(r), m.get(&r).map(Vec::as_slice));
        }
        assert!(ix.of(7).is_empty());
    }
}
