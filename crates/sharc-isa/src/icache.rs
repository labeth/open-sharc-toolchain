// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! The conflict cache rule shared by the compiler (sharc-cc: where PM-bus data accesses go,
//! DESIGN (a) SF-4) and the WCET analyser (sharc-wcet: which fetches it proves to hit), so the
//! two agree by construction. Its geometry and the conflicting fetch come from the target's
//! timing model ([`crate::machine::Machine::pm_conflict`]): on the ADSP-2146x 32 instructions
//! in 16 sets of two entries, set = address bits 3-0, least recently used replaced (PGR
//! 4-81), loaded by the fetch of the instruction two after a PM-bus data access (PGR 4-80).
//! Persistence: when at most `ways` distinct instructions of one set can be loaded during a
//! loop, none of them is evicted inside the loop, so each misses at most once per entry of
//! the loop.

use crate::machine::PmConflict;

// TRLC-LINKS: REQ-TC-330
/// The cache set of the instruction at address `addr`.
pub fn set_of(c: PmConflict, addr: u32) -> u32 {
    addr % c.sets
}

// TRLC-LINKS: REQ-TC-330
/// The address whose fetch a PM-bus data access at address `addr` conflicts with, in
/// straight-line code: the instruction `c.distance` after it.
pub fn conflict_fetch(c: PmConflict, addr: u32) -> u32 {
    addr.wrapping_add(c.distance)
}

// TRLC-LINKS: REQ-TC-330
/// The instructions the cache holds.
pub fn capacity(c: PmConflict) -> usize {
    c.sets as usize * c.ways as usize
}

// TRLC-LINKS: REQ-TC-330
/// Whether the instruction at `addr` stays cached in a loop that can load the instructions
/// `fills` (distinct addresses, `addr` among them): at most `c.ways` of them share its set.
pub fn persistent(c: PmConflict, fills: &[u32], addr: u32) -> bool {
    let set = set_of(c, addr);
    fills.iter().filter(|a| set_of(c, **a) == set).count() <= c.ways as usize
}

/// How many of the instructions a loop can load each cache set gets: [`persistent`] for
/// many addresses against one list.
#[derive(Debug)]
pub struct SetLoad {
    c: PmConflict,
    per: Vec<usize>,
}

impl SetLoad {
    // TRLC-LINKS: REQ-TC-330
    /// The load of `fills` (distinct addresses).
    pub fn of(c: PmConflict, fills: &[u32]) -> SetLoad {
        let mut per = vec![0; c.sets as usize];
        for a in fills {
            per[set_of(c, *a) as usize] += 1;
        }
        SetLoad { c, per }
    }

    // TRLC-LINKS: REQ-TC-330
    /// Whether the instruction at `addr`, one of them, stays cached ([`persistent`]).
    pub fn keeps(&self, addr: u32) -> bool {
        self.per[set_of(self.c, addr) as usize] <= self.c.ways as usize
    }
}

// TRLC-LINKS: REQ-TC-330
/// Whether every instruction a loop can load (`fills`, distinct addresses) stays cached.
pub fn all_persistent(c: PmConflict, fills: &[u32]) -> bool {
    fills.iter().all(|a| persistent(c, fills, *a))
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-330
    /// Two instructions per set persist, a third one in the set evicts; sets are the low
    /// four address bits and a PM access loads the fetch two after it.
    #[test]
    fn two_per_set_persist() {
        let c = crate::target::Cpu::Adsp2146x.machine().pm_conflict();
        assert_eq!(set_of(c, 0x9_0013), 3);
        assert_eq!(conflict_fetch(c, 0x9_000F), 0x9_0011);
        assert_eq!(capacity(c), 32);
        let two = [0x100, 0x110, 0x101];
        assert!(all_persistent(c, &two) && persistent(c, &two, 0x110));
        let three = [0x100, 0x110, 0x120, 0x101];
        assert!(!all_persistent(c, &three) && !persistent(c, &three, 0x100));
        assert!(persistent(c, &three, 0x101));
        let load = SetLoad::of(c, &three);
        assert!(!load.keeps(0x100) && load.keeps(0x101) && load.keeps(0x102));
    }
}
