// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! The ADSP-2146x instruction cache rule shared by the compiler (sharc-cc: where PM-bus data
//! accesses go, DESIGN (a) SF-4) and the WCET analyser (sharc-wcet: which fetches it proves
//! to hit), so the two agree by construction.
//!
//! The cache holds 32 instructions in 16 sets of two entries, set = address bits 3-0, least
//! recently used replaced (PGR 4-81). An instruction is loaded into it when a PM-bus data
//! access conflicts with its fetch: the fetch of the instruction two after the access (PGR
//! 4-80). Persistence: when at most two distinct instructions of one set can be loaded
//! during a loop, none of them is evicted inside the loop, so each misses at most once per
//! entry of the loop. SHARC+ caches differently and needs its own rule.

/// Number of cache sets.
pub const SETS: u32 = 16;

/// Entries per set.
pub const WAYS: usize = 2;

// TRLC-LINKS: REQ-TC-330
/// The cache set of the instruction at address `addr` (address bits 3-0).
pub fn set_of(addr: u32) -> u32 {
    addr % SETS
}

// TRLC-LINKS: REQ-TC-330
/// The address whose fetch a PM-bus data access at address `addr` conflicts with: the
/// instruction two after it.
pub fn conflict_fetch(addr: u32) -> u32 {
    addr.wrapping_add(2)
}

// TRLC-LINKS: REQ-TC-330
/// Whether the instruction at `addr` stays cached in a loop that can load the instructions
/// `fills` (distinct addresses, `addr` among them): at most [`WAYS`] of them share its set.
pub fn persistent(fills: &[u32], addr: u32) -> bool {
    fills.iter().filter(|a| set_of(**a) == set_of(addr)).count() <= WAYS
}

// TRLC-LINKS: REQ-TC-330
/// Whether every instruction a loop can load (`fills`, distinct addresses) stays cached.
pub fn all_persistent(fills: &[u32]) -> bool {
    (0..SETS).all(|s| fills.iter().filter(|a| set_of(**a) == s).count() <= WAYS)
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-330
    /// Two instructions per set persist, a third one in the set evicts; sets are the low
    /// four address bits and a PM access loads the fetch two after it.
    #[test]
    fn two_per_set_persist() {
        assert_eq!(set_of(0x9_0013), 3);
        assert_eq!(conflict_fetch(0x9_000F), 0x9_0011);
        let two = [0x100, 0x110, 0x101];
        assert!(all_persistent(&two) && persistent(&two, 0x110));
        let three = [0x100, 0x110, 0x120, 0x101];
        assert!(!all_persistent(&three) && !persistent(&three, 0x100));
        assert!(persistent(&three, 0x101));
    }
}
