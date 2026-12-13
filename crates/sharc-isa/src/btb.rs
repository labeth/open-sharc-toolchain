// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! The branch predictor of the machine model ([`crate::machine::Machine::predictor`]): one
//! definition shared by the simulator's SHARC+ timing, the kernel engine's evaluator and the
//! WCET analyser's worst branch cost (ADR-TC-SHARCPLUS-TIMING).
//!
//! SHARC+ (PRM rev 1.5 pp. 4-11..4-13, table 4-4; register reset values table 31-1:
//! SHBTB_CFG = 0, so the BTB is on with return and indirect prediction): 256 entries, 2 ways x
//! 128 sets, each with the branch address (tag), the target and a 2-bit saturating counter;
//! LRU replacement. A hit predicts taken when the counter is 2 or 3. The counter moves toward
//! the outcome when the branch resolves; a branch that missed gets an entry. Not published,
//! chosen here (simulator docs/open-questions.md, SHARC+ section): the set index (the low
//! bits of the branch address), a new entry's counter (2 for a taken branch, 1 for a
//! not-taken one), and RTS prediction as always right (the hardware return prediction from
//! the PC stack, enabled at reset).
//!
//! Cycles lost (table 4-4, non-delayed / delayed): predicted taken and taken with the right
//! target 2/0; predicted not taken and not taken 0; predicted taken but not taken 11/11; no
//! usable prediction but taken: the machine's unpredicted branch cost
//! ([`crate::machine::Machine::flow_cost`]: 11/9 conditional, 6/4 unconditional); a wrong
//! target, found at the M1 stage, 6/4 (PRM 4-11: "the six stages of the pipeline from the
//! Fetch (F1) to Decode (D2) stages are flushed"). The ADSP-2146x has no predictor: every
//! branch costs the unpredicted cost.

use crate::machine::{Flow, Machine};

/// A target's branch predictor: its geometry and the cycles of predicted outcomes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Predictor {
    pub sets: u32,
    pub ways: u32,
    /// Predicted taken, taken to the predicted target: [non-delayed, delayed].
    pub right: [u32; 2],
    /// Predicted taken, not taken.
    pub wrong_direction: u32,
    /// Predicted taken, taken to another target: [non-delayed, delayed].
    pub wrong_target: [u32; 2],
}

/// The SHARC+ predictor (table 4-4).
pub const SHARC_PLUS: Predictor = Predictor {
    sets: 128,
    ways: 2,
    right: [2, 0],
    wrong_direction: 11,
    wrong_target: [6, 4],
};

/// A resolved branch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Branch {
    pub pc: u32,
    pub taken: bool,
    /// The target when taken.
    pub target: u32,
    pub conditional: bool,
    pub delayed: bool,
    /// The predictor does not predict it (masked, PRM 4-13 "BTB Scenarios When Prediction
    /// Is Ignored", or an RTI / JUMP (CI) / hardware loop, PRM 4-11).
    pub masked: bool,
}

/// One entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Entry {
    pc: u32,
    target: u32,
    counter: u8,
}

/// The branch target buffer of a machine (empty and never predicting without a predictor).
#[derive(Clone, Debug)]
pub struct Btb {
    /// Enabled (SHARC+: SHBTB_CFG.DIS clear, the reset state).
    pub enabled: bool,
    p: Option<Predictor>,
    /// The unpredicted cost of a taken branch: [conditional][delayed].
    unpredicted: [[u32; 2]; 2],
    /// Per set, its entries, most recently used first.
    sets: Vec<Vec<Entry>>,
}

impl Btb {
    // TRLC-LINKS: REQ-TC-095, REQ-TC-783
    /// The empty buffer of machine `m`.
    pub fn new(m: &dyn Machine) -> Self {
        let p = m.predictor();
        let cost = |conditional, delayed| {
            m.flow_cost(Flow::Branch {
                delayed,
                conditional,
            })
        };
        Btb {
            enabled: p.is_some(),
            p,
            unpredicted: [
                [cost(false, false), cost(false, true)],
                [cost(true, false), cost(true, true)],
            ],
            sets: vec![Vec::new(); p.map_or(0, |p| p.sets as usize)],
        }
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-783
    /// Cycles `b` loses without a usable prediction.
    fn unpredicted(&self, b: &Branch) -> u32 {
        if b.taken {
            self.unpredicted[b.conditional as usize][b.delayed as usize]
        } else {
            0
        }
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-783
    /// Cycles `b` loses when entry `e` predicts it.
    fn predicted(&self, p: &Predictor, b: &Branch, e: Entry) -> u32 {
        match (e.counter >= 2, b.taken) {
            (true, true) if e.target == b.target => p.right[b.delayed as usize],
            (true, true) => p.wrong_target[b.delayed as usize],
            (true, false) => p.wrong_direction,
            (false, _) => self.unpredicted(b),
        }
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-783
    /// Resolve a branch: the cycles it loses, and the buffer's update.
    pub fn resolve(&mut self, b: &Branch) -> u32 {
        let Some(p) = self.p.filter(|_| self.enabled && !b.masked) else {
            return self.unpredicted(b);
        };
        let set = b.pc as usize % self.sets.len();
        let Some(k) = self.sets[set].iter().position(|e| e.pc == b.pc) else {
            let cost = self.unpredicted(b);
            self.allocate(&p, set, b);
            return cost;
        };
        let mut e = self.sets[set].remove(k);
        let cost = self.predicted(&p, b, e);
        e.counter = if b.taken {
            (e.counter + 1).min(3)
        } else {
            e.counter.saturating_sub(1)
        };
        if b.taken {
            e.target = b.target;
        }
        self.sets[set].insert(0, e);
        cost
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-783
    /// Enter a branch that missed, replacing the least recently used way.
    fn allocate(&mut self, p: &Predictor, set: usize, b: &Branch) {
        let s = &mut self.sets[set];
        s.truncate(p.ways as usize - 1);
        s.insert(
            0,
            Entry {
                pc: b.pc,
                target: b.target,
                counter: if b.taken { 2 } else { 1 },
            },
        );
    }
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-110
/// The most cycles a branch can lose on machine `m` whatever the predictor holds: taken, its
/// unpredicted cost (no prediction is worse); not taken, a conditional branch predicted
/// taken costs the wrong direction (none without a predictor).
pub fn worst(m: &dyn Machine, (conditional, delayed): (bool, bool), taken: bool) -> u32 {
    if taken {
        return m.flow_cost(Flow::Branch {
            delayed,
            conditional,
        });
    }
    match m.predictor() {
        Some(p) if conditional => p.wrong_direction,
        _ => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::target::Cpu;

    fn plus() -> Btb {
        Btb::new(Cpu::Adsp2156x.machine())
    }

    fn br(taken: bool, conditional: bool) -> Branch {
        Branch {
            pc: 0x9_0100,
            taken,
            target: 0x9_0200,
            conditional,
            delayed: false,
            masked: false,
        }
    }

    // TRLC-LINKS: REQ-TC-095
    /// Table 4-4: an unconditional jump misses once (6), then hits (2); delayed 4, then 0.
    #[test]
    fn unconditional_jump_learns() {
        let mut b = plus();
        let j = br(true, false);
        let costs: Vec<u32> = (0..3).map(|_| b.resolve(&j)).collect();
        assert_eq!(costs, [6, 2, 2]);
        let mut b = plus();
        let d = Branch { delayed: true, ..j };
        assert_eq!([b.resolve(&d), b.resolve(&d)], [4, 0]);
    }

    // TRLC-LINKS: REQ-TC-095
    /// Table 4-4: a conditional branch, taken then not taken then taken: miss 11, mispredict
    /// 11/11, and a not-taken branch predicted not taken costs nothing.
    #[test]
    fn conditional_branch_predictions() {
        let mut b = plus();
        let costs = [true, false, false, false, true].map(|t| b.resolve(&br(t, true)));
        assert_eq!(costs, [11, 11, 0, 0, 11]);
    }

    // TRLC-LINKS: REQ-TC-095
    /// A changed target (indirect branch) is found at M1: 6/4; masked branches are not
    /// predicted.
    #[test]
    fn wrong_target_and_masking() {
        let mut b = plus();
        let j = br(true, false);
        b.resolve(&j);
        let moved = Branch {
            target: 0x9_0300,
            ..j
        };
        assert_eq!(b.resolve(&moved), 6);
        let masked = Branch { masked: true, ..j };
        assert_eq!(b.resolve(&masked), 6);
    }

    // TRLC-LINKS: REQ-TC-095
    /// Two ways per set: two branches 128 words apart both stay; a third evicts the least
    /// recently used.
    #[test]
    fn two_way_lru() {
        let mut b = plus();
        let at = |pc| Branch {
            pc,
            ..br(true, false)
        };
        let (x, y, z) = (at(0x9_0000), at(0x9_0080), at(0x9_0100));
        let first = [x, y, x, y].map(|j| b.resolve(&j));
        assert_eq!(first, [6, 6, 2, 2]);
        b.resolve(&z);
        assert_eq!([b.resolve(&y), b.resolve(&x)], [2, 6]);
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-110
    /// Without a predictor (ADSP-2146x) every taken branch costs the flow cost, and the worst
    /// costs bound every predicted outcome.
    #[test]
    fn no_predictor_and_worst() {
        let a = Cpu::Adsp2146x.machine();
        let mut b = Btb::new(a);
        assert_eq!(
            [b.resolve(&br(true, true)), b.resolve(&br(true, true))],
            [3, 3]
        );
        assert_eq!(worst(a, (true, false), false), 0);
        let p = Cpu::Adsp2156x.machine();
        assert_eq!(worst(p, (true, false), false), 11);
        assert_eq!(worst(p, (false, true), true), 4);
    }
}
