// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The machine model as the engine sees it (docs/design/ksyn.md section 4). Every number comes
//! from the shared model `sharc_isa::machine` and every encoding rule from the toolchain's
//! encoder; nothing here is a second copy of a timing table.

use sharc_isa::compute::{Compute, MfAlu, MfMul};
use sharc_isa::machine::{Dep, Hazard, Machine, PmConflict};
use sharc_isa::target::Cpu;

/// Operand roles in a multiplier/ALU multifunction compute (PGR 12-14).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Role {
    MulX,
    MulY,
    AluX,
    AluY,
}

/// The four roles, in field order.
pub const ROLES: [Role; 4] = [Role::MulX, Role::MulY, Role::AluX, Role::AluY];

/// The machine model of one target.
#[derive(Clone, Copy, Debug)]
pub struct Model {
    pub cpu: Cpu,
    m: &'static dyn Machine,
    /// Registers allowed in each role (bit r = register r), from the encoder's rule.
    groups: [u16; 4],
    /// Lane stores as one conditional store each (`IF TF DM(..) = R`, BTF set in PEx only,
    /// REQ-TC-902) where [`crate::prep::Ctx::tf_lane`] allows; on by default: the
    /// other form stores a DAG register, which SIMD writes to both words, so it costs two mode
    /// changes.
    pub tf: bool,
    /// [`Model::clear_dist`] of each hazard (by [`hazard_index`]), [`Model::result_lat`] and
    /// [`Model::load_lat`], read once from the shared model (REQ-TC-1060): the scheduler asks
    /// for them in its innermost loops.
    clear: [i32; HAZARDS.len()],
    result: i32,
    load: i32,
}

/// Every hazard of the shared model, in the order of [`hazard_index`].
const HAZARDS: [Hazard; 11] = [
    Hazard::DagLoadToAddr,
    Hazard::CondPostModToUse,
    Hazard::CjumpToI67,
    Hazard::MulOperandsFresh,
    Hazard::FmulToFixed,
    Hazard::CondBranchAfterCompute,
    Hazard::MulFlagsAfterMul,
    Hazard::IopWriteBackToBack,
    Hazard::TwoCycleResult,
    Hazard::Dp64Forward,
    Hazard::DagImmToAddr,
];

/// [`HAZARDS`] holds every hazard: a new one does not compile until it is listed here and
/// there (`numbers_read_once_are_the_shared_models` checks the order).
const _: fn(Hazard) = |h| match h {
    Hazard::DagLoadToAddr
    | Hazard::CondPostModToUse
    | Hazard::CjumpToI67
    | Hazard::MulOperandsFresh
    | Hazard::FmulToFixed
    | Hazard::CondBranchAfterCompute
    | Hazard::MulFlagsAfterMul
    | Hazard::IopWriteBackToBack
    | Hazard::TwoCycleResult
    | Hazard::Dp64Forward
    | Hazard::DagImmToAddr => {}
};

// TRLC-LINKS: REQ-TC-1060
/// The place of hazard `h` in [`HAZARDS`]: its declaration order, which [`HAZARDS`] keeps.
const fn hazard_index(h: Hazard) -> usize {
    h as usize
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-1060
/// The smallest distance (in instructions) at which hazard `h` no longer stalls on `m`.
fn clear_of(m: &dyn Machine, h: Hazard) -> i32 {
    (1..8).find(|&d| m.stall(h, d) == 0).unwrap_or(8) as i32
}

// TRLC-LINKS: REQ-TC-781
/// A multifunction compute with every field at the first register of its group, then `role`
/// set to `r`.
fn probe(role: Role, r: u8) -> Compute {
    let mut f = [0u8, 4, 8, 12];
    f[role as usize] = r;
    Compute::MulAlu {
        mul: MfMul::FMul,
        alu: MfAlu::FAdd,
        rm: 0,
        ra: 0,
        xm: f[0],
        ym: f[1],
        xa: f[2],
        ya: f[3],
    }
}

impl Model {
    // TRLC-LINKS: REQ-TC-783
    /// The model of `cpu`.
    pub fn new(cpu: Cpu) -> Model {
        let groups = ROLES.map(|role| {
            (0..16u8)
                .filter(|&r| sharc_as::cpat::mf_ranges_ok(&probe(role, r)))
                .fold(0u16, |m, r| m | 1 << r)
        });
        let m = cpu.machine();
        Model {
            cpu,
            m,
            groups,
            tf: true,
            clear: HAZARDS.map(|h| clear_of(m, h)),
            result: m.latency(Dep::TwoCycleResult),
            load: m.latency(Dep::True),
        }
    }

    // TRLC-LINKS: REQ-TC-902
    /// The model with conditional lane stores on (`tf`) or off.
    pub fn with_tf(self, tf: bool) -> Model {
        Model { tf, ..self }
    }
    // TRLC-LINKS: REQ-TC-783
    /// The shared timing model.
    pub fn machine(&self) -> &'static dyn Machine {
        self.m
    }
    // TRLC-LINKS: REQ-TC-781
    /// Registers allowed in `role` of a multifunction compute (bit mask).
    pub fn group(&self, role: Role) -> u16 {
        self.groups[role as usize]
    }
    // TRLC-LINKS: REQ-TC-783
    /// Instructions from a float ALU or multiplier result to a compute reading it.
    pub fn result_lat(&self) -> i32 {
        self.result
    }
    // TRLC-LINKS: REQ-TC-783
    /// Instructions from a load or register move to an instruction reading its register.
    pub fn load_lat(&self) -> i32 {
        self.load
    }
    // TRLC-LINKS: REQ-TC-783
    /// The smallest distance (in instructions) at which hazard `h` no longer stalls.
    pub fn clear_dist(&self, h: Hazard) -> i32 {
        self.clear[hazard_index(h)]
    }
    // TRLC-LINKS: REQ-TC-859
    /// The last instructions of a hardware loop a CALL that returns with a plain RTS may not
    /// be (ADSP-2146x: three, PGR 4-74; SHARC+: five, PRM 4-41; else the return would need
    /// RTS (LR)).
    pub fn call_tail(&self) -> i32 {
        if self.cpu.core() == sharc_isa::target::Core::SharcPlus {
            5
        } else {
            3
        }
    }
    // TRLC-LINKS: REQ-TC-783
    /// The PM-bus fetch conflict and its cache.
    pub fn pm(&self) -> PmConflict {
        self.m.pm_conflict()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-1060
    /// The numbers read once are the shared model's, for every hazard on every CPU.
    #[test]
    fn numbers_read_once_are_the_shared_models() {
        for (i, &h) in HAZARDS.iter().enumerate() {
            assert_eq!(hazard_index(h), i);
        }
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            let model = Model::new(cpu);
            let m = cpu.machine();
            for h in HAZARDS {
                let live = (1..8).find(|&d| m.stall(h, d) == 0).unwrap_or(8) as i32;
                assert_eq!(model.clear_dist(h), live, "{cpu:?} {h:?}");
            }
            assert_eq!(model.result_lat(), m.latency(Dep::TwoCycleResult));
            assert_eq!(model.load_lat(), m.latency(Dep::True));
        }
    }
}
