// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! The machine timing model: one definition of the cycle costs of a target, shared by the
//! compiler's scheduler (sharc-cc `sched.rs`), the WCET analyser (sharc-wcet `pipe.rs`,
//! `explore.rs`, `timing.rs`) and, later, the simulator's stall charging, so the three cannot
//! drift apart (ADR-TC-SHARCPLUS-TIMING).
//!
//! The model is an issue model: every instruction takes one cycle, plus the stalls a hazard
//! with an instruction `d` places earlier causes ([`Machine::stall`]), plus the cycles of the
//! instruction itself ([`Machine::extra`]); changes of flow lose [`Machine::flow_cost`] cycles.
//! [`Machine::latency`] is the scheduler's view of the same stalls: the distance in
//! instructions at which a dependent instruction no longer stalls.
//!
//! [`Adsp2146x`] is exactly the model the tools used before the trait existed (PGR rev 2.4
//! pages per value). [`SharcPlus`] holds the values the SHARC+ Core Programming Reference
//! (PRM rev 1.5, tables 4-35..4-43 pp. 4-64..4-68) gives for the same events plus the
//! two-cycle float and multiply results; [`Machine::flow_cost`] charges branches as not
//! predicted (BTB miss or mispredict), and [`Machine::predictor`] gives the SHARC+ branch
//! predictor that [`crate::btb::Btb`] runs (none on the 2146x).

use crate::btb::Predictor;
use crate::insn::BitOp;
use crate::target::Cpu;
use crate::{Insn, Kind, MoveReg, Ureg};

/// A hazard between an earlier instruction (the event) and the current one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Hazard {
    /// A DAG register (I, M, L, B) loaded, then used to generate an address or as an indirect
    /// branch target.
    DagLoadToAddr,
    /// A conditional post-modify of an I register, then any use of that I register.
    CondPostModToUse,
    /// CJUMP (or RFRAME), then I6/I7 used or read.
    CjumpToI67,
    /// Both multiplier operands written by the ALU or multiplier just before.
    MulOperandsFresh,
    /// A floating-point multiply, then a fixed-point operand of the next compute.
    FmulToFixed,
    /// A compute (setting the condition), then a conditional branch or return.
    CondBranchAfterCompute,
    /// A multiply, then a branch on a multiplier condition (MV, MN), beyond
    /// [`Hazard::CondBranchAfterCompute`].
    MulFlagsAfterMul,
    /// Back-to-back writes of peripheral (IOP) registers.
    IopWriteBackToBack,
    /// A floating-point ALU or a multiplier result (a two-cycle unit on SHARC+), then a
    /// compute using it, or a move of it out of the processing element.
    TwoCycleResult,
    /// Into or out of a SHARC+ 64-bit compute: a register a compute or load writes, then a
    /// 64-bit compute reading it, or a 64-bit result, then a compute reading it.
    Dp64Forward,
    /// An I or M register written with an immediate, then used to generate an address.
    DagImmToAddr,
}

/// A change of flow.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Flow {
    /// A taken jump, call or return; `delayed`: `(DB)`; `conditional`: on a condition just set.
    Branch { delayed: bool, conditional: bool },
    /// The loop-stack pop of `JUMP (LA)`.
    LoopAbort,
    /// Leaving an arithmetic-condition DO loop.
    ArithLoopExit,
    /// Leaving a counter DO loop of `len` instructions.
    CounterLoopExit { len: i64 },
}

/// Cycles an instruction costs beyond its issue cycle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Extra {
    /// A write of MODE1 or MODE2 (see [`mode_write_extra`]).
    ModeWrite,
    /// A bit set, clear or toggle of MODE1's PEYEN alone (SIMD on or off).
    SimdModeToggle,
    /// One status stack push or pop.
    StatusStackOp,
    /// A counter DO UNTIL of a 1, 2 or 4 instruction body.
    ShortCounterLoopSetup,
    /// A branch on NOT LCE, then an instruction changing LCE.
    NotLceBranchThenLceChange,
    /// A DM and a PM access to the same memory block.
    DmPmSameBlock,
    /// A DM access to the block instructions are fetched from (per access).
    FetchBlockConflict,
    /// Peripheral IOP register read / write, worst case.
    IopPeriphRead,
    IopPeriphWrite,
    /// Core IOP register read / write.
    IopCoreRead,
    IopCoreWrite,
    /// A 64-bit add, subtract, compare or multiply (SHARC+), unconditional stalls.
    Dp64Arith,
    /// A 64-bit FIX, TRUNC or CVT to single (SHARC+), unconditional stalls.
    Dp64Narrow,
}

/// A dependence between two operations, for the scheduler.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Dep {
    /// Read after write.
    True,
    /// Write after write.
    Output,
    /// Write after read.
    Anti,
    /// Two accesses to possibly the same address, one a store.
    Memory,
    /// A DAG register loaded, then used for an address ([`Hazard::DagLoadToAddr`]).
    DagLoadToAddr,
    /// Both multiplier operands from the previous compute ([`Hazard::MulOperandsFresh`]).
    MulOperandsFresh,
    /// A floating-point ALU or multiplier result used by a compute
    /// ([`Hazard::TwoCycleResult`]).
    TwoCycleResult,
    /// Into or out of a 64-bit compute ([`Hazard::Dp64Forward`]).
    Dp64Forward,
    /// A DAG register written with an immediate, then used for an address
    /// ([`Hazard::DagImmToAddr`]).
    DagImmToAddr,
}

/// The timing of a target.
pub trait Machine: Sync + core::fmt::Debug {
    fn cpu(&self) -> Cpu;
    /// Stall cycles of an instruction when the event of `h` is `distance` instructions earlier
    /// (1 = the previous instruction).
    fn stall(&self, h: Hazard, distance: u32) -> u32;
    /// Cycles lost by a change of flow.
    fn flow_cost(&self, f: Flow) -> u32;
    /// Cycles of an instruction beyond its issue cycle.
    fn extra(&self, e: Extra) -> u32;
    /// Extra cycles of a counter DO loop of `len` instructions that may run fewer than its
    /// minimum iterations (`min_iterations`: the smallest count it may run).
    fn short_loop_extra(&self, len: i64, min_iterations: i64) -> u32;
    /// Instructions from the producer to the consumer of a dependence that avoid a stall (0:
    /// both may share an instruction).
    fn latency(&self, d: Dep) -> i32;
    /// The PM-bus data access conflict with instruction fetch and its conflict cache.
    fn pm_conflict(&self) -> PmConflict;
    /// The branch predictor, if the target has one ([`crate::btb`]).
    fn predictor(&self) -> Option<Predictor>;
}

/// A PM-bus data access by an instruction running from internal memory conflicts with the
/// fetch of the instruction `distance` instructions later on the executed path; a conflict
/// cache of `sets` sets (by instruction address bits) of `ways` entries with LRU replacement
/// holds the fetched instruction: a hit costs nothing, a miss stalls one cycle and fills it.
/// `follows_loop`: the conflicting fetch is taken along the loop-back of a hardware loop
/// (SHARC+); otherwise it is the sequential address (ADSP-2146x).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PmConflict {
    pub distance: u32,
    pub sets: u32,
    pub ways: u32,
    pub follows_loop: bool,
}

/// The ADSP-2146x (PGR rev 2.4).
#[derive(Clone, Copy, Debug, Default)]
pub struct Adsp2146x;

/// Stalls after the event in the previous instruction and in the one before (PGR pages).
const STALLS_2146X: [(Hazard, [u32; 2]); 11] = [
    // PGR 4-111 (table 4-53), indirect branches PGR 4-114; an immediate as a load
    (Hazard::DagLoadToAddr, [2, 1]),
    (Hazard::DagImmToAddr, [2, 1]),
    // PGR 4-117
    (Hazard::CondPostModToUse, [2, 1]),
    // PGR 4-119
    (Hazard::CjumpToI67, [2, 1]),
    // PGR 4-111
    (Hazard::MulOperandsFresh, [1, 0]),
    // PGR 4-118
    (Hazard::FmulToFixed, [1, 0]),
    // PGR 4-115 case 1, 4-116 case 2
    (Hazard::CondBranchAfterCompute, [1, 0]),
    (Hazard::MulFlagsAfterMul, [1, 0]),
    // PGR table 7-2
    (Hazard::IopWriteBackToBack, [1, 0]),
    // every result is ready for the next instruction (PGR 3-34)
    (Hazard::TwoCycleResult, [0, 0]),
    // no 64-bit computes on the 2146x
    (Hazard::Dp64Forward, [0, 0]),
];

/// Cycles of an instruction beyond its issue cycle (PGR pages).
const EXTRAS_2146X: [(Extra, u32); 11] = [
    // PGR A-2 effect latency, 4-40 status stack; PEYEN is a MODE1 bit like any other
    (Extra::ModeWrite, 1),
    (Extra::SimdModeToggle, 1),
    (Extra::StatusStackOp, 1),
    // PGR 4-119
    (Extra::ShortCounterLoopSetup, 1),
    // PGR 4-116 case 3
    (Extra::NotLceBranchThenLceChange, 2),
    // PGR 4-110, 7-20 rule 1; 4-83 "Block Conflicts"
    (Extra::DmPmSameBlock, 1),
    (Extra::FetchBlockConflict, 1),
    // PGR table 7-2: conditional read 10, aborted write 4 (with the hold-off cycle)
    (Extra::IopPeriphRead, 10),
    (Extra::IopPeriphWrite, 4),
    (Extra::IopCoreRead, 3),
    (Extra::IopCoreWrite, 2),
];

/// SHARC+ stalls behind the previous instruction (PRM rev 1.5 tables).
const STALLS_PLUS: [(Hazard, u32); 11] = [
    // table 4-38 row 1 p. 4-66 gives 4 stalls; table 4-44 p. 4-69 lists the ADSP-SC58x with
    // the 5-stage parts (2 cycles, same register number). The conservative 4 is used (a
    // schedule spaced for 4 loses nothing if silicon needs 2; open question #sp-dag-stall);
    // indirect branches table 4-40 row 3
    (Hazard::DagLoadToAddr, 4),
    // table 4-38 row 3
    (Hazard::CondPostModToUse, 5),
    // table 4-40 rows 1-2
    (Hazard::CjumpToI67, 6),
    // table 4-36 case 2: N-1 two, N-2 one
    (Hazard::MulOperandsFresh, 2),
    // table 4-36 case 3
    (Hazard::FmulToFixed, 0),
    // the condition-set-to-branch cost is in the branch flush (table 4-39 row 2)
    (Hazard::CondBranchAfterCompute, 0),
    (Hazard::MulFlagsAfterMul, 0),
    // no IOP register space on SHARC+ (system MMRs are memory, DS-2156x table 6)
    (Hazard::IopWriteBackToBack, 0),
    // table 4-36 case 1 p. 4-65 (floating-point compute or multiply to the next compute) and
    // table 4-43 p. 4-68 (to a register outside the PE): one stall
    (Hazard::TwoCycleResult, 1),
    // table 4-37 p. 4-66: into or out of a 64-bit compute, N-1 two stalls, N-2 one
    (Hazard::Dp64Forward, 2),
    // table 4-38 row 4 p. 4-66: an immediate DAG register load stalls nothing
    (Hazard::DagImmToAddr, 0),
];

/// Cycles of an instruction beyond its issue cycle on SHARC+ (PRM rev 1.5 tables).
const EXTRAS_PLUS: [(Extra, u32); 13] = [
    // table 4-42 p. 4-67 row "SREG or SYSCTL update to N+2 instruction": 5 (control
    // dependence); row "Bit set/clear MODE1 PEYEN to N+2 instruction": 0
    (Extra::ModeWrite, 5),
    (Extra::SimdModeToggle, 0),
    // not in the PRM stall tables: as the 2146x
    (Extra::StatusStackOp, 1),
    // table 4-41: start of a 1, 2, 4 instruction loop
    (Extra::ShortCounterLoopSetup, 0),
    // table 4-41: write to CCNTR to an LCE based instruction
    (Extra::NotLceBranchThenLceChange, 1),
    // table 4-35
    (Extra::DmPmSameBlock, 1),
    (Extra::FetchBlockConflict, 1),
    // core MMR accesses 0-4 (table 4-43); peripheral registers are system MMRs whose
    // latency the PRM does not give (open question #sp-l2-latency)
    (Extra::IopPeriphRead, 4),
    (Extra::IopPeriphWrite, 4),
    (Extra::IopCoreRead, 4),
    (Extra::IopCoreWrite, 4),
    // table 3-13 pp. 3-23..3-24 "No. of Stalls (Unconditional)"
    (Extra::Dp64Arith, 5),
    (Extra::Dp64Narrow, 2),
];

/// MODE1's SIMD enable bit (PGR A-3).
const MODE1_PEYEN: u32 = 0x20_0000;

// TRLC-LINKS: REQ-TC-110, REQ-TC-095
/// Whether `u` is MODE1 or MODE2.
fn is_mode(u: Ureg) -> bool {
    u == Ureg::MODE1 || u == Ureg::MODE2
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-095
/// Cycles of bit operation `op` with mask `data` on system register `sreg` beyond its issue
/// cycle: on MODE1 or MODE2 [`Extra::ModeWrite`], except a set, clear or toggle of MODE1's
/// PEYEN alone, [`Extra::SimdModeToggle`]; nothing on other registers.
pub fn bit_op_extra(m: &dyn Machine, (op, sreg, data): (BitOp, Ureg, u32)) -> u32 {
    if !is_mode(sreg) {
        return 0;
    }
    let toggle =
        sreg == Ureg::MODE1 && data == MODE1_PEYEN && !matches!(op, BitOp::Tst | BitOp::Xor);
    m.extra(if toggle {
        Extra::SimdModeToggle
    } else {
        Extra::ModeWrite
    })
}

// TRLC-LINKS: REQ-TC-110, REQ-TC-095
/// Cycles of the MODE1 / MODE2 writes of `insn` beyond its issue cycle: a bit operation
/// ([`bit_op_extra`]), a register transfer or immediate load into a mode register, and each
/// memory load into one ([`Extra::ModeWrite`] each).
pub fn mode_write_extra(m: &dyn Machine, insn: &Insn) -> u32 {
    let kind = match insn.kind {
        Kind::Bit { op, sreg, data } => bit_op_extra(m, (op, sreg, data)),
        Kind::UregMove { dst, .. } | Kind::LoadImm { dst, .. } if is_mode(dst) => {
            m.extra(Extra::ModeWrite)
        }
        _ => 0,
    };
    let loads = insn
        .mv
        .iter()
        .flatten()
        .filter(|mv| !mv.write && matches!(mv.reg, MoveReg::Reg(u) if is_mode(u)))
        .map(|_| m.extra(Extra::ModeWrite))
        .sum::<u32>();
    kind + loads
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-110
/// Scheduler latency: the next instruction (1), or the same one for an anti dependence (0),
/// plus the stall of the hazard the dependence is.
fn latency_from_stalls(m: &dyn Machine, d: Dep) -> i32 {
    let h = match d {
        Dep::True | Dep::Output | Dep::Memory => return 1,
        Dep::Anti => return 0,
        Dep::DagLoadToAddr => Hazard::DagLoadToAddr,
        Dep::MulOperandsFresh => Hazard::MulOperandsFresh,
        Dep::TwoCycleResult => Hazard::TwoCycleResult,
        Dep::Dp64Forward => Hazard::Dp64Forward,
        Dep::DagImmToAddr => Hazard::DagImmToAddr,
    };
    1 + m.stall(h, 1) as i32
}

impl Machine for Adsp2146x {
    // TRLC-LINKS: REQ-TC-110, REQ-TC-090
    fn cpu(&self) -> Cpu {
        Cpu::Adsp2146x
    }
    // TRLC-LINKS: REQ-TC-110, REQ-TC-090
    fn stall(&self, h: Hazard, d: u32) -> u32 {
        let row = STALLS_2146X
            .iter()
            .find(|e| e.0 == h)
            .map_or([0, 0], |e| e.1);
        match d {
            1 | 2 => row[d as usize - 1],
            _ => 0,
        }
    }
    // TRLC-LINKS: REQ-TC-110, REQ-TC-090
    fn flow_cost(&self, f: Flow) -> u32 {
        match f {
            // PGR 4-20 table 4-5 (three lost cycles), 4-21 table 4-7 (delayed: one)
            Flow::Branch { delayed: false, .. } => 3,
            Flow::Branch { delayed: true, .. } => 1,
            // PGR 4-119
            Flow::LoopAbort => 1,
            // PGR 4-58: two fetched instructions flushed
            Flow::ArithLoopExit => 2,
            // counter loops exit without a flush (PGR 4-58); short loops are charged at the
            // DO (Extra::ShortCounterLoopSetup, short_loop_extra)
            Flow::CounterLoopExit { .. } => 0,
        }
    }
    // TRLC-LINKS: REQ-TC-110, REQ-TC-090
    fn extra(&self, e: Extra) -> u32 {
        EXTRAS_2146X.iter().find(|x| x.0 == e).map_or(0, |x| x.1)
    }
    // TRLC-LINKS: REQ-TC-110, REQ-TC-090
    fn short_loop_extra(&self, len: i64, lo: i64) -> u32 {
        // PGR 4-59, table 4-16: (length, minimum count without penalty, cycles)
        const T: [(i64, i64, u32); 3] = [(1, 4, 3), (2, 2, 2), (3, 2, 3)];
        T.iter().find(|e| e.0 == len && lo < e.1).map_or(0, |e| e.2)
    }
    // TRLC-LINKS: REQ-TC-110, REQ-TC-090
    fn latency(&self, d: Dep) -> i32 {
        // Every result is ready for the next instruction and all parts of an instruction read
        // before any part writes (PGR 3-34, listings 3-4, 3-5); stalls as in `stall`.
        latency_from_stalls(self, d)
    }
    // TRLC-LINKS: REQ-TC-110, REQ-TC-783
    fn pm_conflict(&self) -> PmConflict {
        // PGR 4-80..4-84: instruction n+2 (the sequential address), 32-entry cache of 16
        // sets x 2, LRU
        PmConflict {
            distance: 2,
            sets: 16,
            ways: 2,
            follows_loop: false,
        }
    }
    // TRLC-LINKS: REQ-TC-110, REQ-TC-783
    fn predictor(&self) -> Option<Predictor> {
        // no branch prediction on the 2146x: taken branches lose PGR table 4-5's cycles
        None
    }
}

/// Another part with the five-stage pipeline of the ADSP-2146x and so its costs (PGR table 1-1,
/// 4-109..4-119).
#[derive(Clone, Copy, Debug)]
pub struct Classic(pub Cpu);

impl Machine for Classic {
    // TRLC-LINKS: REQ-TC-110
    fn cpu(&self) -> Cpu {
        self.0
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-090
    fn stall(&self, h: Hazard, d: u32) -> u32 {
        Adsp2146x.stall(h, d)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-090
    fn flow_cost(&self, f: Flow) -> u32 {
        Adsp2146x.flow_cost(f)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-090
    fn extra(&self, e: Extra) -> u32 {
        Adsp2146x.extra(e)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-090
    fn short_loop_extra(&self, len: i64, lo: i64) -> u32 {
        Adsp2146x.short_loop_extra(len, lo)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-090
    fn latency(&self, d: Dep) -> i32 {
        Adsp2146x.latency(d)
    }

    // TRLC-LINKS: REQ-TC-783
    fn pm_conflict(&self) -> PmConflict {
        Adsp2146x.pm_conflict()
    }

    // TRLC-LINKS: REQ-TC-110
    fn predictor(&self) -> Option<Predictor> {
        Adsp2146x.predictor()
    }
}

/// SHARC+ cores (PRM rev 1.5), provisional: see the module documentation.
#[derive(Clone, Copy, Debug, Default)]
pub struct SharcPlus;

impl Machine for SharcPlus {
    // TRLC-LINKS: REQ-TC-095
    fn cpu(&self) -> Cpu {
        Cpu::Adsp2156x
    }
    // TRLC-LINKS: REQ-TC-095
    fn stall(&self, h: Hazard, d: u32) -> u32 {
        // a stall of n cycles behind the previous instruction is n - (d - 1) behind
        // instruction N - d: the instructions in between cover the rest
        let n = STALLS_PLUS.iter().find(|e| e.0 == h).map_or(0, |e| e.1);
        n.saturating_sub(d.saturating_sub(1))
    }
    // TRLC-LINKS: REQ-TC-095
    fn flow_cost(&self, f: Flow) -> u32 {
        match f {
            // table 4-39 with the BTB missing or mispredicting (no prediction assumed):
            // [conditional][delayed]
            Flow::Branch {
                delayed,
                conditional,
            } => [[6, 4], [11, 9]][conditional as usize][delayed as usize],
            // table 4-42
            Flow::LoopAbort => 4,
            // table 4-41: arithmetic loops and short (1, 2, 4) counter loops flush on exit
            Flow::ArithLoopExit => 11,
            Flow::CounterLoopExit { len } => [0, 11][matches!(len, 1 | 2 | 4) as usize],
        }
    }
    // TRLC-LINKS: REQ-TC-095
    fn extra(&self, e: Extra) -> u32 {
        EXTRAS_PLUS.iter().find(|x| x.0 == e).map_or(0, |x| x.1)
    }
    // TRLC-LINKS: REQ-TC-095
    fn short_loop_extra(&self, _len: i64, _lo: i64) -> u32 {
        // the exit flush of short loops is in flow_cost (table 4-41)
        0
    }
    // TRLC-LINKS: REQ-TC-095
    fn latency(&self, d: Dep) -> i32 {
        latency_from_stalls(self, d)
    }
    // TRLC-LINKS: REQ-TC-095, REQ-TC-783
    fn pm_conflict(&self) -> PmConflict {
        // PRM rev 1.5 pp. 4-48..4-50, table 4-19: instruction n+5; figure 4-9: 32 entries,
        // 16 sets x 2, LRU
        PmConflict {
            distance: 5,
            sets: 16,
            ways: 2,
            follows_loop: true,
        }
    }
    // TRLC-LINKS: REQ-TC-095, REQ-TC-783
    fn predictor(&self) -> Option<Predictor> {
        // PRM rev 1.5 pp. 4-11..4-13, table 4-4
        Some(crate::btb::SHARC_PLUS)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn m() -> &'static dyn Machine {
        Cpu::Adsp2146x.machine()
    }

    // TRLC-LINKS: REQ-TC-090, REQ-TC-095
    /// The 2146x stalls the scheduler and the WCET analyser used before the model existed
    /// (an immediate DAG load as a load; no 64-bit computes).
    #[test]
    fn adsp2146x_stalls() {
        assert_eq!(m().cpu(), Cpu::Adsp2146x);
        let two = [
            Hazard::DagLoadToAddr,
            Hazard::DagImmToAddr,
            Hazard::CondPostModToUse,
            Hazard::CjumpToI67,
        ];
        for h in two {
            assert_eq!([1, 2, 3].map(|d| m().stall(h, d)), [2, 1, 0]);
        }
        let none = [Hazard::TwoCycleResult, Hazard::Dp64Forward];
        let others = STALLS_2146X.iter().filter(|e| !two.contains(&e.0));
        for (h, _) in others.filter(|e| !none.contains(&e.0)) {
            assert_eq!([1, 2].map(|d| m().stall(*h, d)), [1, 0]);
        }
    }

    const fn br(delayed: bool, conditional: bool) -> Flow {
        Flow::Branch {
            delayed,
            conditional,
        }
    }

    // TRLC-LINKS: REQ-TC-090
    #[test]
    fn adsp2146x_flow_and_extras() {
        let flows = [
            (br(false, true), 3),
            (br(true, false), 1),
            (Flow::LoopAbort, 1),
            (Flow::ArithLoopExit, 2),
            (Flow::CounterLoopExit { len: 1 }, 0),
        ];
        for (f, want) in flows {
            assert_eq!(m().flow_cost(f), want, "{f:?}");
        }
        for (e, want) in [
            (Extra::IopPeriphRead, 10),
            (Extra::NotLceBranchThenLceChange, 2),
        ] {
            assert_eq!(m().extra(e), want, "{e:?}");
        }
    }

    // TRLC-LINKS: REQ-TC-090
    #[test]
    fn adsp2146x_loops_and_latencies() {
        let loops = [(1, 1, 3), (2, 1, 2), (3, 1, 3), (4, 1, 0), (1, 4, 0)];
        for (len, lo, want) in loops {
            assert_eq!(m().short_loop_extra(len, lo), want, "{len} {lo}");
        }
        let deps = [
            (Dep::DagLoadToAddr, 3),
            (Dep::MulOperandsFresh, 2),
            (Dep::TwoCycleResult, 1),
            (Dep::True, 1),
            (Dep::Anti, 0),
        ];
        for (d, want) in deps {
            assert_eq!(m().latency(d), want, "{d:?}");
        }
    }

    // TRLC-LINKS: REQ-TC-095
    #[test]
    fn sharc_plus_values() {
        let p = Cpu::Adsp2156x.machine();
        let dag = [1, 4, 5].map(|d| p.stall(Hazard::DagLoadToAddr, d));
        assert_eq!(dag, [4, 1, 0]);
        assert_eq!(p.flow_cost(br(false, true)), 11);
        assert_eq!(p.latency(Dep::DagLoadToAddr), 5);
        assert_eq!(p.latency(Dep::TwoCycleResult), 2);
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-170
    /// The 64-bit rows (PRM tables 4-37, 3-13) and immediate DAG loads (table 4-38 row 4);
    /// the 2146x has no 64-bit computes and keeps its immediate-load stalls.
    #[test]
    fn sharc_plus_dp_and_immediate_rows() {
        let p = Cpu::Adsp2156x.machine();
        let fwd = [1, 2, 3].map(|d| p.stall(Hazard::Dp64Forward, d));
        assert_eq!(fwd, [2, 1, 0]);
        assert_eq!(p.latency(Dep::Dp64Forward), 3);
        assert_eq!(
            (p.extra(Extra::Dp64Arith), p.extra(Extra::Dp64Narrow)),
            (5, 2)
        );
        assert_eq!(p.latency(Dep::DagImmToAddr), 1);
        let a = m();
        assert_eq!(a.latency(Dep::DagImmToAddr), a.latency(Dep::DagLoadToAddr));
        assert_eq!(
            (a.latency(Dep::Dp64Forward), a.extra(Extra::Dp64Arith)),
            (1, 0)
        );
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-110
    /// Mode writes (PRM table 4-42 rows 6-7; PGR A-2): 5 on SHARC+ except a PEYEN-only bit
    /// operation (0); 1 on the 2146x either way; other registers cost nothing.
    #[test]
    fn mode_writes() {
        let (p, a) = (Cpu::Adsp2156x.machine(), m());
        let cases = [
            (p, BitOp::Set, Ureg::MODE1, MODE1_PEYEN, 0),
            (p, BitOp::Clr, Ureg::MODE1, MODE1_PEYEN, 0),
            (p, BitOp::Set, Ureg::MODE1, 0x100_0000, 5),
            (p, BitOp::Set, Ureg::MODE1, MODE1_PEYEN | 0x80_0000, 5),
            (a, BitOp::Set, Ureg::MODE1, MODE1_PEYEN, 1),
            (a, BitOp::Clr, Ureg::MODE1, 0x100_0000, 1),
            (p, BitOp::Set, Ureg::FLAGS, 1, 0),
        ];
        for (mach, op, sreg, data, cost) in cases {
            assert_eq!(
                bit_op_extra(mach, (op, sreg, data)),
                cost,
                "{op:?} {sreg:?} {data:#x}"
            );
        }
    }
}
