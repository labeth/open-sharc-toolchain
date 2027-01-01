// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! SHARC instruction set as data: register codes, conditions, compute fields, instruction
//! forms (decode and encode tables), and the PGR assembly syntax; the targets (`-mcpu=`) with
//! the SHARC+ additions ([`target`], [`dp`]) and the machine timing model ([`machine`]).
//!
//! Sources: SHARC Processor Programming Reference rev 2.4 (PGR), chapters 9-12, for the
//! ADSP-2146x; SHARC+ Core Programming Reference rev 1.5 (PRM), chapters 13-20, for SHARC+.

pub mod compute;
pub mod ureg;

pub use compute::Compute;
pub use ureg::Ureg;
pub mod btb;
pub mod chip;
pub mod cond;
pub mod dis;
pub mod dp;
pub mod icache;
pub mod insn;
pub mod machine;
pub mod seed;
pub mod target;

pub use cond::Cond;
pub use insn::{decode, Addr, EncodeError, FormId, Insn, Kind, Move, MoveReg, Op, Space, Target};
#[cfg(kani)]
mod kani_proofs;
