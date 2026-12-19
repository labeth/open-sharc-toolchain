// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! `sir`: a typed SSA intermediate representation for SHARC DSP code.
//!
//! * [`ir`]: modules, functions, blocks (with block parameters instead of phis), and the
//!   instruction set: integer, fractional (1.31, 0.32) and float (32-bit, 40-bit extended,
//!   software 64-bit) arithmetic with saturation and rounding flags, the 80-bit multiplier
//!   accumulator, circular-buffer pointers, two-lane SIMD vectors, and word-addressed memory
//!   in the DM and PM address spaces.
//! * [`text`]: the text form (printer and parser).
//! * [`verify`]: structural, typing and SSA-dominance checks.
//! * [`facts`]: what producers promise (`noalias`, `private`, `ring`, `ronly`, `init_const`)
//!   or hint (`prob`, `lanes`), the rules and the interpreter's checks of the promises.
//! * [`interp`]: the reference interpreter; its results define the IR semantics.
//! * [`arith`]: bit-exact SHARC arithmetic from the Programming Reference (PGR).
//! * [`build`]: a small builder API used by frontends.
//! * [`witness`]: hints of passes for the translation validator (untrusted).
//! * [`dpplus`]: the target's `double` model (IEEE soft double, or the SHARC+ hardware).
//!
//! Semantics never depend on mode bits: rounding, saturation and boundaries are explicit in
//! each operation. The backend maps them onto the MODE1 setting fixed by the ABI
//! (`docs/abi.md`).

pub mod arith;
pub mod boolarith;
pub mod boolrange;
pub mod build;
pub mod canon;
pub mod clock;
pub mod cmpremat;
pub mod cntrebase;
pub mod colddemote;
pub mod demote;
pub mod dpplus;
pub mod dupcarry;
mod evcarry;
pub mod evchain;
pub mod evgate;
pub mod evhoist;
pub mod facts;
pub mod fieldver;
pub mod fminmax;
pub mod freq;
pub mod guard;
pub mod ifconv;
pub mod interchange;
pub mod interp;
pub mod ir;
pub mod jam;
mod jamdep;
mod jamhoist;
mod jamloop;
mod jamsplit;
pub mod lanecheck;
pub mod laneinterleave;
pub mod latch;
mod loopcopy;
pub mod memo;
pub mod negmul;
mod noalias;
pub mod opt;
pub mod pairlayout;
mod pairstreams;
pub mod reassoc;
mod region;
mod rejoin;
pub mod ring;
pub mod sink;
mod span;
mod steadymem;
pub mod streams;
pub mod text;
pub mod unroll;
pub mod unswitch;
pub mod verify;
pub mod vrange;
mod wavefront;
pub mod witness;

pub use interp::{Interp, Val};
pub use ir::*;
pub use text::parse_module;
pub use verify::verify_module;
#[cfg(kani)]
mod kani_proofs;
