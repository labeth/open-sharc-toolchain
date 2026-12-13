// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! `sir-smt`: the meaning of `sir` operations as SMT-LIB2 terms, and a driver for the `z3`
//! binary.
//!
//! * [`term`]: hash-consed terms over Booleans, bit-vectors and word memories (arrays from
//!   32-bit addresses to 32-bit words), with constant folding on construction.
//! * [`sem`]: every pure `sir` instruction as a term, bit-exact with [`sir::interp`] and
//!   [`sir::arith`] for integer, fractional, pointer, accumulator, circular-buffer and vector
//!   operations and for the bit-level float operations (compare, negate, absolute value,
//!   min/max, copysign). Rounding float arithmetic and float conversions are uninterpreted
//!   functions (one per operation, type and flags) unless every operand is a constant, in
//!   which case [`sir::interp::eval_pure`] computes the exact result.
//! * [`solver`]: runs `z3 -in` on a script, with a timeout, and reads back values. No solver
//!   on the `PATH` is reported as [`solver::Answer::Unknown`], never as a proof.
//!
//! The solver is a separate process speaking SMT-LIB2, so building this crate needs no C
//! library or bindings (decision in `model/decisions.yml`).

pub mod blast;
pub mod sem;
pub mod solver;
pub mod term;

pub use term::{Ctx, Sort, T};
