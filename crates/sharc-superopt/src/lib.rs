// ENGMODEL-OWNER-UNIT: FU-TC-SUPEROPT
//! `sharc-superopt`: finds shorter equivalent SHARC instruction sequences for the windows
//! that sharc-cc actually emits, and proves each rewrite with SMT solvers.
//!
//! * [`mine`]: collects straight-line windows of final machine IR (at the `after-peep`
//!   hook point, where `peep_proven` runs) and counts them by shape (registers renamed in
//!   order of appearance, register liveness after the window recorded).
//! * [`sem`]: a concrete executor of the instruction subset (as mirsim).
//! * [`smt`]: its SMT encoding, exact or with uninterpreted operations.
//! * [`rules`]: enumeration of every instance of each `sharc_cc::peep_proven` rule and its
//!   proof query.

pub mod mine;
pub mod rules;
pub mod search;
pub mod sem;
pub mod smt;
