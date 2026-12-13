// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Pass witnesses: hints a pass gives the translation validator about the relation between
//! the function before and after it (credible compilation, Rinard and Marinov 1999).
//!
//! A witness is untrusted: the validator (`sir-tv`) uses its entries as candidate
//! invariants and checks every one; a wrong or missing witness only costs the unbounded
//! proof, never soundness (docs/translation-validation.md, "Control flow and loops").

use crate::ir::{Type, Value};

/// A memory word that a loop keeps in a register after the pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HomeHint {
    /// The loop header (a block index of the function after the pass).
    pub header: u32,
    /// The address of the word, a value of both functions defined outside the loop.
    pub addr: Value,
    /// The type kept in the register.
    pub ty: Type,
}

/// What a pass tells the validator.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Witness {
    /// Words promoted to registers (scalar promotion of loop memory).
    pub homes: Vec<HomeHint>,
}

impl Witness {
    // TRLC-LINKS: REQ-TC-107
    /// Whether the witness says nothing.
    pub fn is_empty(&self) -> bool {
        self.homes.is_empty()
    }
}
