// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Assembling the engine's instruction text with the toolchain assembler and decoding the
//! words back: encodability, the register fields an instruction really reads, and the input
//! of the timing evaluation all come from the words that will run.

use sharc_isa::target::Cpu;
use sharc_isa::{Insn, Space};

// TRLC-LINKS: REQ-TC-784
/// Assemble instruction lines (no labels needed: branch targets may be external symbols)
/// into the decoded instructions, in order. `Err` holds the assembler's first error.
pub fn assemble(lines: &[String], cpu: Cpu) -> Result<Vec<Insn>, String> {
    let mut text = String::from(".section .text\n");
    for l in lines {
        text += l;
        text += ";\n";
    }
    let opts = sharc_as::Options {
        cpu,
        no_loop_check: false,
        ..Default::default()
    };
    let (obj, diag) = sharc_as::assemble_str("ksyn.s", &text, &opts);
    let Some(obj) = obj else {
        return Err(diag.errors.first().cloned().unwrap_or_default());
    };
    let sec = obj
        .sections
        .iter()
        .find(|s| s.name == ".text")
        .ok_or("no .text section")?;
    sec.data
        .iter()
        .map(|w| sharc_isa::decode(*w, Space::Isa).map_err(|e| format!("{e:?}")))
        .collect()
}

// TRLC-LINKS: REQ-TC-784
/// Assemble one instruction.
pub fn one(line: &str, cpu: Cpu) -> Result<Insn, String> {
    assemble(&[line.to_string()], cpu)?
        .pop()
        .ok_or_else(|| "no instruction".to_string())
}
