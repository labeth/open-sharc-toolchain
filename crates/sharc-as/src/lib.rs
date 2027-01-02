// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! `sharc-as`: assembler for the ADSP-2146x SHARC and, with `-mcpu=adsp-2156x`, the SHARC+
//! instruction set (sharc_isa::target).
//!
//! Instruction syntax as printed in the SHARC Processor Programming Reference (rev 2.4,
//! ch. 9-11), so manual examples assemble verbatim; ISA (48-bit) instructions. Directives and
//! the section model: `docs/assembler.md`. Output: ELF32 relocatable objects
//! (`docs/object-format.md`).
//!
//! Pipeline: [`pp`] (C-like preprocessor) -> [`asm`] pass 1 (statements, macros, labels) ->
//! pass 2 ([`parse`] instructions, data, relocations) -> `sharc_obj::Object`.

pub mod asm;
pub mod cpat;
pub mod expr;
pub mod hazards;
pub mod lex;
pub mod loops;
pub mod parse;
pub mod plus;
pub mod pp;
pub mod restrict;

use std::path::{Path, PathBuf};

/// Options for [`assemble_file`] / [`assemble_str`].
#[derive(Default, Clone)]
pub struct Options {
    pub include_dirs: Vec<PathBuf>,
    pub defines: Vec<(String, String)>,
    /// `-g`: line info for the assembly source where no `.loc` is given.
    pub debug: bool,
    /// VISA sections: use only 48-bit instruction forms (no 16/32-bit compression).
    pub visa_long: bool,
    /// Do not check the hardware-loop restrictions (`--no-loop-check`).
    pub no_loop_check: bool,
    /// Same-DAG loads are errors too (restrict R1; by default they are warnings).
    pub strict_dag: bool,
    /// `-mcpu=`: the target processor; the ADSP-2146x by default (sharc_isa::target).
    pub cpu: sharc_isa::target::Cpu,
    /// SHARC+: leave every counter loop E2-active (`--no-f1-loops`); by default the assembler
    /// marks the loops that may run F1-active `(F)` (crate::loops rule F, PRM 4-37).
    pub no_f1_loops: bool,
}

/// Diagnostics: errors (no object produced) and warnings.
#[derive(Debug, Default)]
pub struct Diagnostics {
    pub errors: Vec<String>,
    pub warnings: Vec<String>,
}
// TRLC-LINKS: REQ-TC-011
/// The predefined macros of the processor (and only its own), the include directories and the
/// `-D` macros.
fn predefine(p: &mut pp::Pp, opts: &Options) {
    let own = opts.cpu.chip().asm_macros;
    for m in sharc_isa::chip::default_macros().1 {
        if !own.contains(m) {
            p.undefine(m);
        }
    }
    for m in own {
        p.define(m, "1");
    }
    p.include_dirs = opts.include_dirs.clone();
    for (n, v) in &opts.defines {
        p.define(n, v);
    }
}

// ENGMODEL-LINKS: SM-TC-AS-ASSEMBLE, STATE-AS-OBJECT, STATE-AS-NO-OBJECT, TR-AS-PP-DONE, TR-AS-PP-ERROR, TR-AS-PASS1-DONE, TR-AS-PASS1-ERROR, TR-AS-RELAX-DONE, TR-AS-PASS2-DONE, TR-AS-PASS2-ERROR, EVT-SM-AS-STAGE-DONE, EVT-SM-AS-ERROR
// TRLC-LINKS: REQ-TC-011, REQ-TC-012
/// Assemble source text (as if read from `path`). Returns the object only if there was no error.
pub fn assemble_with_fs(
    (path, text): (&Path, &str),
    opts: &Options,
    fs: &dyn pp::Fs,
) -> (Option<sharc_obj::Object>, Diagnostics) {
    let mut p = pp::Pp::new(fs);
    predefine(&mut p, opts);
    p.run(path, text);
    let mut d = Diagnostics {
        errors: p.errors.clone(),
        warnings: Vec::new(),
    };
    if !d.errors.is_empty() {
        return (None, d);
    }
    let mut a = asm::Assembler::new();
    a.debug = opts.debug;
    a.visa_long = opts.visa_long;
    a.loop_check = !opts.no_loop_check;
    a.strict_dag = opts.strict_dag;
    a.cpu = opts.cpu;
    a.no_f1_loops = opts.no_f1_loops;
    a.pass1(&p.out);
    if a.errors.is_empty() {
        a.relax();
    }
    let obj = if a.errors.is_empty() { a.pass2() } else { None };
    d.errors.extend(a.errors);
    d.warnings.extend(a.warnings);
    (if d.errors.is_empty() { obj } else { None }, d)
}

// ENGMODEL-LINKS: IF-TC-AS, DO-TC-ASM-SOURCE
// TRLC-LINKS: REQ-TC-010, REQ-TC-011, REQ-TC-012
pub fn assemble_str(
    name: &str,
    text: &str,
    opts: &Options,
) -> (Option<sharc_obj::Object>, Diagnostics) {
    assemble_with_fs((Path::new(name), text), opts, &pp::RealFs)
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011, REQ-TC-012
pub fn assemble_file(path: &Path, opts: &Options) -> (Option<sharc_obj::Object>, Diagnostics) {
    match std::fs::read_to_string(path) {
        Ok(t) => assemble_with_fs((path, &t), opts, &pp::RealFs),
        Err(e) => (
            None,
            Diagnostics {
                errors: vec![format!("{}: {e}", path.display())],
                warnings: vec![],
            },
        ),
    }
}

#[cfg(test)]
mod tests;
