// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Faust front end (docs/faust.md, ADR-TC-FAUST-RUST): a Faust `.dsp` program through Faust's
//! C backend or the SIR backend of tools/faust-sir into sources sharc-cc compiles, behind the
//! licence gate. Used by the `sharc-faust` command (generator, differential test) and by
//! `sharc-build`, which takes `.dsp` inputs.
//!
//! The texts pasted into generated sources are MIT (`mit/`, README Licences); the code here is
//! GPL-3.0-or-later like the other tools.

// runs programs and compares files: nothing for WebAssembly
#[cfg(not(target_family = "wasm"))]
pub mod difftest;
pub mod gen;
pub mod json;
pub mod licence;
pub mod module;
#[cfg(not(target_family = "wasm"))]
pub mod ratio;
pub mod text;

use std::path::PathBuf;

// TRLC-LINKS: REQ-TC-055
/// The Faust executable to run: `given` (a command-line option), else the environment variable
/// `env`, else `target/faust-sir/bin/<file>` of the build this program belongs to
/// (tools/faust-sir/build.sh's default), else `file` on PATH.
pub fn find_tool(given: Option<&str>, env: &str, file: &str) -> PathBuf {
    if let Some(p) = given {
        return PathBuf::from(p);
    }
    if let Some(p) = std::env::var_os(env).filter(|p| !p.is_empty()) {
        return PathBuf::from(p);
    }
    let built = std::env::current_exe().ok().and_then(|me| {
        let target = me.parent()?.parent()?;
        Some(target.join("faust-sir/bin").join(file))
    });
    built
        .filter(|p| p.exists())
        .unwrap_or_else(|| PathBuf::from(file))
}
