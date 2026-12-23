//! Shared test helpers.

use repo_policy::needs::have;
use std::path::{Path, PathBuf};

/// The compiler: `$SHARC_CC`, or the one Cargo built beside sharc-build (a build of the whole
/// workspace has it; `cargo test -p sharc-binutils` alone does not make it).
pub fn sharc_cc() -> Option<PathBuf> {
    let beside = Path::new(env!("CARGO_BIN_EXE_sharc-build")).with_file_name("sharc-cc");
    let p = std::env::var_os("SHARC_CC").map_or(beside, PathBuf::from);
    have(p.exists(), "sharc-cc (SHARC_CC or cargo build -p sharc-cc)").then_some(p)
}
