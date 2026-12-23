// ENGMODEL-OWNER-UNIT: FU-TC-POLICY
//! Shared helpers for the repository policy tests in `tests/policy.rs`.

pub mod needs;

use std::path::{Path, PathBuf};
use std::process::Command;

/// Root of the repository (two levels above this crate).
// TRLC-LINKS: REQ-TC-080
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("repo root")
}

/// Files tracked by git, relative to the repository root.
// TRLC-LINKS: REQ-TC-080
pub fn tracked_files() -> Vec<String> {
    let out = Command::new("git")
        .args(["ls-files", "-z"])
        .current_dir(repo_root())
        .output()
        .expect("git ls-files");
    String::from_utf8_lossy(&out.stdout)
        .split('\0')
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .collect()
}

/// FNV-1a, 64 bit.
// TRLC-LINKS: REQ-TC-080
pub fn fnv1a(s: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in s.bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}
