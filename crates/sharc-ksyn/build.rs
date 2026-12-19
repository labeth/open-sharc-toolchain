// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Design: docs/design/ksyn.md 5.11 (the engine's hash in the cache key, REQ-TC-1276).
//!
//! The engine's hash: FNV-1a 64 over the sources of this crate and of every crate it links by
//! path (followed through their `[dependencies]`), and over the workspace's `Cargo.lock` (the
//! versions of the crates from the registry, the SAT solver among them). `src/cache.rs` puts it
//! in the search cache's key, so a record made by another engine is never replayed: a warm
//! cache gives the kernel a cold search of this engine gives.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

// TRLC-LINKS: REQ-TC-1276
/// Prints the hash as `KSYN_ENGINE_HASH` and the paths whose change makes Cargo run this again.
fn main() {
    let here = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").expect("set by Cargo"));
    let root = here
        .join("../..")
        .canonicalize()
        .unwrap_or_else(|_| here.join("../.."));
    let mut crates = BTreeSet::new();
    linked(&here, &mut crates);
    let mut files = Vec::new();
    for c in &crates {
        files.push(c.join("Cargo.toml"));
        sources(&c.join("src"), &mut files);
        println!("cargo:rerun-if-changed={}", c.join("Cargo.toml").display());
        println!("cargo:rerun-if-changed={}", c.join("src").display());
    }
    let lock = root.join("Cargo.lock");
    if lock.exists() {
        println!("cargo:rerun-if-changed={}", lock.display());
        files.push(lock);
    }
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for f in &files {
        // the path below the workspace, so the hash does not depend on where it is checked out
        let name = f.strip_prefix(&root).unwrap_or(f);
        let bytes = std::fs::read(f).unwrap_or_default();
        for b in name.to_string_lossy().bytes().chain([0]).chain(bytes) {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
    }
    println!("cargo:rustc-env=KSYN_ENGINE_HASH={h:016x}");
}

// TRLC-LINKS: REQ-TC-1276
/// Adds crate `dir` and every crate its `[dependencies]` name by path to `out` (canonical paths).
fn linked(dir: &Path, out: &mut BTreeSet<PathBuf>) {
    let Ok(dir) = dir.canonicalize() else {
        return;
    };
    if !out.insert(dir.clone()) {
        return;
    }
    let toml = std::fs::read_to_string(dir.join("Cargo.toml")).unwrap_or_default();
    let mut deps = false;
    for line in toml.lines().map(str::trim) {
        if line.starts_with('[') {
            deps = line == "[dependencies]";
            continue;
        }
        let path = line
            .split("path = \"")
            .nth(1)
            .and_then(|p| p.split('"').next());
        if let (true, Some(p)) = (deps, path) {
            linked(&dir.join(p), out);
        }
    }
}

// TRLC-LINKS: REQ-TC-1276
/// Adds every file below `dir` to `out`, in the order of their sorted paths.
fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = rd.filter_map(|e| Some(e.ok()?.path())).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            sources(&p, out);
        } else {
            out.push(p);
        }
    }
}
