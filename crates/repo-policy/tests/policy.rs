// ENGMODEL-OWNER-UNIT: FU-TC-POLICY
//! Repository policy tests (see the crate README).

use repo_policy::{fnv1a, repo_root, tracked_files};
use std::fs;
use std::path::Path;

const LICENCE: &str = "GPL-3.0-or-later";

/// Licence of the code that ends up inside a user's program (README, Licences): MIT, so a
/// product built with the toolchain is not bound by the GPL. LICENSES/MIT.txt holds its text.
const RUNTIME_LICENCE: &str = "MIT";

/// Crates that are run-time code as a whole; they declare RUNTIME_LICENCE.
const RUNTIME_CRATES: &[&str] = &["crates/libsharc-rt/Cargo.toml"];

/// Run-time parts outside those crates (path prefixes); each tracked file carries
/// `SPDX-License-Identifier: MIT`.
const RUNTIME_PATHS: &[&str] = &[
    "crates/libsharc-rt/src/",
    "crates/cfront/src/headers.rs", // the compiler's built-in C headers
    "crates/sharc-ld/mem/",         // default memory descriptions
    "crates/sharc-ldr/kernel/",     // boot kernel, part of every boot stream
    "crates/sharc-faust/mit/",      // texts the Faust front end pastes into generated sources
];

/// Sibling repositories checked out next to this one (CI and the local workspace).
const SIBLINGS: &[&str] = &["open-sharc-sim", "open-sharc-toolchain"];

/// Hashes of vendor and vendor-product names, exact case (FNV-1a 64 of the name).
const VENDOR_HASHES: &[u64] = &[
    0xe881f8063fb32e49,
    0x695e3e6014116e69,
    0x787c15b5462dcb23,
    0x8c9476c0a9893a43,
    0x7999fc7a8c006fb6,
    0xf5df852869b720d6,
    0x28b8e4eece31a676,
    0x8113b1128068068c,
    0x478e087bf59703ac,
    0x0b7bc596b2df93ff,
    0xfda1bca6851457fb,
    0x397df863b4bb579b,
    0xd314bb9a83a5971b,
    0xca93255d13dd08eb,
    0xead17086492da759,
    0x6d36b717fe4d62f9,
    0xe57ff0846630b2b4,
    0x030ce9044a2b14d4,
];

/// Crates whose source files model documented behaviour and must cite their sources.
const CITING_CRATES: &[&str] = &[
    "sharc-isa",
    "sharc-obj",
    "sharc-ldr",
    "sharc-ld",
    "sir",
    "libsharc-rt",
];

/// Source files of those crates that model no documented behaviour (glue, CLI, test support).
const CITATION_EXEMPT: &[&str] = &[
    "crates/sharc-ld/src/main.rs",    // command line
    "crates/sharc-ld/src/tests.rs",   // tests
    "crates/sharc-ldr/src/main.rs",   // command line
    "crates/sharc-ldr/src/kernel.rs", // wrapper; the kernel source kernel/spi_slave.s cites the loader manual
    "crates/sir/src/build.rs",        // our own IR builder (docs/architecture.md)
    "crates/sir/src/opt.rs",          // our own IR optimisations
    "crates/sir/src/text.rs",         // our own IR text form
    "crates/sir/src/verify.rs",       // our own IR verifier
];

/// A citation: a spec, a manual, a standard or one of our own format documents.
const CITATION_MARKERS: &[&str] = &[
    "spec 0",
    "spec 1",
    "§",
    "UM10",
    "Table ",
    "PGR",
    "HWR",
    "data sheet",
    "datasheet",
    "loader manual",
    "JEDEC",
    "USB 2",
    "UAC2",
    "USB MIDI",
    "gABI",
    "DWARF",
    "ISO",
    "RFC",
    "IEEE",
    "docs/",
    "SVD",
    "usbip_protocol",
    "ARM",
    "Armv7",
    "Armv6",
    "TRM",
    "chapter",
    "ch. ",
    "USB/IP",
    "remote serial protocol",
    "Debug Adapter Protocol",
];

// TRLC-LINKS: REQ-TC-080
#[test]
fn licence_fields() {
    let root = repo_root();
    let ws = fs::read_to_string(root.join("Cargo.toml")).unwrap();
    assert!(
        ws.contains(&format!("license = \"{LICENCE}\"")),
        "workspace Cargo.toml must declare license = \"{LICENCE}\""
    );
    let bad: Vec<String> = tracked_files()
        .into_iter()
        .filter(|f| is_crate_manifest(f) && !declares_licence(&root, f))
        .collect();
    assert!(
        bad.is_empty(),
        "crates not under {LICENCE} (or {RUNTIME_LICENCE} for run-time crates): {bad:?}"
    );
}

/// `crates/<name>/Cargo.toml`.
fn is_crate_manifest(f: &str) -> bool {
    f.starts_with("crates/") && f.ends_with("/Cargo.toml") && f.matches('/').count() == 2
}

fn declares_licence(root: &Path, f: &str) -> bool {
    let t = fs::read_to_string(root.join(f)).unwrap();
    if RUNTIME_CRATES.contains(&f) {
        return t.contains(&format!("license = \"{RUNTIME_LICENCE}\""));
    }
    t.contains("license.workspace = true") || t.contains(&format!("license = \"{LICENCE}\""))
}

// TRLC-LINKS: REQ-TC-080
#[test]
fn runtime_parts_mit() {
    let root = repo_root();
    assert!(
        root.join("LICENSES/MIT.txt").is_file(),
        "LICENSES/MIT.txt (licence text of the run-time parts) is missing"
    );
    let bad: Vec<String> = tracked_files()
        .into_iter()
        .filter(|f| RUNTIME_PATHS.iter().any(|p| f.starts_with(p)))
        .filter(|f| !f.ends_with(".md"))
        .filter(|f| {
            let t = fs::read_to_string(root.join(f)).unwrap_or_default();
            !t.lines()
                .take(3)
                .any(|l| l.contains(&format!("SPDX-License-Identifier: {RUNTIME_LICENCE}")))
        })
        .collect();
    assert!(
        bad.is_empty(),
        "run-time files without SPDX-License-Identifier: {RUNTIME_LICENCE} in their first 3 lines: {bad:?}"
    );
}

// TRLC-LINKS: REQ-TC-080
#[test]
fn dependencies_recorded() {
    let root = repo_root();
    let Ok(lock) = fs::read_to_string(root.join("Cargo.lock")) else {
        return;
    };
    // A crate pulled in through a sibling repository's path dependency is recorded by that sibling.
    let mut listed = fs::read_to_string(root.join("docs/third-party.md")).unwrap_or_default();
    for sib in SIBLINGS {
        listed += &fs::read_to_string(root.join("..").join(sib).join("docs/third-party.md"))
            .unwrap_or_default();
    }
    let mut missing: Vec<String> = lock
        .split("[[package]]")
        .filter_map(|pkg| unlisted_registry_crate(pkg, &listed))
        .collect();
    missing.sort();
    missing.dedup();
    assert!(
        missing.is_empty(),
        "registry crates missing from docs/third-party.md: {missing:?}"
    );
}

/// The name of a Cargo.lock package from the registry that `listed` does not name.
fn unlisted_registry_crate(pkg: &str, listed: &str) -> Option<String> {
    let name = pkg
        .lines()
        .find_map(|l| l.strip_prefix("name = \""))
        .map(|s| s.trim_end_matches('"'))?;
    let unlisted = pkg.contains("source = \"registry+") && !listed.contains(&format!("`{name}`"));
    unlisted.then(|| name.to_string())
}

// TRLC-LINKS: REQ-TC-081
#[test]
fn no_vendor_names() {
    let root = repo_root();
    let mut hits = Vec::new();
    for f in tracked_files() {
        let Some(text) = scannable_text(&root, &f) else {
            continue;
        };
        for (n, line) in text.lines().enumerate() {
            hits.extend((0..vendor_hits(line)).map(|_| format!("{f}:{}", n + 1)));
        }
    }
    assert!(hits.is_empty(), "vendor names found: {hits:?}");
}

/// The text of a tracked file, unless it is larger than 8 MiB or binary.
fn scannable_text(root: &Path, f: &str) -> Option<String> {
    let bytes = fs::read(root.join(f)).ok()?;
    if bytes.len() > 8 << 20 || bytes.contains(&0) {
        return None;
    }
    Some(String::from_utf8_lossy(&bytes).into_owned())
}

/// The number of words of `line` that start a vendor name (one word, or two with or
/// without the space).
fn vendor_hits(line: &str) -> usize {
    let words: Vec<&str> = line
        .split(|c: char| !(c.is_alphanumeric() || c == '-'))
        .filter(|w| !w.is_empty())
        .collect();
    (0..words.len())
        .filter(|&i| {
            name_candidates(&words, i)
                .iter()
                .any(|c| VENDOR_HASHES.contains(&fnv1a(c)))
        })
        .count()
}

fn name_candidates(words: &[&str], i: usize) -> Vec<String> {
    let mut cands = vec![words[i].to_string()];
    if let Some(next) = words.get(i + 1) {
        cands.push(format!("{} {}", words[i], next));
        cands.push(format!("{}{}", words[i], next));
    }
    cands
}

/// Content this project made itself, allowed despite the ban (prefix, suffix); each with its reason.
/// Every allowed file must have its sha256 listed in `<prefix>README.md` (its provenance record),
/// so a file without a recorded provenance cannot use the exception.
const CONTENT_ALLOWED: &[(&str, &str)] = &[];

// TRLC-LINKS: REQ-TC-081
#[test]
fn no_firmware_or_content_files() {
    let mut bad: Vec<String> = tracked_files()
        .iter()
        .filter_map(|f| content_problem(f))
        .collect();
    bad.truncate(20);
    assert!(
        bad.is_empty(),
        "firmware, content or build files are tracked: {bad:?}"
    );
}

const BANNED_EXT: &[&str] = &[
    ".hxf", ".bin", ".img", ".ldr", ".dxe", ".doj", ".dlb", ".nam", ".wav", ".aif", ".aiff",
    ".flac", ".pcap", ".pcapng", ".sal", ".elf", ".hex",
];

/// Why tracked file `f` is banned (an allowed content file needs its recorded sha256).
fn content_problem(f: &str) -> Option<String> {
    let low = f.to_lowercase();
    let in_build_dir = low.split('/').any(|p| p == "target");
    if let Some((p, _)) = CONTENT_ALLOWED
        .iter()
        .find(|(p, x)| f.starts_with(p) && f.ends_with(x))
    {
        return unrecorded_content(f, p);
    }
    let banned = in_build_dir || BANNED_EXT.iter().any(|e| low.ends_with(e));
    banned.then(|| f.to_string())
}

/// An allowed content file `f` whose sha256 is not in `<p>README.md`.
fn unrecorded_content(f: &str, p: &str) -> Option<String> {
    let readme = fs::read_to_string(repo_root().join(p).join("README.md")).unwrap_or_default();
    let out = std::process::Command::new("sha256sum")
        .arg(repo_root().join(f))
        .output()
        .expect("sha256sum");
    let sum = String::from_utf8_lossy(&out.stdout)
        .split_whitespace()
        .next()
        .unwrap_or("")
        .to_string();
    let recorded = sum.len() == 64 && readme.contains(&sum);
    (!recorded).then(|| format!("{f} (sha256 {sum} not recorded in {p}README.md)"))
}

/// Files that define or test the assembler's loop-check switch itself.
const LOOP_CHECK_DEFINITIONS: &[&str] = &[
    "crates/sharc-as/src/lib.rs",
    "crates/sharc-as/src/main.rs",
    "crates/sharc-as/src/tests.rs",
    "crates/sharc-as/src/asm.rs",
    "docs/assembler.md",
];

/// A build script, CI workflow or tool call must not switch off the hardware-loop restriction
/// check (PGR 4-54..4-74), unless the same line names the PGR exception and carries
/// `loop-check exception (reviewed`.
// TRLC-LINKS: REQ-TC-033
#[test]
fn hardware_loop_check_not_disabled() {
    let root = repo_root();
    let mut bad = Vec::new();
    for f in tracked_files() {
        if loop_check_exempt(&f) {
            continue;
        }
        let Ok(text) = fs::read_to_string(root.join(&f)) else {
            continue;
        };
        let off = text
            .lines()
            .enumerate()
            .filter(|(_, line)| disables_loop_check(line));
        bad.extend(off.map(|(n, _)| format!("{f}:{}", n + 1)));
    }
    assert!(
        bad.is_empty(),
        "hardware-loop check switched off without a reviewed PGR exception: {bad:?}"
    );
}

/// The files that define the switch, this crate, the policy and the model.
fn loop_check_exempt(f: &str) -> bool {
    LOOP_CHECK_DEFINITIONS.contains(&f)
        || ["crates/repo-policy/", "policy/", "model/"]
            .iter()
            .any(|p| f.starts_with(p))
}

/// `line` switches the check off without naming a reviewed PGR exception.
fn disables_loop_check(line: &str) -> bool {
    let off =
        line.contains("--no-loop-check") || line.replace(' ', "").contains("no_loop_check:true");
    let reviewed = line.contains("PGR ") && line.contains("loop-check exception (reviewed");
    off && !reviewed
}

// TRLC-LINKS: REQ-TC-080
#[test]
fn behaviour_files_cite_sources() {
    let root = repo_root();
    let mut bad = Vec::new();
    for f in tracked_files() {
        let Some(rest) = f.strip_prefix("crates/") else {
            continue;
        };
        let krate = rest.split('/').next().unwrap_or("");
        if !CITING_CRATES.contains(&krate) || !f.contains("/src/") || !f.ends_with(".rs") {
            continue;
        }
        if CITATION_EXEMPT.contains(&f.as_str()) {
            continue;
        }
        let text = fs::read_to_string(root.join(&f)).unwrap_or_default();
        if !CITATION_MARKERS.iter().any(|m| text.contains(m)) {
            bad.push(f);
        }
    }
    assert!(
        bad.is_empty(),
        "source files without a source citation: {bad:?}"
    );
}
