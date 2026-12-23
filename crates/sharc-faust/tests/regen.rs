// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! The committed generated Faust sources are what the generator writes today: every file is
//! regenerated from the command in its header and compared byte for byte. Needs Faust 2.79.3
//! (`$FAUST`, `target/faust-sir/bin/faust` or `faust` on PATH) and for the SIR files the SIR
//! backend (`$FAUST_SIR` or `target/faust-sir/bin/faust-sir`, tools/faust-sir/build.sh).
//! A Faust from elsewhere may order some fields differently
//! and fail it (docs/wasm.md, "The order of Faust's fields").
//!
//! A change of tools/faust-sir that changes the backend's output renews the committed modules
//! in the same commit.

use repo_policy::needs::have;
use sharc_faust::gen::{self, Request};
use std::path::{Path, PathBuf};
use std::process::Command;

/// The repository root.
fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The Faust executable `file` (`$env`, the repository's tools/faust-sir build, or PATH) when it
/// runs and is the release the generator is built for.
fn tool(env: &str, file: &str) -> Option<PathBuf> {
    let built = root().join("target/faust-sir/bin").join(file);
    let p = match std::env::var_os(env) {
        Some(p) => PathBuf::from(p),
        None if built.exists() => built,
        None => PathBuf::from(file),
    };
    let ok = Command::new(&p).arg("--version").output().is_ok_and(|o| {
        o.status.success() && String::from_utf8_lossy(&o.stdout).contains(gen::FAUST_VERSION)
    });
    let what = format!(
        "{file} {} ({env} or tools/faust-sir/build.sh)",
        gen::FAUST_VERSION
    );
    have(ok, &what).then_some(p)
}

/// The request in the header of a committed file (`sharc-faust NAME DSP -o OUT [--bench]` on
/// its second line), run from the directory its paths are relative to.
fn request(committed: &str) -> Request {
    let line = committed
        .lines()
        .find(|l| l.contains(" -o "))
        .expect("no command line in the header");
    let words: Vec<&str> = line.split_whitespace().collect();
    let o = words.iter().position(|w| *w == "-o").unwrap();
    let dsp = words[o - 1];
    let cwd = if dsp.starts_with("crates/") {
        root()
    } else {
        root().join("crates/sharc-bench")
    };
    Request {
        name: words[o - 2].into(),
        dsp: dsp.into(),
        out: words[o + 1].into(),
        bench: words.contains(&"--bench"),
        cwd: Some(cwd),
        ..Request::default()
    }
}

/// A committed file.
fn read(rel: &str) -> String {
    std::fs::read_to_string(root().join(rel)).unwrap_or_else(|e| panic!("{rel}: {e}"))
}

/// The SIR files of a check: the backend, the committed module file, the backend's environment.
type SirCheck<'a> = (&'a Path, &'a str, &'a [(&'a str, &'a str)]);

/// Checks one committed C file (and with `faust_sir` its `_h.c` and `.sir`); returns the
/// differences.
fn check(rel: &str, faust: &Path, faust_sir: Option<SirCheck>) -> Vec<String> {
    let committed = read(rel);
    let mut req = request(&committed);
    let p = gen::c_program(faust, &req).unwrap_or_else(|e| panic!("{rel}: {e}"));
    let c = gen::c_file(&req, &p).unwrap();
    let mut bad = Vec::new();
    if c != committed {
        bad.push(rel.to_string());
    }
    let Some((fs, sir_as, env)) = faust_sir else {
        return bad;
    };
    req.env = env
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect();
    let sir = gen::faust_sir(fs, &req).unwrap_or_else(|e| panic!("{rel}: {e}"));
    let files = gen::sir_files(&req, &sir, &p.notes).unwrap();
    // hold_plain.sir shares hold_h.c, which the module with event caches (one word more) sizes
    let h = rel.replace(".c", "_h.c");
    if env.is_empty() && files.decls != read(&h) {
        bad.push(h);
    }
    if read(sir_as) != files.sir {
        bad.push(sir_as.to_string());
    }
    bad
}

/// The committed SIR test programs (crates/sharc-bench/tests/faust_*.rs).
const SIR_PROGRAMS: &[&str] = &[
    "hold",
    "held_split",
    "flag_ranges",
    "lanes_bank",
    "lanes_hold",
    "lanes_mixed",
    "lanes_stereo",
    "lanes_svf",
    "mirror_taps",
];

/// The SIR programs' files that differ from the generator's output.
fn sir_programs_differ(faust: &Path, fs: &Path) -> Vec<String> {
    let data = "crates/sharc-bench/tests/data/faust_sir";
    let mut bad = Vec::new();
    for n in SIR_PROGRAMS {
        let sir = format!("{data}/{n}.sir");
        bad.extend(check(
            &format!("{data}/{n}.c"),
            faust,
            Some((fs, &sir, &[])),
        ));
    }
    // the module without the event rewrite, beside the same C
    let plain = format!("{data}/hold_plain.sir");
    let env = [("FAUST_SIR_EVENTS", "0")];
    bad.extend(check(
        &format!("{data}/hold.c"),
        faust,
        Some((fs, &plain, &env)),
    ));
    bad
}

// TRLC-LINKS: REQ-TC-055
#[test]
fn committed_generated_sources_are_reproduced() {
    let Some(faust) = tool("FAUST", "faust") else {
        return;
    };
    let mut bad = Vec::new();
    for k in ["comp", "eqchain", "schroeder", "string"] {
        bad.extend(check(
            &format!("crates/sharc-bench/kernels/faust_{k}.c"),
            &faust,
            None,
        ));
    }
    if let Some(fs) = tool("FAUST_SIR", "faust-sir") {
        bad.extend(sir_programs_differ(&faust, &fs));
    }
    assert!(
        bad.is_empty(),
        "differ from the generator's output: {bad:?}"
    );
}
