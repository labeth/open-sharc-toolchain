// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Reproducible builds: every benchmark and run-time library source compiled to an object
//! (`sharc-cc -c`) in separate processes must give byte-identical objects. Separate processes
//! also give every `std` hash map a different random seed, so any hash-order dependence that
//! reaches the output shows up here. A second test keeps hashed containers out of the
//! compiler passes altogether (iteration order of `BTreeMap`/`BTreeSet` is part of their
//! contract; `HashMap` order is not, even with a fixed hasher across Rust releases).

use std::path::{Path, PathBuf};
use std::process::Command;

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

/// The `dsp_sim` benchmark programs (callers of the libsharc-rt DSP kernels and the `__pm`
/// dot products), as in `tests/dsp_sim.rs`.
const DSP_MAIN: &str = r#"
#include <stdfix.h>
void sharc_fir_fr(const fract *x, fract *y, int n, const fract *h, int taps, fract *state);
void sharc_biquad_f(const float *x, float *y, int n, const float *coef, float *state, int sections);
void sharc_fft_twiddles(float *tw, int n);
void sharc_fft_f(float *d, int n, const float *tw);
fract xq[64], yq[64], hq[16], st[16];
float xf[64], yf[64], coef[20], bst[8], d[128], tw[64];
int main(void) {
    sharc_fir_fr(xq, yq, 64, hq, 16, st);
    sharc_biquad_f(xf, yf, 64, coef, bst, 4);
    sharc_fft_twiddles(tw, 64); sharc_fft_f(d, 64, tw);
    return 0;
}
"#;

const DOT: &str = r#"
#include <stdfix.h>
float dx[256]; float __pm dh[256];
fract qx[256]; fract __pm qh[256];
float dot_f(const float *x, const float __pm *h, int n) {
    float s = 0;
    for (int k = 0; k < n; k++) s += x[k] * h[k];
    return s;
}
fract dot_q(const fract *x, const fract __pm *h, int n) {
    accum a = 0;
    for (int k = 0; k < n; k++) a = __builtin_mac(a, x[k], h[k]);
    return __builtin_acc_sat_fract(a);
}
volatile float rf; volatile fract rq;
int main(void) { rf = dot_f(dx, dh, 256); rq = dot_q(qx, qh, 256); return 0; }
"#;

fn sources(dir: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(Path::new(ROOT).join("tests/bench"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "c"))
        .collect();
    v.sort();
    let rt = Path::new(ROOT).join("../libsharc-rt/src");
    for f in [
        "dsp.c",
        "rt.c",
        "rt40.c",
        "string.c",
        "softdouble.c",
        "accel.c",
    ] {
        v.push(rt.join(f));
    }
    for (n, s) in [("dsp_main.c", DSP_MAIN), ("dot.c", DOT)] {
        let p = dir.join(n);
        std::fs::write(&p, s).unwrap();
        v.push(p);
    }
    v
}

fn compile(src: &Path, out: &Path, extra: &[&str]) -> Vec<u8> {
    // No kernel cache: each compile searches (and writes nothing of the user's).
    let st = Command::new(env!("CARGO_BIN_EXE_sharc-cc"))
        .env("SIR_CLOCK_CACHE", "0")
        .arg("-c")
        .args(extra)
        .arg("-I")
        .arg(Path::new(ROOT).join("../libsharc-rt/src"))
        .arg("-I")
        .arg(Path::new(ROOT).join("tests/include"))
        .arg(src)
        .arg("-o")
        .arg(out)
        .output()
        .unwrap();
    assert!(
        st.status.success(),
        "{}: {}",
        src.display(),
        String::from_utf8_lossy(&st.stderr)
    );
    std::fs::read(out).unwrap()
}

/// Compiles `src` with the flags `extra` once, then twice more in new processes: the
/// objects must be identical.
// TRLC-LINKS: REQ-TC-202
fn check_runs(src: &Path, dir: &Path, (tag, extra): (&str, &[&str])) {
    let name = src.file_name().unwrap().to_string_lossy().into_owned();
    let a = compile(src, &dir.join(format!("{}.{}a.o", name, tag)), extra);
    for run in 0..2 {
        let b = compile(src, &dir.join(format!("{}.{}b{}.o", name, tag, run)), extra);
        if a != b {
            let k = a.iter().zip(&b).position(|(x, y)| x != y);
            panic!(
                "{} {:?}: objects differ between runs ({} vs {} bytes, first difference at {:?})",
                name,
                extra,
                a.len(),
                b.len(),
                k
            );
        }
    }
}

/// [`check_runs`] for `src` in each flag set (default, `-ffast-math`, `-g`); the number of
/// sets checked.
// TRLC-LINKS: REQ-TC-202
fn check_source(src: &Path, dir: &Path) -> usize {
    let mut n = 0;
    for set in [
        ("", &[][..]),
        ("fast", &["-ffast-math"][..]),
        ("g", &["-g"][..]),
    ] {
        check_runs(src, dir, set);
        n += 1;
    }
    n
}

// TRLC-LINKS: REQ-TC-061, REQ-TC-202, REQ-TC-226
#[test]
fn objects_identical_across_processes() {
    let dir = std::env::temp_dir().join(format!("sharc-cc-det-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let srcs = sources(&dir);
    // One thread per source (each compile is its own process).
    let n: usize = std::thread::scope(|sc| {
        let hs: Vec<_> = srcs
            .iter()
            .map(|src| {
                let dir = &dir;
                sc.spawn(move || check_source(src, dir))
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).sum()
    });
    let _ = std::fs::remove_dir_all(&dir);
    assert!(n >= 14 * 3);
}

/// The files under `roots`, depth first as a stack visits them.
// TRLC-LINKS: REQ-TC-202
fn files_under(roots: Vec<PathBuf>) -> Vec<PathBuf> {
    let mut stack = roots;
    let mut files = Vec::new();
    while let Some(d) = stack.pop() {
        let (dirs, fs): (Vec<PathBuf>, Vec<PathBuf>) = std::fs::read_dir(&d)
            .unwrap()
            .map(|e| e.unwrap().path())
            .partition(|p| p.is_dir());
        stack.extend(dirs);
        files.extend(fs);
    }
    files
}

/// Files the check skips: not Rust, or a simulator (`mirsim`, `sir::interp`), which may hash.
// TRLC-LINKS: REQ-TC-202
fn exempt(p: &Path) -> bool {
    let name = p.file_name().unwrap().to_string_lossy();
    !name.ends_with(".rs") || name == "mirsim.rs" || name == "interp.rs"
}

// TRLC-LINKS: REQ-TC-202
/// The compiler passes (everything that decides instructions, registers, slots, layout and
/// symbols) use ordered containers only. The simulators (`mirsim`, `sir::interp`) may hash.
#[test]
fn no_hashed_containers_in_compiler_passes() {
    let crates = Path::new(ROOT).join("..");
    let mut bad = Vec::new();
    let roots = vec![
        crates.join("sharc-cc/src"),
        crates.join("sir/src"),
        crates.join("cfront/src"),
    ];
    for p in files_under(roots) {
        if exempt(&p) {
            continue;
        }
        let text = std::fs::read_to_string(&p).unwrap();
        if text.contains("HashMap") || text.contains("HashSet") {
            bad.push(p.display().to_string());
        }
    }
    assert!(
        bad.is_empty(),
        "hashed containers in compiler passes: {:?}",
        bad
    );
}
