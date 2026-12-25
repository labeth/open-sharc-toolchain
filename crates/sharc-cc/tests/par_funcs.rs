// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The functions of a module compiled on several threads give the assembly of one thread
//! (REQ-TC-1390): the sharc-bench kernels and the run-time library's sources (modules of many
//! functions, large and small) on both CPUs, at four threads and at one. The clocking pass is
//! off (its kernel searches are the same at any thread count, ksyn.md 5.8, and slow), so
//! these are the compiles outside it; the settings are set for the test's thread only
//! (`sir::clock::settings::with`), which the workers must see.

use sharc_cc::driver::{to_asm, Opts};
use sharc_isa::target::Cpu;
use sir::clock::settings::with;
use std::path::{Path, PathBuf};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

fn sources() -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = std::fs::read_dir(Path::new(ROOT).join("../sharc-bench/kernels"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "c"))
        .collect();
    v.sort();
    let rt = Path::new(ROOT).join("../libsharc-rt/src");
    for f in ["dsp.c", "rt.c", "rt40.c", "string.c", "softdouble.c"] {
        v.push(rt.join(f));
    }
    v
}

/// The assembly of `src` with `o` at `jobs` threads (`SHARC_CC_PAR_FUNCS` on) or on one
/// (off, `jobs` 0), without the clocking pass.
fn asm(src: &Path, o: &Opts, jobs: &'static str) -> String {
    let text = std::fs::read_to_string(src).unwrap();
    let name = src.file_name().unwrap().to_string_lossy().into_owned();
    let par = if jobs == "0" { "0" } else { "1" };
    with("SIR_CLOCK", "0", || {
        with("SHARC_CC_PAR_FUNCS", par, || {
            with("SIR_CLOCK_JOBS", jobs.max("1"), || {
                to_asm(&text, &name, o).unwrap_or_else(|e| format!("error: {e}"))
            })
        })
    })
}

/// Each source on both CPUs with `o`: the assembly at four threads is the one at one.
fn check(o: impl Fn(Cpu) -> Opts) {
    let mut n = 0;
    for src in sources() {
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            let o = o(cpu);
            let one = asm(&src, &o, "0");
            let four = asm(&src, &o, "4");
            assert!(
                one == four,
                "{} {cpu:?}: the assembly at four threads differs from the one at one",
                src.display()
            );
            n += 1;
        }
    }
    assert!(n >= 40, "{n} compiles");
}

// TRLC-LINKS: REQ-TC-1390
#[test]
fn speed_functions_apart_give_one_threads_assembly() {
    check(|cpu| Opts {
        cpu,
        ..Opts::default()
    });
}

// TRLC-LINKS: REQ-TC-1390
#[test]
fn fast_math_functions_apart_give_one_threads_assembly() {
    check(|cpu| Opts {
        cpu,
        fast_math: true,
        ..Opts::default()
    });
}

// TRLC-LINKS: REQ-TC-1390
#[test]
fn size_functions_apart_give_one_threads_assembly() {
    check(|cpu| Opts {
        cpu,
        opt_size: true,
        ..Opts::default()
    });
}
