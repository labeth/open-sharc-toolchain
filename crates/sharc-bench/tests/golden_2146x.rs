// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! ADSP-2146x output guard: the bytes the toolchain produces for the production target do not
//! change by accident while SHARC+ support is added (REQ-TC-090).
//!
//! Optimisation commits may regenerate the expectation in the same commit when every output stays
//! bit-identical (ADR-TC-GOLDEN-POLICY): `SHARC_GOLDEN_UPDATE=1 cargo test -p sharc-bench --test golden_2146x`.
//!
//! For a fixed corpus, the test hashes (FNV-1a, 64 bits)
//! - the assembly text and the object file of every benchmark kernel (`KERNELS`) in each flag
//!   set (`-O2`, `-ffast-math`, `-Os`),
//! - firmware-like sources: the run-time library (`crt0.s`, `rt.c`, `softdouble.c`, `dsp.c`) and
//!   every libm member, built as the driver builds them,
//! - the assembler corpus (PGR chapter 9 examples, the boot kernel, `crt0.s`) in ISA and VISA
//!   code sections,
//! - the disassembly and re-encoding of a fixed pseudo-random set of instruction words in both
//!   code spaces,
//!
//! and compares the hashes with `golden_2146x.txt`. The default target is the one
//! `-mcpu=adsp-2146x` names.
//!
//! A change that is meant to alter 2146x output (a new optimisation, a codegen fix) regenerates
//! the file in the same commit and says so in the message:
//! `SHARC_GOLDEN_UPDATE=1 cargo test -p sharc-bench --test golden_2146x`.

use sharc_bench::{Set, KERNELS};
use sharc_cc::driver::{self, Opts};
use std::collections::BTreeMap;
use std::sync::Mutex;

const GOLDEN: &str = "tests/golden_2146x.txt";

/// FNV-1a, 64 bits.
fn fnv(b: &[u8]) -> u64 {
    b.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &x| {
        (h ^ x as u64).wrapping_mul(0x0100_0000_01b3)
    })
}

/// A C source built with fixed options.
struct CSrc {
    file: &'static str,
    src: String,
    opts: Opts,
}

/// An assembly text: one object, or one object per line (the manual examples, as sharc-as's
/// own test assembles them), in an ISA or a VISA code section.
struct AsmSrc {
    name: &'static str,
    text: &'static str,
    per_line: bool,
    visa: bool,
}

/// One entry of the corpus; [`run`] gives the bytes to hash.
enum Job {
    C(Box<CSrc>),
    Asm(AsmSrc),
    IsaWords,
}

/// The assembly text, then the object it assembles to.
fn c_bytes(c: &CSrc, t: &Opts) -> Result<Vec<u8>, String> {
    let o = with_target(&c.opts, t);
    let asm = driver::to_asm(&c.src, c.file, &o)?;
    let mut out = asm.clone().into_bytes();
    out.push(0xFF);
    out.extend(driver::assemble(&asm, c.file, &o)?.to_bytes());
    Ok(out)
}

/// The objects (or the errors) of an assembly text.
fn asm_bytes(a: &AsmSrc, t: &Opts) -> Vec<u8> {
    let sec = [".section .text\n", ".section .vtext, \"ax\", visa\n"][a.visa as usize];
    let units: Vec<String> = if a.per_line {
        a.text
            .lines()
            .filter(|l| !l.starts_with("//") && !l.trim().is_empty())
            .map(|l| format!("{sec}{l}\n"))
            .collect()
    } else {
        vec![a.text.to_string()]
    };
    units
        .iter()
        .flat_map(
            |u| match sharc_as::assemble_str(a.name, u, &as_options(t)) {
                (Some(o), _) => o.to_bytes(),
                (None, d) => d.errors.join("\n").into_bytes(),
            },
        )
        .collect()
}

/// xorshift64* step.
fn xorshift(s: &mut u64) -> u64 {
    *s ^= *s >> 12;
    *s ^= *s << 25;
    *s ^= *s >> 27;
    s.wrapping_mul(0x2545_F491_4F6C_DD1D)
}

/// Pseudo-random word `n`; every other one steered to the fixed bits of one of the 53
/// ADSP-2146x forms (the SHARC+ forms come after them in the table).
fn isa_word(r: u64, n: u64) -> u64 {
    let f = &sharc_isa::insn::FORMS[(n / 2) as usize % 53];
    let steered = (r & !(f.mask | f.visa_zero) | f.value) & 0xFFFF_FFFF_FFFF;
    [steered, r & 0xFFFF_FFFF_FFFF][(n % 2) as usize]
}

/// Disassembly text and re-encoding of pseudo-random words, both code spaces.
fn isa_bytes(t: &Opts) -> Vec<u8> {
    let mut s = 0x2146_0000_0001u64;
    let words: Vec<u64> = (0..200_000u64)
        .map(|n| isa_word(xorshift(&mut s), n))
        .collect();
    let spaces = [sharc_isa::Space::Isa, sharc_isa::Space::Visa];
    let mut out = Vec::new();
    for (w, sp) in words.iter().flat_map(|&w| spaces.map(|sp| (w, sp))) {
        match decode_for(w, sp, t) {
            Ok(i) => {
                out.extend_from_slice(i.to_string().as_bytes());
                out.extend_from_slice(&i.encode().unwrap_or(0).to_le_bytes());
            }
            Err(_) => out.push(b'?'),
        }
    }
    out
}

fn run(j: &Job, t: &Opts) -> Result<Vec<u8>, String> {
    match j {
        Job::C(c) => c_bytes(c, t),
        Job::Asm(a) => Ok(asm_bytes(a, t)),
        Job::IsaWords => Ok(isa_bytes(t)),
    }
}

/// `o` built for the target of `t`.
fn with_target(o: &Opts, t: &Opts) -> Opts {
    Opts {
        cpu: t.cpu,
        ..o.clone()
    }
}

fn as_options(t: &Opts) -> sharc_as::Options {
    sharc_as::Options {
        cpu: t.cpu,
        ..Default::default()
    }
}

fn decode_for(
    w: u64,
    sp: sharc_isa::Space,
    t: &Opts,
) -> Result<sharc_isa::target::TInsn, sharc_isa::insn::Undefined> {
    sharc_isa::target::decode(w, sp, t.cpu)
}

fn c_job(name: String, c: CSrc) -> (String, Job) {
    (name, Job::C(Box::new(c)))
}

/// The kernels in every flag set.
fn kernel_jobs() -> Vec<(String, Job)> {
    let sets = KERNELS.iter().flat_map(|k| Set::ALL.map(|s| (k, s)));
    sets.map(|(k, set)| {
        let name = format!("kernel/{}/{}", set.name(), k.file);
        let c = CSrc {
            file: k.file,
            src: k.src.to_string(),
            opts: set.opts(),
        };
        c_job(name, c)
    })
    .collect()
}

/// The run-time library and libm, with the options the driver builds them with.
fn runtime_jobs() -> Vec<(String, Job)> {
    let rt = [
        ("rt.c", libsharc_rt_src::RT_C),
        ("rt40.c", libsharc_rt_src::RT40_C),
        ("string.c", libsharc_rt_src::STRING_C),
        ("softdouble.c", libsharc_rt_src::SOFTDOUBLE_C),
        ("dsp.c", libsharc_rt_src::DSP_C),
    ];
    let mut v: Vec<_> = rt
        .iter()
        .map(|&(file, src)| {
            let c = CSrc {
                file,
                src: src.to_string(),
                opts: driver::runtime_opts(),
            };
            c_job(format!("rt/{file}"), c)
        })
        .collect();
    v.extend(libsharc_rt_src::LIBM.iter().map(|&(file, src)| {
        let c = CSrc {
            file,
            src: libsharc_rt_src::libm_source(src),
            opts: driver::libm_opts(),
        };
        c_job(format!("libm/{file}"), c)
    }));
    v
}

fn asm_job(a: AsmSrc) -> (String, Job) {
    let key = format!("asm/{}{}", a.name, ["", ".visa"][a.visa as usize]);
    (key, Job::Asm(a))
}

fn jobs() -> Vec<(String, Job)> {
    let mut v = kernel_jobs();
    v.extend(runtime_jobs());
    let asm = [
        (
            "pgr_examples.s",
            libsharc_rt_src::PGR_EXAMPLES_S,
            true,
            false,
        ),
        (
            "pgr_examples.s",
            libsharc_rt_src::PGR_EXAMPLES_S,
            true,
            true,
        ),
        ("crt0.s", libsharc_rt_src::CRT0_S, false, false),
        ("spi_slave.s", libsharc_rt_src::SPI_SLAVE_S, false, false),
    ];
    v.extend(asm.map(|(name, text, per_line, visa)| {
        asm_job(AsmSrc {
            name,
            text,
            per_line,
            visa,
        })
    }));
    v.push(("isa-words".into(), Job::IsaWords));
    v
}

/// The sources, embedded by path (no new dependency of this crate).
mod libsharc_rt_src {
    pub const CRT0_S: &str = concat!(
        include_str!("../../libsharc-rt/src/crt0.s"),
        include_str!("../../libsharc-rt/src/dispatch.s")
    );
    pub const RT_C: &str = include_str!("../../libsharc-rt/src/rt.c");
    pub const RT40_C: &str = include_str!("../../libsharc-rt/src/rt40.c");
    pub const STRING_C: &str = include_str!("../../libsharc-rt/src/string.c");
    pub const SOFTDOUBLE_C: &str = include_str!("../../libsharc-rt/src/softdouble.c");
    pub const DSP_C: &str = include_str!("../../libsharc-rt/src/dsp.c");
    pub const PGR_EXAMPLES_S: &str = include_str!("../../sharc-as/tests/data/pgr_examples.s");
    pub const SPI_SLAVE_S: &str = include_str!("../../sharc-ldr/kernel/spi_slave.s");
    const LIBM_H: &str = include_str!("../../libsharc-rt/src/libm/libm.h");
    pub const LIBM: &[(&str, &str)] = &[
        (
            "fabsf.c",
            include_str!("../../libsharc-rt/src/libm/fabsf.c"),
        ),
        (
            "fround.c",
            include_str!("../../libsharc-rt/src/libm/fround.c"),
        ),
        ("fexp.c", include_str!("../../libsharc-rt/src/libm/fexp.c")),
        (
            "fmodf.c",
            include_str!("../../libsharc-rt/src/libm/fmodf.c"),
        ),
        (
            "fminmax.c",
            include_str!("../../libsharc-rt/src/libm/fminmax.c"),
        ),
        (
            "nextafterf.c",
            include_str!("../../libsharc-rt/src/libm/nextafterf.c"),
        ),
        (
            "sqrtf.c",
            include_str!("../../libsharc-rt/src/libm/sqrtf.c"),
        ),
        ("exp.c", include_str!("../../libsharc-rt/src/libm/exp.c")),
        ("log.c", include_str!("../../libsharc-rt/src/libm/log.c")),
        ("trig.c", include_str!("../../libsharc-rt/src/libm/trig.c")),
        ("atan.c", include_str!("../../libsharc-rt/src/libm/atan.c")),
        ("hyp.c", include_str!("../../libsharc-rt/src/libm/hyp.c")),
        (
            "invhyp.c",
            include_str!("../../libsharc-rt/src/libm/invhyp.c"),
        ),
        ("pow.c", include_str!("../../libsharc-rt/src/libm/pow.c")),
    ];
    pub fn libm_source(src: &str) -> String {
        src.replace("#include \"libm.h\"", LIBM_H)
    }
}

fn hashes(target: &Opts) -> BTreeMap<String, String> {
    let jobs = jobs();
    let next = Mutex::new(0usize);
    let threads = std::env::var("SHARC_BENCH_THREADS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(2usize)
        .max(1);
    let parts: Vec<Vec<(String, String)>> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..threads)
            .map(|_| s.spawn(|| worker(&jobs, &next, target)))
            .collect();
        workers.into_iter().map(|w| w.join().unwrap()).collect()
    });
    parts.into_iter().flatten().collect()
}

/// Hashes of the jobs this worker takes from the shared counter.
fn worker(jobs: &[(String, Job)], next: &Mutex<usize>, t: &Opts) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let take = || {
        let mut n = next.lock().unwrap();
        *n += 1;
        *n - 1
    };
    while let Some((name, j)) = jobs.get(take()) {
        let h = match run(j, t) {
            Ok(b) => format!("{:016x}", fnv(&b)),
            Err(e) => format!("error {:016x}", fnv(e.as_bytes())),
        };
        out.push((name.clone(), h));
    }
    out
}

fn render(h: &BTreeMap<String, String>) -> String {
    h.iter().map(|(k, v)| format!("{k}\t{v}\n")).collect()
}

/// `-mcpu=adsp-2146x` selects the default target, so the hashes hold for it too.
fn explicit_target() {
    let o = driver::parse_args(&["-mcpu=adsp-2146x".to_string()]).unwrap();
    assert_eq!(o.cpu, Opts::default().cpu);
    assert_eq!(o.cpu, sharc_isa::target::Cpu::Adsp2146x);
}

// TRLC-LINKS: REQ-TC-090, REQ-TC-1532
#[test]
fn adsp2146x_output_unchanged() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(GOLDEN);
    let got = hashes(&Opts::default());
    if std::env::var_os("SHARC_GOLDEN_UPDATE").is_some() {
        std::fs::write(&path, render(&got)).unwrap();
        return;
    }
    let want: BTreeMap<String, String> = std::fs::read_to_string(&path)
        .unwrap()
        .lines()
        .filter_map(|l| l.split_once('\t'))
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect();
    explicit_target();
    let mut diff = Vec::new();
    for (name, w) in &want {
        if got.get(name) != Some(w) {
            diff.push(format!("{name}: {:?}, golden {w}", got.get(name)));
        }
    }
    for name in got.keys().filter(|n| !want.contains_key(*n)) {
        diff.push(format!("{name}: not in the golden file"));
    }
    assert!(
        diff.is_empty(),
        "ADSP-2146x output changed ({} entries). If intended, regenerate with \
         SHARC_GOLDEN_UPDATE=1 cargo test -p sharc-bench --test golden_2146x and say so in \
         the commit message.\n{}",
        diff.len(),
        diff.join("\n")
    );
}
