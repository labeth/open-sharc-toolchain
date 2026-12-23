// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! The libm host model: libsharc-rt's libm C sources built with the system `cc` (SSE, no
//! contraction, FTZ|DAZ) into `harness.c`, which sweeps them against binary64 references and
//! evaluates them for the simulator comparison (docs/libm.md). A missing `cc` is an error.
#![allow(dead_code)]

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

/// Function groups of harness.c, enabled when their source is in `libsharc_rt::LIBM`.
const GROUPS: &[(&str, &str)] = &[
    ("exp.c", "LIBM_EXP"),
    ("log.c", "LIBM_LOG"),
    ("trig.c", "LIBM_TRIG"),
    ("atan.c", "LIBM_INVTRIG"),
    ("hyp.c", "LIBM_HYP"),
    ("invhyp.c", "LIBM_INVHYP"),
    ("pow.c", "LIBM_POW"),
];

/// Builds the harness once per test process; returns its path.
pub fn harness() -> PathBuf {
    static H: OnceLock<PathBuf> = OnceLock::new();
    H.get_or_init(build_harness).clone()
}

/// A fresh build directory for this process and thread.
fn work_dir() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "libmhost-{}-{}",
        std::process::id(),
        std::thread::current()
            .name()
            .unwrap_or("t")
            .replace("::", "_")
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// The host compiler flags: SSE arithmetic, no contraction, no builtins.
fn host_flags() -> Vec<String> {
    [
        "-O2",
        "-std=gnu11",
        "-ffp-contract=off",
        "-fno-builtin",
        "-fno-math-errno",
        "-msse2",
        "-mfpmath=sse",
        "-w",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect()
}

/// Writes the libm sources (and <sharc_math.h> for the fast tier) into `dir`; their
/// compiler arguments.
fn libm_args(dir: &Path) -> Vec<String> {
    let mut args = Vec::new();
    for (file, src) in libsharc_rt::LIBM {
        let p = dir.join(file);
        std::fs::write(&p, libsharc_rt::libm_source(src)).unwrap();
        args.push(p.display().to_string());
        if let Some((_, d)) = GROUPS.iter().find(|(f, _)| f == file) {
            args.push(format!("-D{d}"));
        }
    }
    if let Some(h) = cfront::headers::builtin_header("sharc_math.h") {
        std::fs::write(dir.join("sharc_math.h"), h).unwrap();
        args.push(format!("-I{}", dir.display()));
        args.push("-DLIBM_FAST".into());
    }
    args
}

/// Compiles libm and harness.c with the host compiler.
fn build_harness() -> PathBuf {
    let dir = work_dir();
    let mut args = host_flags();
    args.extend(libm_args(&dir));
    let h = dir.join("harness.c");
    std::fs::write(&h, include_str!("harness.c")).unwrap();
    args.push(h.display().to_string());
    let exe = dir.join("harness");
    args.extend([
        "-o".into(),
        exe.display().to_string(),
        "-lm".into(),
        "-lpthread".into(),
    ]);
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let out = Command::new(&cc)
        .args(&args)
        .output()
        .unwrap_or_else(|e| panic!("the libm host tests need a C compiler ({cc}): {e}"));
    assert!(
        out.status.success(),
        "host build of libm failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    exe
}

/// One sweep's result line (harness.c).
#[derive(Debug, Clone, Default)]
pub struct Stats {
    pub max_ulp: f64,
    pub arg: u32,
    pub arg2: u32,
    pub got: u32,
    pub reference: f64,
    pub n: u64,
    /// Results in the wrong class (NaN, infinity, sign, flushed when they must not be).
    pub bad: u64,
    /// Zero results with the wrong sign.
    pub zsign: u64,
    pub mono: u64,
    pub sym: u64,
    pub max_abs: f64,
    pub max_rel: f64,
}

impl std::fmt::Display for Stats {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "max {:.4} ulp at {:#010x} ({:e}){} -> {:#010x} ({:e}), reference {:e}; {} inputs, \
             {} wrong class, {} zero sign, {} monotonicity, {} symmetry",
            self.max_ulp,
            self.arg,
            f32::from_bits(self.arg),
            if self.arg2 != 0 {
                format!(", {:#010x} ({:e})", self.arg2, f32::from_bits(self.arg2))
            } else {
                String::new()
            },
            self.got,
            f32::from_bits(self.got),
            self.reference,
            self.n,
            self.bad,
            self.zsign,
            self.mono,
            self.sym
        )
    }
}

fn parse(line: &str) -> Stats {
    let mut s = Stats::default();
    for (k, v) in line.split_whitespace().filter_map(|kv| kv.split_once('=')) {
        let _known = set_hex(&mut s, k, v) || set_count(&mut s, k, v) || set_float(&mut s, k, v);
    }
    s
}

/// The encodings of a result line (hexadecimal); false if `k` is not one.
fn set_hex(s: &mut Stats, k: &str, v: &str) -> bool {
    let x = || u32::from_str_radix(v.trim_start_matches("0x"), 16).unwrap();
    match k {
        "arg" => s.arg = x(),
        "arg2" => s.arg2 = x(),
        "got" => s.got = x(),
        _ => return false,
    }
    true
}

/// The counters of a result line; false if `k` is not one.
fn set_count(s: &mut Stats, k: &str, v: &str) -> bool {
    let n = || v.parse().unwrap();
    match k {
        "n" => s.n = n(),
        "bad" => s.bad = n(),
        "zsign" => s.zsign = n(),
        "mono" => s.mono = n(),
        "sym" => s.sym = n(),
        _ => return false,
    }
    true
}

/// The error measures of a result line; false if `k` is not one.
fn set_float(s: &mut Stats, k: &str, v: &str) -> bool {
    match k {
        "max_ulp" => s.max_ulp = v.parse().unwrap(),
        "ref" => s.reference = v.parse().unwrap_or(f64::NAN),
        "abs" => s.max_abs = v.parse().unwrap(),
        "rel" => s.max_rel = v.parse().unwrap(),
        _ => return false,
    }
    true
}

fn threads() -> usize {
    std::env::var("SHARC_LIBM_THREADS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(2) /* the tests share the machine; SHARC_LIBM_THREADS=n for more */
        .clamp(1, 64)
}

fn run(args: &[String]) -> String {
    let out = Command::new(harness()).args(args).output().unwrap();
    assert!(out.status.success(), "harness {args:?} failed");
    String::from_utf8(out.stdout).unwrap()
}

/// Unary `name` over the encodings `lo..=hi` with stride `step`.
pub fn sweep(name: &str, (lo, hi): (u32, u32), step: u64) -> Stats {
    parse(&run(&[
        "sweep".into(),
        name.into(),
        format!("{lo:x}"),
        format!("{hi:x}"),
        step.to_string(),
        threads().to_string(),
    ]))
}

/// Binary `name` over `n` structured random pairs.
pub fn pairs(name: &str, n: u64, seed: u64) -> Stats {
    parse(&run(&[
        "pairs".into(),
        name.into(),
        n.to_string(),
        seed.to_string(),
        threads().to_string(),
    ]))
}

fn pipe(args: &[&str], input: String) -> Vec<u32> {
    let mut c = Command::new(harness())
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = c.stdin.take().unwrap();
    let w = std::thread::spawn(move || stdin.write_all(input.as_bytes()).unwrap());
    let out = c.wait_with_output().unwrap();
    w.join().unwrap();
    assert!(out.status.success());
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(|l| u32::from_str_radix(l.trim(), 16).unwrap())
        .collect()
}

/// The host results of `name` for argument words (`b` is ignored by unary functions).
pub fn eval(name: &str, args: &[(u32, u32)]) -> Vec<u32> {
    let input: String = args.iter().map(|(a, b)| format!("{a:x} {b:x}\n")).collect();
    pipe(&["eval", name], input)
}

/// SSE results with FTZ|DAZ of `(op, a, b)`, op one of `+ - * / s` (s: square root of a).
pub fn arith(ops: &[(char, u32, u32)]) -> Vec<u32> {
    let input: String = ops
        .iter()
        .map(|(o, a, b)| format!("{o} {a:x} {b:x}\n"))
        .collect();
    pipe(&["arith"], input)
}
