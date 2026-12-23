// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! The host model of the 40-bit libm (docs/libm.md): libsharc-rt's `f40_*.c` sources built
//! as C++ over `f40host.hpp` (a 40-bit float type whose operations are sir::arith's
//! `FMode::EXT` in integers, standing for `__f40`) into `harness.cpp`, which measures them
//! against the system's x87 long double functions and, when the build finds MPFR, against
//! MPFR. A missing C++ compiler (`CXX`, default `c++`) is an error, a missing MPFR only in a
//! complete run ([`repo_policy::needs`]; `harness mpfr` says which reference the run had).
#![allow(dead_code)]

use repo_policy::needs::have;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

/// Sources of `libsharc_rt::LIBM_F40` the harness knows, with the macro that enables their
/// functions in harness.cpp.
const GROUPS: &[(&str, &str)] = &[
    ("f40_exp.c", "LM40_EXP"),
    ("f40_log.c", "LM40_LOG"),
    ("f40_trig.c", "LM40_TRIG"),
    ("f40_pow.c", "LM40_POW"),
    ("f40_root.c", "LM40_ROOT"),
    ("f40_hyp.c", "LM40_HYP"),
    ("f40_invhyp.c", "LM40_INVHYP"),
];

/// Builds the harness once per test process; returns its path.
pub fn harness() -> PathBuf {
    static H: OnceLock<PathBuf> = OnceLock::new();
    H.get_or_init(build_harness).clone()
}

fn work_dir() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "libm40host-{}-{}",
        std::process::id(),
        std::thread::current()
            .name()
            .unwrap_or("t")
            .replace("::", "_")
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Compiles the 40-bit libm sources and harness.cpp with the host C++ compiler, with MPFR
/// when that links (`SHARC_LIBM40_NO_MPFR=1` builds without).
fn build_harness() -> PathBuf {
    let dir = work_dir();
    std::fs::write(dir.join("f40host.hpp"), include_str!("f40host.hpp")).unwrap();
    std::fs::write(dir.join("harness.cpp"), include_str!("harness.cpp")).unwrap();
    let mut args: Vec<String> = ["-O2", "-std=gnu++17", "-w", "-include"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    args.push(dir.join("f40host.hpp").display().to_string());
    args.extend(["-x".into(), "c++".into()]);
    for (file, src) in libsharc_rt::LIBM_F40 {
        if let Some((_, d)) = GROUPS.iter().find(|(f, _)| f == file) {
            let p = dir.join(file);
            std::fs::write(&p, libsharc_rt::libm_source(src)).unwrap();
            args.push(p.display().to_string());
            args.push(format!("-D{d}"));
        }
    }
    args.push(dir.join("harness.cpp").display().to_string());
    let exe = dir.join("harness");
    args.extend(["-o".into(), exe.display().to_string()]);
    let cxx = std::env::var("CXX").unwrap_or_else(|_| "c++".into());
    let compile = |extra: &[&str]| {
        Command::new(&cxx)
            .args(&args)
            .args(extra)
            .output()
            .unwrap_or_else(|e| {
                panic!("the 40-bit libm host tests need a C++ compiler ({cxx}): {e}")
            })
    };
    let no_mpfr = std::env::var_os("SHARC_LIBM40_NO_MPFR").is_some_and(|v| v == "1");
    let with_mpfr = || {
        let out = compile(&["-DLIBM40_MPFR", "-lmpfr", "-lgmp", "-lm"]);
        have(out.status.success(), "MPFR (libmpfr-dev)")
    };
    if !no_mpfr && with_mpfr() {
        return exe;
    }
    let out = compile(&["-lm"]);
    assert!(
        out.status.success(),
        "host build of the 40-bit libm failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    exe
}

/// Whether the harness has the MPFR reference.
pub fn has_mpfr() -> bool {
    run(&["mpfr"]).trim() == "yes"
}

/// One measurement's result line (harness.cpp).
#[derive(Debug, Clone, Default)]
pub struct Stats {
    pub max_ulp: f64,
    pub arg: u64,
    pub arg2: u64,
    pub got: u64,
    pub reference: f64,
    pub n: u64,
    /// Results in the wrong class (NaN, infinity, sign, zero), with the first such argument.
    pub bad: u64,
    pub bad_arg: u64,
    pub bad_arg2: u64,
    /// Zero results with the wrong sign.
    pub zsign: u64,
    pub mono: u64,
    pub sym: u64,
    /// Results whose exact value lies below 2^-126 (a zero or 2^-126, not measured).
    pub tiny: u64,
    /// Arguments computed again with MPFR.
    pub mp: u64,
    /// The largest difference between the long double and the MPFR error figures.
    pub refdiff: f64,
}

impl Stats {
    /// The two measurements as one.
    pub fn merge(mut self, o: Stats) -> Stats {
        if o.max_ulp > self.max_ulp {
            (self.max_ulp, self.arg, self.arg2) = (o.max_ulp, o.arg, o.arg2);
            (self.got, self.reference) = (o.got, o.reference);
        }
        if self.bad == 0 {
            (self.bad_arg, self.bad_arg2) = (o.bad_arg, o.bad_arg2);
        }
        self.n += o.n;
        self.bad += o.bad;
        self.zsign += o.zsign;
        self.mono += o.mono;
        self.sym += o.sym;
        self.tiny += o.tiny;
        self.mp += o.mp;
        self.refdiff = self.refdiff.max(o.refdiff);
        self
    }
}

impl std::fmt::Display for Stats {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "max {:.4} ulp at {:#012x}, {:#012x} -> {:#012x} (reference {:e}); {} inputs, {} wrong \
             class (first {:#012x}, {:#012x}), {} zero sign, {} monotonicity, {} symmetry, {} below \
             2^-126, {} by MPFR (references differ by at most {:.1e} ulp)",
            self.max_ulp,
            self.arg,
            self.arg2,
            self.got,
            self.reference,
            self.n,
            self.bad,
            self.bad_arg,
            self.bad_arg2,
            self.zsign,
            self.mono,
            self.sym,
            self.tiny,
            self.mp,
            self.refdiff
        )
    }
}

/// One result line of the harness: `key=value` fields, counts in decimal, encodings in
/// hexadecimal; a missing field is zero.
fn parse(line: &str) -> Stats {
    let kv: std::collections::HashMap<&str, &str> = line
        .split_whitespace()
        .filter_map(|kv| kv.split_once('='))
        .collect();
    let hex = |k: &str| kv.get(k).map_or(0, |v| u64::from_str_radix(v, 16).unwrap());
    let count = |k: &str| kv.get(k).map_or(0, |v| v.parse::<u64>().unwrap());
    let real = |k: &str| kv.get(k).and_then(|v| v.parse::<f64>().ok());
    Stats {
        max_ulp: real("max_ulp").unwrap_or(0.0),
        arg: hex("arg"),
        arg2: hex("arg2"),
        got: hex("got"),
        reference: real("ref").unwrap_or(f64::NAN),
        n: count("n"),
        bad: count("bad"),
        bad_arg: hex("bad_arg"),
        bad_arg2: hex("bad_arg2"),
        zsign: count("zsign"),
        mono: count("mono"),
        sym: count("sym"),
        tiny: count("tiny"),
        mp: count("mp"),
        refdiff: real("refdiff").unwrap_or(0.0),
    }
}

fn run(args: &[&str]) -> String {
    let out = Command::new(harness()).args(args).output().unwrap();
    assert!(out.status.success(), "harness {args:?} failed");
    String::from_utf8(out.stdout).unwrap()
}

fn pipe(args: &[&str], input: String) -> String {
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
    assert!(out.status.success(), "harness {args:?} failed");
    String::from_utf8(out.stdout).unwrap()
}

/// `name` over `n` structured random arguments (pairs for the binary functions).
pub fn random(name: &str, seed: u64, n: u64) -> Stats {
    parse(&run(&["random", name, &seed.to_string(), &n.to_string()]))
}

/// Unary `name` over the 40-bit encodings `lo`, `lo + step`, ... below `hi`; with `step` 1
/// the monotonicity of neighbours is checked too.
pub fn stride(name: &str, (lo, hi): (u64, u64), step: u64) -> Stats {
    parse(&run(&[
        "stride",
        name,
        &lo.to_string(),
        &hi.to_string(),
        &step.to_string(),
    ]))
}

/// `name` over the hard cases the harness makes itself.
pub fn hard(name: &str) -> Stats {
    parse(&run(&["hard", name]))
}

/// `name` over the given arguments, measured.
pub fn list(name: &str, args: &[(u64, u64)]) -> Stats {
    let input: String = args.iter().map(|(a, b)| format!("{a:x} {b:x}\n")).collect();
    parse(&pipe(&["list", name], input))
}

/// The host results of `name` for the arguments (`b` is ignored by unary functions).
pub fn eval(name: &str, args: &[(u64, u64)]) -> Vec<u64> {
    let input: String = args.iter().map(|(a, b)| format!("{a:x} {b:x}\n")).collect();
    pipe(&["eval", name], input)
        .lines()
        .map(|l| u64::from_str_radix(l.trim(), 16).unwrap())
        .collect()
}

/// The model's results of `(op, a, b)` (harness.cpp `ops`): `+ - * /`, `s` square root, `n`
/// negation, `a` absolute value, `t` truncation to int, `f` int to float, `r` rounding to
/// 24 bits, `c` comparison (0 less, 1 equal, 2 greater, 3 unordered), `m` a * b + b.
pub fn ops(list: &[(char, u64, u64)]) -> Vec<u64> {
    let input: String = list
        .iter()
        .map(|(o, a, b)| format!("{o} {a:x} {b:x}\n"))
        .collect();
    pipe(&["ops"], input)
        .lines()
        .map(|l| u64::from_str_radix(l.trim(), 16).unwrap())
        .collect()
}
