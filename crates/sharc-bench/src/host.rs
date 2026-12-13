// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! The x86 oracle: the kernel built by the host C compiler and run natively, compared with
//! the simulator bit for bit.
//!
//! The host build must evaluate exactly the binary32 operations the C source asks for, in
//! source order, under the SHARC's denormal rule:
//!
//! - SSE scalar arithmetic (`-msse2 -mfpmath=sse`), no x87 excess precision;
//! - no contraction into fused multiply-add (`-ffp-contract=off`): sharc-cc never fuses a
//!   multiply and an add into one rounding;
//! - no library or builtin substitution (`-fno-builtin`), no errno handling around the
//!   builtins the headers use (`-fno-math-errno`);
//! - `double` is `float` and unsuffixed constants are float (`host/bench_host.h`,
//!   `-fsingle-precision-constant`), as in sharc-cc's default mode (docs/abi.md);
//! - flush-to-zero and denormals-are-zero in MXCSR (`host/host_main.c`): the SHARC flushes
//!   denormal operands and results to zero (PGR 3-38). Whether x86 FTZ and `sir::arith`
//!   (rounding with an unbounded exponent, then the flush) agree on every result at the
//!   underflow boundary is not proven here; no kernel has hit a difference, and one that does
//!   fails with the word and both values named.
//!
//! Float division and square root are correctly rounded on both sides; `-ffast-math` builds
//! (RECIPS-based division) are not compared here.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

/// Flags of the host build, besides `-include bench_host.h` for the kernel.
pub const CFLAGS: &[&str] = &[
    "-O2",
    "-ffp-contract=off",
    "-fno-builtin",
    "-fno-math-errno",
    "-msse2",
    "-mfpmath=sse",
    "-fsingle-precision-constant",
    "-w",
];

const SHIM: &str = include_str!("../host/bench_host.h");
const MAIN: &str = include_str!("../host/host_main.c");

// TRLC-LINKS: REQ-TC-071
/// The host C compiler: `SHARC_BENCH_CC`, else `CC`, else `cc`.
pub fn compiler() -> String {
    std::env::var("SHARC_BENCH_CC")
        .or_else(|_| std::env::var("CC"))
        .unwrap_or_else(|_| "cc".into())
}

struct TempDir(PathBuf);

impl TempDir {
    // TRLC-LINKS: REQ-TC-071
    fn new() -> std::io::Result<TempDir> {
        static N: AtomicU64 = AtomicU64::new(0);
        let p = std::env::temp_dir().join(format!(
            "sharc-bench-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&p)?;
        Ok(TempDir(p))
    }
}

impl Drop for TempDir {
    // TRLC-LINKS: REQ-TC-071
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

// TRLC-LINKS: REQ-TC-071
fn cc(args: &[&str], dir: &Path) -> Result<(), String> {
    let c = compiler();
    let o = Command::new(&c)
        .args(args)
        .current_dir(dir)
        .output()
        .map_err(|e| {
            format!(
                "x86 oracle: cannot run the host C compiler `{}` ({}); install it or set CC \
                 (the oracle is never skipped)",
                c, e
            )
        })?;
    if !o.status.success() {
        return Err(format!(
            "x86 oracle: `{} {}` failed:\n{}",
            c,
            args.join(" "),
            String::from_utf8_lossy(&o.stderr)
        ));
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-071
/// Writes `text` to `file` in `dir`.
fn write(dir: &Path, file: &str, text: &str) -> Result<(), String> {
    std::fs::write(dir.join(file), text).map_err(|e| format!("x86 oracle: write {}: {}", file, e))
}

// TRLC-LINKS: REQ-TC-071
/// Runs the host compiler with [`CFLAGS`] followed by `args`.
fn compile(dir: &Path, args: &[&str]) -> Result<(), String> {
    let mut a: Vec<&str> = CFLAGS.to_vec();
    a.extend(args);
    cc(&a, dir)
}

// TRLC-LINKS: REQ-TC-071
/// For a kernel that calls the math library: cfront's headers next to it (with the macro
/// sharc-cc predefines in its default mode) and every libm source compiled as its own unit,
/// as the target links them. Returns the kernel's extra flags and the libm objects.
fn libm_units(dir: &Path) -> Result<(Vec<&'static str>, Vec<String>), String> {
    for h in crate::libm::HEADERS {
        let text = cfront::headers::builtin_header(h)
            .ok_or_else(|| format!("x86 oracle: no built-in header {}", h))?;
        write(dir, h, text)?;
    }
    let mut objs = Vec::new();
    for (k, (file, text)) in libsharc_rt::LIBM.iter().enumerate() {
        let (c, o) = (format!("libm{}_{}", k, file), format!("libm{}.o", k));
        write(dir, &c, &libsharc_rt::libm_source(text))?;
        compile(dir, &["-c", &c, "-o", &o])?;
        objs.push(o);
    }
    Ok((
        vec!["-I.", "-D__DOUBLES_ARE_FLOATS__=1", "-DSHARC_BENCH_LIBM"],
        objs,
    ))
}

// TRLC-LINKS: REQ-TC-071
/// Builds the host executable `kernel` in `dir`.
fn build(dir: &Path, src: &str, name: &str) -> Result<(), String> {
    write(dir, "bench_host.h", SHIM)?;
    write(dir, "host_main.c", MAIN)?;
    write(dir, name, src)?;
    compile(dir, &["-c", "host_main.c", "-o", "host_main.o"])?;
    let (mut flags, libm) = if crate::libm::uses_libm(src) {
        libm_units(dir)?
    } else {
        (Vec::new(), Vec::new())
    };
    flags.extend(["-include", "bench_host.h", "-c", name, "-o", "kernel.o"]);
    compile(dir, &flags)?;
    let mut a: Vec<&str> = vec!["kernel.o", "host_main.o"];
    a.extend(libm.iter().map(String::as_str));
    // `__builtin_fmin`/`fmax` (exact) become calls to the system library's double functions
    // under -fno-builtin; the objects above define the libm functions, which take precedence.
    if !libm.is_empty() {
        a.push("-lm");
    }
    a.extend(["-o", "kernel"]);
    cc(&a, dir)
}

// TRLC-LINKS: REQ-TC-071
/// The words `kernel` in `dir` prints.
fn execute(dir: &Path, words: u32) -> Result<Vec<u32>, String> {
    let o = Command::new(dir.join("kernel"))
        .arg(words.to_string())
        .output()
        .map_err(|e| format!("x86 oracle: run: {}", e))?;
    if !o.status.success() {
        return Err(format!(
            "x86 oracle: the host build exited with {}",
            o.status
        ));
    }
    let v = String::from_utf8_lossy(&o.stdout)
        .lines()
        .map(|l| u32::from_str_radix(l.trim(), 16).map_err(|e| e.to_string()))
        .collect::<Result<Vec<u32>, String>>()?;
    if v.len() != words as usize {
        return Err(format!(
            "x86 oracle: {} words printed, {} expected",
            v.len(),
            words
        ));
    }
    Ok(v)
}

/// `out[..words]` of the kernel built for and run on the host.
// TRLC-LINKS: REQ-TC-071
pub fn run(src: &str, name: &str, words: u32) -> Result<Vec<u32>, String> {
    if !cfg!(target_arch = "x86_64") {
        return Err("x86 oracle: the host is not x86-64 (MXCSR FTZ/DAZ needed)".into());
    }
    let t = TempDir::new().map_err(|e| format!("x86 oracle: temporary directory: {}", e))?;
    build(&t.0, src, name)?;
    execute(&t.0, words)
}
