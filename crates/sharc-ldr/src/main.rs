// ENGMODEL-OWNER-UNIT: FU-TC-LDR
//! sharc-ldr build IN.elf -o OUT.ldr [--kernel K.elf | --no-kernel] (default: the built-in open kernel) [--format bin|hex] [--min-zero-run N]
//! sharc-ldr walk  IN.ldr [--no-kernel] [--format bin|hex]
//!
//! Stream files: `bin` = little-endian 32-bit words (the order the SPI host shifts them,
//! LSB first); `hex` = one 32-bit word per line, 8 hex digits.

use sharc_ldr::{build, stream};
use std::process::exit;

// TRLC-LINKS: REQ-TC-030, REQ-TC-032
fn fail(m: impl std::fmt::Display) -> ! {
    eprintln!("sharc-ldr: {m}");
    exit(1)
}

// TRLC-LINKS: REQ-TC-030, REQ-TC-032
fn read_words(path: &str, fmt: &str) -> Vec<u32> {
    let b = std::fs::read(path).unwrap_or_else(|e| fail(format!("{path}: {e}")));
    match fmt {
        "bin" => stream::words_from_bytes(&b).unwrap_or_else(|e| fail(e)),
        "hex" => String::from_utf8_lossy(&b)
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .map(|l| {
                let l = l.trim_start_matches("0x").trim_start_matches("0X");
                u32::from_str_radix(l, 16).unwrap_or_else(|_| fail(format!("bad hex word '{l}'")))
            })
            .collect(),
        f => fail(format!("unknown format {f}")),
    }
}

// TRLC-LINKS: REQ-TC-030
fn read_obj(path: &str) -> sharc_obj::Object {
    let b = std::fs::read(path).unwrap_or_else(|e| fail(format!("{path}: {e}")));
    sharc_obj::Object::parse(&b).unwrap_or_else(|e| fail(format!("{path}: {e}")))
}

const USAGE: &str = "usage: sharc-ldr build IN.elf -o OUT.ldr [--kernel K.elf|--no-kernel] [--format bin|hex] [--min-zero-run N] [--ext-init FILE]\n       sharc-ldr walk IN.ldr [--no-kernel] [--format bin|hex]";

/// The command line.
struct Cli {
    cmd: Option<String>,
    input: Option<String>,
    out: Option<String>,
    kernel: Option<String>,
    no_kernel: bool,
    fmt: String,
    opts: build::Options,
}

// TRLC-LINKS: REQ-TC-030, REQ-TC-032
/// The value of option `a` (the next argument).
fn need(it: &mut impl Iterator<Item = String>, a: &str) -> String {
    it.next()
        .unwrap_or_else(|| fail(format!("{a} needs an argument")))
}

// TRLC-LINKS: REQ-TC-030
/// `--ext-init FILE`.
fn ext_init(f: &str) -> sharc_ldr::ext::ExtInit {
    let t = std::fs::read_to_string(f).unwrap_or_else(|e| fail(format!("{f}: {e}")));
    sharc_ldr::ext::ExtInit::parse(&t).unwrap_or_else(|e| fail(format!("{f}: {e}")))
}

impl Cli {
    // TRLC-LINKS: REQ-TC-030, REQ-TC-032
    /// An option with a value (false: `a` is none of them).
    fn valued(&mut self, a: &str, it: &mut impl Iterator<Item = String>) -> bool {
        match a {
            "-o" => self.out = Some(need(it, a)),
            "--kernel" => self.kernel = Some(need(it, a)),
            "--ext-init" => self.opts.ext_init = Some(ext_init(&need(it, a))),
            "--format" => self.fmt = need(it, a),
            "--min-zero-run" => {
                self.opts.min_zero_run = need(it, a)
                    .parse()
                    .unwrap_or_else(|_| fail("bad --min-zero-run"))
            }
            _ => return false,
        }
        true
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-032
    /// One argument (false: `--help`).
    fn arg(&mut self, a: String, it: &mut impl Iterator<Item = String>) -> bool {
        if self.valued(&a, it) {
            return true;
        }
        match a.as_str() {
            "--no-kernel" => self.no_kernel = true,
            "-h" | "--help" => return false,
            _ => self.positional(a),
        }
        true
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-032
    /// The command, then the input.
    fn positional(&mut self, a: String) {
        if a.starts_with('-') {
            fail(format!("unknown option {a}"));
        }
        if self.cmd.is_none() {
            self.cmd = Some(a);
        } else if self.input.is_none() {
            self.input = Some(a);
        } else {
            fail(format!("unexpected argument {a}"));
        }
    }

    // TRLC-LINKS: REQ-TC-032
    fn walk(&self, input: &str) {
        let w = read_words(input, &self.fmt);
        let kw = if self.no_kernel {
            0
        } else {
            stream::KERNEL_WORDS
        };
        let s = stream::walk(&w, kw).unwrap_or_else(|e| fail(e));
        print!("{}", stream::describe(&s));
        if !s.problems.is_empty() {
            exit(1);
        }
    }

    // TRLC-LINKS: REQ-TC-030, REQ-TC-031
    /// The kernel words: none, from `--kernel`, or the built-in one.
    fn kernel_words(&self) -> Vec<u32> {
        match (&self.kernel, self.no_kernel) {
            (_, true) => Vec::new(),
            (Some(k), false) => build::kernel_from_exe(&read_obj(k)).unwrap_or_else(|e| fail(e)),
            (None, false) => sharc_ldr::kernel::kernel_words_for(self.opts.ext_init.as_ref())
                .unwrap_or_else(|e| fail(e)),
        }
    }

    // TRLC-LINKS: REQ-TC-030
    fn build(&self, input: &str) {
        let exe = read_obj(input);
        let k = self.kernel_words();
        let b = build::build(&exe, &k, &self.opts).unwrap_or_else(|e| fail(e));
        for w in &b.warnings {
            eprintln!("sharc-ldr: warning: {w}");
        }
        let out = self.out.as_deref().unwrap_or_else(|| fail("no -o output"));
        let bytes = match self.fmt.as_str() {
            "bin" => stream::words_to_bytes(&b.words),
            "hex" => b
                .words
                .iter()
                .map(|w| format!("{w:08X}\n"))
                .collect::<String>()
                .into_bytes(),
            f => fail(format!("unknown format {f}")),
        };
        std::fs::write(out, bytes).unwrap_or_else(|e| fail(format!("{out}: {e}")));
    }
}

// ENGMODEL-LINKS: IF-TC-LDR-CLI, FLOW-TC-BUILD, DO-TC-EXECUTABLE, DO-TC-BOOT-STREAM
// TRLC-LINKS: REQ-TC-030, REQ-TC-032
fn main() {
    if sharc_obj::version_asked("sharc-ldr") {
        return;
    }
    let mut cli = Cli {
        cmd: None,
        input: None,
        out: None,
        kernel: None,
        no_kernel: false,
        fmt: "bin".to_string(),
        opts: build::Options::default(),
    };
    let mut it = std::env::args().skip(1);
    while let Some(a) = it.next() {
        if !cli.arg(a, &mut it) {
            println!("{USAGE}");
            return;
        }
    }
    let input = cli.input.clone().unwrap_or_else(|| fail("no input file"));
    match cli.cmd.as_deref() {
        Some("walk") => cli.walk(&input),
        Some("build") => cli.build(&input),
        _ => fail("command must be 'build' or 'walk'"),
    }
}
