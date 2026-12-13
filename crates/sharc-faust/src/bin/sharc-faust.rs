// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! `sharc-faust`: the Faust front end's command (docs/faust.md).
//!
//! ```text
//! sharc-faust NAME DSP -o OUT.c [--bench] [--sir] [--scalars-first] [--faust FAUST]
//!             [--faust-sir FAUST_SIR] [--sharc-cc BIN [--exact] [-S]]
//! sharc-faust difftest DSP... --work DIR [...]
//! sharc-faust compile-ratio TIMES... [...]
//! ```
//!
//! The first form writes OUT.c: Faust's C output of DSP (the struct and functions named NAME)
//! made self-contained for sharc-cc, behind the licence gate, with the sharc-bench harness
//! (`--bench`). `--sir` also writes OUT.sir (the SIR backend's module) and OUT_h.c (the prelude,
//! the module's declarations and the harness); `sharc-bench OUT.c --sim OUT_h.c,OUT.sir` runs it
//! against the x86 build of OUT.c. `--sharc-cc` compiles OUT.c (`-O2 -ffast-math`, `--exact`
//! without fast math) to OUT.o, or with `-S` to OUT.s. Faust is `--faust`, `$FAUST`,
//! `target/faust-sir/bin/faust` or `faust` on PATH; the SIR backend `--faust-sir`,
//! `$FAUST_SIR`, `target/faust-sir/bin/faust-sir` or `faust-sir` on PATH.

use sharc_faust::gen::{self, Request};
use sharc_faust::{difftest, find_tool, ratio};
use std::path::{Path, PathBuf};
use std::process::{exit, Command};

const USAGE: &str = "usage: sharc-faust NAME DSP -o OUT.c [--bench] [--sir] [--scalars-first]
                   [--faust FAUST] [--faust-sir FAUST_SIR] [--sharc-cc BIN [--exact] [-S]]
       sharc-faust difftest DSP... --work DIR [--sets O2,Os,fast] [--via c|sir|both] ...
       sharc-faust compile-ratio TIMES... [--factor 3] [--plus 2] [--top N]";

// TRLC-LINKS: REQ-TC-055
fn fail(m: impl std::fmt::Display) -> ! {
    eprintln!("sharc-faust: {m}");
    exit(1)
}

/// The generator's command line.
#[derive(Default)]
struct Cli {
    req: Request,
    sir: bool,
    faust: Option<String>,
    faust_sir: Option<String>,
    sharc_cc: Option<String>,
    exact: bool,
    asm: bool,
}

// TRLC-LINKS: REQ-TC-055
fn parse(args: Vec<String>) -> Cli {
    let mut cli = Cli::default();
    let mut pos = Vec::new();
    let mut it = args.into_iter();
    while let Some(a) = it.next() {
        let mut val = || {
            it.next()
                .unwrap_or_else(|| fail(format!("{a} needs a value")))
        };
        match a.as_str() {
            "-o" | "--out" => cli.req.out = val(),
            "--bench" => cli.req.bench = true,
            "--scalars-first" => cli.req.scalars_first = true,
            "--sir" => cli.sir = true,
            "--faust" => cli.faust = Some(val()),
            "--faust-sir" => cli.faust_sir = Some(val()),
            "--sharc-cc" => cli.sharc_cc = Some(val()),
            "--exact" => cli.exact = true,
            "-S" => cli.asm = true,
            "-h" | "--help" => {
                println!("{USAGE}");
                exit(0)
            }
            _ if a.starts_with('-') => fail(format!("unknown option {a}\n{USAGE}")),
            _ => pos.push(a),
        }
    }
    let [name, dsp] = <[String; 2]>::try_from(pos).unwrap_or_else(|_| fail(USAGE));
    if cli.req.out.is_empty() {
        fail(format!("no -o OUT.c\n{USAGE}"));
    }
    if (cli.exact || cli.asm) && cli.sharc_cc.is_none() {
        fail("--exact and -S need --sharc-cc");
    }
    (cli.req.name, cli.req.dsp) = (name, dsp);
    cli
}

// TRLC-LINKS: REQ-TC-055
fn write(path: &Path, text: &str) {
    std::fs::write(path, text).unwrap_or_else(|e| fail(format!("{}: {e}", path.display())));
}

// TRLC-LINKS: REQ-TC-055
/// OUT with its extension replaced by `suffix` (`.sir`, `_h.c`, `.o`).
fn beside(out: &str, suffix: &str) -> PathBuf {
    let p = Path::new(out);
    p.with_file_name(format!(
        "{}{suffix}",
        p.file_stem().unwrap_or_default().to_string_lossy()
    ))
}

// TRLC-LINKS: REQ-TC-055
/// Compiles OUT.c with sharc-cc -O2 [-ffast-math] to OUT.o or OUT.s.
fn compile(cli: &Cli, cc: &str) {
    let mut c = Command::new(cc);
    c.arg(if cli.asm { "-S" } else { "-c" }).arg("-O2");
    if !cli.exact {
        c.arg("-ffast-math");
    }
    let dst = beside(&cli.req.out, if cli.asm { ".s" } else { ".o" });
    c.arg(&cli.req.out).arg("-o").arg(dst);
    let st = c
        .status()
        .unwrap_or_else(|e| fail(format!("cannot run {cc}: {e}")));
    if !st.success() {
        exit(1);
    }
}

// TRLC-LINKS: REQ-TC-055
// ENGMODEL-LINKS: DO-TC-FAUST-PROGRAM, DO-TC-SIR-MODULE
fn generate(cli: &Cli) {
    let faust = find_tool(cli.faust.as_deref(), "FAUST", "faust");
    let p = gen::c_program(&faust, &cli.req).unwrap_or_else(|e| fail(e));
    let c = gen::c_file(&cli.req, &p).unwrap_or_else(|e| fail(e));
    write(Path::new(&cli.req.out), &c);
    if cli.sir {
        let fs = find_tool(cli.faust_sir.as_deref(), "FAUST_SIR", "faust-sir");
        let sir = gen::faust_sir(&fs, &cli.req).unwrap_or_else(|e| fail(e));
        let files = gen::sir_files(&cli.req, &sir, &p.notes).unwrap_or_else(|e| fail(e));
        write(&beside(&cli.req.out, ".sir"), &files.sir);
        write(&beside(&cli.req.out, "_h.c"), &files.decls);
    }
    if let Some(cc) = &cli.sharc_cc {
        compile(cli, cc);
    }
}

// ENGMODEL-LINKS: DO-TC-FAUST-PROGRAM
// TRLC-LINKS: REQ-TC-055, REQ-TC-070, REQ-TC-260
fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("difftest") => {
            args.remove(0);
            let a = difftest::Args::parse(args).unwrap_or_else(|e| fail(e));
            print!("{}", difftest::main(&a).unwrap_or_else(|e| fail(e)));
        }
        Some("compile-ratio") => {
            args.remove(0);
            let (report, over) = ratio::main(args).unwrap_or_else(|e| fail(e));
            print!("{report}");
            exit(i32::from(over));
        }
        None => fail(USAGE),
        _ => generate(&parse(args)),
    }
}
