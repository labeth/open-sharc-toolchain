// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! `sharc-faust`: the Faust front end's command (docs/faust.md).
//!
//! ```text
//! sharc-faust NAME DSP -o OUT.c [--bench] [--sir] [--scalars-first] [--faust FAUST]
//!             [--faust-sir FAUST_SIR] [--sharc-cc BIN [--exact] [-fwcet-safe]
//!             [-fdouble=32|40|64] [-flong-double=32|40] [-S]]
//! sharc-faust difftest DSP... --work DIR [...]
//! sharc-faust compile-ratio TIMES... [...]
//! ```
//!
//! The first form writes OUT.c: Faust's C output of DSP (the struct and functions named NAME)
//! made self-contained for sharc-cc, behind the licence gate, with the sharc-bench harness
//! (`--bench`). `--sir` also writes OUT.sir (the SIR backend's module) and OUT_h.c (the prelude,
//! the module's declarations and the harness); `sharc-bench OUT.c --sim OUT_h.c,OUT.sir` runs it
//! against the x86 build of OUT.c. `--sharc-cc` compiles OUT.c (`-O2 -ffast-math`, `--exact`
//! without fast math, `-fwcet-safe` passed on: no clocked loop; `-fdouble=N` and
//! `-flong-double=N` passed on: the formats of `double` and `long double`) to OUT.o, or with
//! `-S` to OUT.s. Faust is `--faust`, `$FAUST`,
//! `target/faust-sir/bin/faust` or `faust` on PATH; the SIR backend `--faust-sir`,
//! `$FAUST_SIR`, `target/faust-sir/bin/faust-sir` or `faust-sir` on PATH.

use sharc_faust::gen::{self, Request};
use sharc_faust::{difftest, find_tool, ratio};
use std::path::{Path, PathBuf};
use std::process::{exit, Command};

const USAGE: &str =
    "usage: sharc-faust NAME DSP -o OUT.c [--bench] [--sir [--reserve N [--reserve-pm N]]]
                   [--scalars-first] [--faust FAUST] [--faust-sir FAUST_SIR]
                   [--sharc-cc BIN [--exact] [-fwcet-safe] [-fdouble=32|40|64]
                   [-flong-double=32|40] [-S]]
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
    wcet_safe: bool,
    asm: bool,
    /// `-fdouble=N`, `-fdouble64`, `-flong-double=N`: passed to sharc-cc as they are.
    float_model: Vec<String>,
}

impl Cli {
    // TRLC-LINKS: REQ-TC-055, REQ-TC-947
    /// Whether an option asks for the compile, which needs `--sharc-cc`.
    fn compiles(&self) -> bool {
        let float_model = !self.float_model.is_empty();
        [self.exact, self.wcet_safe, self.asm, float_model].contains(&true)
    }
}

/// An option with a value and the setting it fills.
type ValueOpt = (&'static str, fn(&mut Cli, String));

/// The options with a value.
const VALUE_OPTS: &[ValueOpt] = &[
    ("-o", |c, v| c.req.out = v),
    ("--out", |c, v| c.req.out = v),
    ("--faust", |c, v| c.faust = Some(v)),
    ("--faust-sir", |c, v| c.faust_sir = Some(v)),
    ("--sharc-cc", |c, v| c.sharc_cc = Some(v)),
    ("--reserve", |c, v| {
        c.req.reserve = v
            .parse()
            .unwrap_or_else(|_| fail(format!("--reserve {v}: not a number")))
    }),
    ("--reserve-pm", |c, v| {
        c.req.reserve_pm = v
            .parse()
            .unwrap_or_else(|_| fail(format!("--reserve-pm {v}: not a number")))
    }),
];

/// An option without a value and the setting it makes.
type Flag = (&'static str, fn(&mut Cli));

/// The options without a value.
const FLAGS: &[Flag] = &[
    ("--bench", |c| c.req.bench = true),
    ("--scalars-first", |c| c.req.scalars_first = true),
    ("--sir", |c| c.sir = true),
    ("--exact", |c| c.exact = true),
    ("-fwcet-safe", |c| c.wcet_safe = true),
    ("-S", |c| c.asm = true),
];

// TRLC-LINKS: REQ-TC-055
/// One option `a` (its value from `it`); false: not an option.
fn option(cli: &mut Cli, a: &str, it: &mut impl Iterator<Item = String>) -> bool {
    if let Some((_, set)) = FLAGS.iter().find(|(n, _)| *n == a) {
        set(cli);
    } else if let Some((_, set)) = VALUE_OPTS.iter().find(|(n, _)| *n == a) {
        set(
            cli,
            it.next()
                .unwrap_or_else(|| fail(format!("{a} needs a value"))),
        );
    } else if a == "-h" || a == "--help" {
        println!("{USAGE}");
        exit(0)
    } else if is_float_model(a) {
        cli.float_model.push(a.to_string());
    } else {
        return false;
    }
    true
}

// TRLC-LINKS: REQ-TC-1468
/// Whether `a` sets the floating data model of the compile (`-fdouble=N`, `-fdouble64`,
/// `-flong-double=N`; sharc-cc checks the values).
fn is_float_model(a: &str) -> bool {
    a == "-fdouble64"
        || ["-fdouble=", "-flong-double="]
            .iter()
            .any(|p| a.starts_with(p))
}

// TRLC-LINKS: REQ-TC-055
/// The positional arguments NAME and DSP after the options, which `cli` takes.
fn positional(cli: &mut Cli, args: Vec<String>) -> Vec<String> {
    let mut pos = Vec::new();
    let mut it = args.into_iter();
    while let Some(a) = it.next() {
        match (option(cli, &a, &mut it), a.starts_with('-')) {
            (true, _) => {}
            (false, true) => fail(format!("unknown option {a}\n{USAGE}")),
            (false, false) => pos.push(a),
        }
    }
    pos
}

// TRLC-LINKS: REQ-TC-055
fn parse(args: Vec<String>) -> Cli {
    let mut cli = Cli::default();
    let pos = positional(&mut cli, args);
    let [name, dsp] = <[String; 2]>::try_from(pos).unwrap_or_else(|_| fail(USAGE));
    if cli.req.out.is_empty() {
        fail(format!("no -o OUT.c\n{USAGE}"));
    }
    if cli.compiles() && cli.sharc_cc.is_none() {
        fail("--exact, -fwcet-safe, -fdouble=N, -flong-double=N and -S need --sharc-cc");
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

// TRLC-LINKS: REQ-TC-055, REQ-TC-947, REQ-TC-1468
/// Compiles OUT.c with sharc-cc -O2 [-ffast-math] [-fwcet-safe] [-fdouble=N ...] to OUT.o or
/// OUT.s.
fn compile(cli: &Cli, cc: &str) {
    let mut c = Command::new(cc);
    c.arg(if cli.asm { "-S" } else { "-c" }).arg("-O2");
    if !cli.exact {
        c.arg("-ffast-math");
    }
    if cli.wcet_safe {
        c.arg("-fwcet-safe");
    }
    c.args(&cli.float_model);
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
    if sharc_obj::version_asked("sharc-faust") {
        return;
    }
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
