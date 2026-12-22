// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! `sharc-as in.s -o out.o [-mcpu=adsp-2146x|adsp-2156x] [-g] [--visa-long] [--no-loop-check] [--no-f1-loops] [--strict-dag] [-I dir]... [-D name[=value]]...`

use std::path::PathBuf;
use std::process::exit;

const USAGE: &str = "usage: sharc-as in.s -o out.o [-mcpu=adsp-2146x|adsp-2156x] [-g] [--visa-long] [--no-loop-check] [--no-f1-loops] [--strict-dag] [-I dir]... [-D name[=value]]...";

/// The command line.
#[derive(Default)]
struct Cli {
    opts: sharc_as::Options,
    input: Option<String>,
    out: Option<String>,
}

// TRLC-LINKS: REQ-TC-010
/// The value of option `n` (the next argument).
fn need(args: &mut impl Iterator<Item = String>, n: &str) -> String {
    args.next().unwrap_or_else(|| {
        eprintln!("sharc-as: {n} needs an argument");
        exit(2)
    })
}

// TRLC-LINKS: REQ-TC-010
/// `name[=value]` of `-D` (value 1 by default).
fn define(d: &str) -> (String, String) {
    let (n, v) = d.split_once('=').unwrap_or((d, "1"));
    (n.to_string(), v.to_string())
}

// TRLC-LINKS: REQ-TC-010
/// The options without a value (false: `a` is none of them).
fn flag(opts: &mut sharc_as::Options, a: &str) -> bool {
    match a {
        "-g" => opts.debug = true,
        "--visa-long" => opts.visa_long = true,
        "--no-loop-check" => opts.no_loop_check = true,
        "--no-f1-loops" => opts.no_f1_loops = true,
        "--strict-dag" => opts.strict_dag = true,
        _ => return false,
    }
    true
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-091
/// The processor of `-mcpu=` (exit 2 when unknown).
fn cpu(name: &str) -> sharc_isa::target::Cpu {
    sharc_isa::target::Cpu::parse(name).unwrap_or_else(|| {
        eprintln!("sharc-as: unknown processor {name} (adsp-2146x, adsp-2156x)");
        exit(2)
    })
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-091
/// `-mcpu=`, `-Idir`, `-Dname`, an unknown option or the input file.
fn other_arg(cli: &mut Cli, a: String) {
    if let Some(c) = a.strip_prefix("-mcpu=") {
        cli.opts.cpu = cpu(c);
    } else if let Some(d) = a.strip_prefix("-I") {
        cli.opts.include_dirs.push(PathBuf::from(d));
    } else if let Some(d) = a.strip_prefix("-D") {
        cli.opts.defines.push(define(d));
    } else if a.starts_with('-') && a != "-" {
        eprintln!("sharc-as: unknown option {a}");
        exit(2)
    } else {
        cli.input = Some(a);
    }
}

// TRLC-LINKS: REQ-TC-010
/// One argument (false: `--help`, the usage is printed).
fn arg(cli: &mut Cli, a: String, args: &mut impl Iterator<Item = String>) -> bool {
    if flag(&mut cli.opts, &a) {
        return true;
    }
    match a.as_str() {
        "-o" => cli.out = Some(need(args, "-o")),
        "-I" => cli.opts.include_dirs.push(PathBuf::from(need(args, "-I"))),
        "-D" => cli.opts.defines.push(define(&need(args, "-D"))),
        "-h" | "--help" => {
            println!("{USAGE}");
            return false;
        }
        _ => other_arg(cli, a),
    }
    true
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn main() {
    if sharc_obj::version_asked("sharc-as") {
        return;
    }
    let mut args = std::env::args().skip(1);
    let mut cli = Cli::default();
    while let Some(a) = args.next() {
        if !arg(&mut cli, a, &mut args) {
            return;
        }
    }
    let Some(input) = cli.input else {
        eprintln!("sharc-as: no input file");
        exit(2)
    };
    let out = cli.out.unwrap_or_else(|| {
        let p = PathBuf::from(&input);
        p.with_extension("o").display().to_string()
    });
    let (obj, d) = sharc_as::assemble_file(std::path::Path::new(&input), &cli.opts);
    for m in d.warnings.iter().chain(&d.errors) {
        eprintln!("{m}");
    }
    let Some(o) = obj else { exit(1) };
    if let Err(e) = std::fs::write(&out, o.to_bytes()) {
        eprintln!("sharc-as: {out}: {e}");
        exit(1)
    }
}
