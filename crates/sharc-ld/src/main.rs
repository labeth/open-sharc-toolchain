// ENGMODEL-OWNER-UNIT: FU-TC-LD
//! `sharc-ld [-T mem-file] [-o out.elf] [-Map out.map] [-e entry] inputs...`
//!
//! Without `-T` the built-in ADSP-21469 description (`mem/adsp21469.mem`) is used.

use sharc_ld::{link, memory::MemoryMap, Input, Options};
use std::process::exit;

/// The command line: memory file, output and map paths, options and input files.
struct Args {
    mem_file: Option<String>,
    out: String,
    map: Option<String>,
    opts: Options,
    files: Vec<String>,
}

// ENGMODEL-LINKS: IF-TC-CLI, DO-TC-EXECUTABLE, DO-TC-LINK-MAP
// TRLC-LINKS: REQ-TC-020, REQ-TC-021, REQ-TC-370
fn main() {
    if sharc_obj::version_asked("sharc-ld") {
        return;
    }
    let Some(a) = parse_args(std::env::args().skip(1)) else {
        return;
    };
    let mem = memory_map(a.mem_file.as_deref());
    let inputs: Vec<Input> = a.files.iter().map(|f| read_input(f)).collect();
    if inputs.is_empty() {
        fail("no input files".into());
    }
    let o = link(&inputs, &mem, &a.opts).unwrap_or_else(|e| fail(e.to_string()));
    for w in &o.warnings {
        eprintln!("sharc-ld: warning: {w}");
    }
    let out = &a.out;
    std::fs::write(out, o.exe.to_bytes()).unwrap_or_else(|e| fail(format!("{out}: {e}")));
    if let Some(m) = a.map {
        std::fs::write(&m, o.map).unwrap_or_else(|e| fail(format!("{m}: {e}")));
    }
}

// ENGMODEL-LINKS: IF-TC-CLI
// TRLC-LINKS: REQ-TC-020
/// The arguments; None when an option (`--help`, `--print-default-memory`) has done the work.
fn parse_args(mut args: impl Iterator<Item = String>) -> Option<Args> {
    let mut a = Args {
        mem_file: None,
        out: "a.elf".to_string(),
        map: None,
        opts: Options::default(),
        files: Vec::new(),
    };
    while let Some(arg) = args.next() {
        match value_option(&arg) {
            Some((n, set)) => {
                let v = args.next().unwrap_or_else(|| {
                    eprintln!("sharc-ld: {n} needs an argument");
                    exit(2)
                });
                set(&mut a, v);
            }
            None => other_arg(&mut a, arg)?,
        }
    }
    Some(a)
}

/// Sets an option's value in the arguments.
type Setter = fn(&mut Args, String);

// ENGMODEL-LINKS: IF-TC-CLI
// TRLC-LINKS: REQ-TC-020
/// An option that takes a value: its name in diagnostics and where the value goes.
fn value_option(arg: &str) -> Option<(&'static str, Setter)> {
    let opt: (&str, Setter) = match arg {
        "-T" => ("-T", |a, v| a.mem_file = Some(v)),
        "-o" => ("-o", |a, v| a.out = v),
        "-Map" | "--map" => ("-Map", |a, v| a.map = Some(v)),
        "-e" | "--entry" => ("-e", |a, v| a.opts.entry = Some(v)),
        _ => return None,
    };
    Some(opt)
}

// ENGMODEL-LINKS: IF-TC-CLI, IF-TC-MEMORY-DESC
// TRLC-LINKS: REQ-TC-020, REQ-TC-430
/// An argument without a value: an input file, or an option that does the work (None).
fn other_arg(a: &mut Args, arg: String) -> Option<()> {
    match arg.as_str() {
        "--print-default-memory" => {
            print!("{}", sharc_ld::memory::ADSP21469);
            None
        }
        "-h" | "--help" => {
            println!("usage: sharc-ld [-T mem-file] [-o out.elf] [-Map out.map] [-e entry] [--print-default-memory] inputs...");
            None
        }
        _ if arg.starts_with('-') => {
            eprintln!("sharc-ld: unknown option {arg}");
            exit(2)
        }
        _ => {
            a.files.push(arg);
            Some(())
        }
    }
}

// TRLC-LINKS: REQ-TC-021
/// Reports an error and exits with status 1.
fn fail(m: String) -> ! {
    eprintln!("sharc-ld: {m}");
    exit(1)
}

// ENGMODEL-LINKS: DO-TC-MEMORY-MAP
// TRLC-LINKS: REQ-TC-020, REQ-TC-431
/// The memory file `-T` names, else the built-in ADSP-21469 description.
fn memory_map(mem_file: Option<&str>) -> MemoryMap {
    let text = match mem_file {
        Some(f) => std::fs::read_to_string(f).unwrap_or_else(|e| fail(format!("{f}: {e}"))),
        None => sharc_ld::memory::ADSP21469.to_string(),
    };
    MemoryMap::parse(&text).unwrap_or_else(|e| fail(e.to_string()))
}

// ENGMODEL-LINKS: IF-TC-ELF
// TRLC-LINKS: REQ-TC-013
/// One input object file.
fn read_input(f: &str) -> Input {
    let b = std::fs::read(f).unwrap_or_else(|e| fail(format!("{f}: {e}")));
    let obj = sharc_obj::Object::parse(&b).unwrap_or_else(|e| fail(format!("{f}: {e}")));
    Input {
        name: f.to_string(),
        obj,
    }
}
