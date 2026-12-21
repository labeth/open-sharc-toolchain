// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Command-line driver for manual testing:
//! `cfront [-E] [-Idir] [-Dname[=v]] [-Uname] [--double64|--double40] [--dump] file.c`.

use cfront::{parse, preprocess_to_string, Diag, Options};

/// The parsed command line.
#[derive(Default)]
struct Args {
    opts: Options,
    file: Option<String>,
    preprocess: bool,
    dump: bool,
}

impl Args {
    /// Applies one argument (the last non-option argument is the file).
    fn apply(&mut self, a: String) {
        match a.as_str() {
            "-E" => self.preprocess = true,
            "--dump" => self.dump = true,
            "--double64" => self.opts.double = cfront::FloatFormat::F64,
            "--double40" => self.opts.double = cfront::FloatFormat::F40,
            _ => self.apply_prefixed(a),
        }
    }

    /// Applies a `-I`, `-D` or `-U` option, or takes `a` as the file.
    fn apply_prefixed(&mut self, a: String) {
        if let Some(d) = a.strip_prefix("-I") {
            self.opts.include_dirs.push(d.into());
        } else if let Some(d) = a.strip_prefix("-D") {
            let def = match d.split_once('=') {
                Some((n, v)) => (n.into(), Some(v.into())),
                None => (d.into(), None),
            };
            self.opts.defines.push(def);
        } else if let Some(u) = a.strip_prefix("-U") {
            self.opts.undefines.push(u.into());
        } else {
            self.file = Some(a);
        }
    }
}

/// Prints the diagnostics and exits with status 1.
fn fail(d: &[Diag]) -> ! {
    d.iter().for_each(|d| eprintln!("{d}"));
    std::process::exit(1);
}

/// Prints the functions and globals of a parsed translation unit.
fn dump(tu: &cfront::ast::TranslationUnit) {
    for f in &tu.functions {
        println!("{:#?}", f);
    }
    for g in &tu.globals {
        let s = tu.sym(*g);
        println!("global {} : {:?} = {:?}", s.name, s.ty.kind, s.init);
    }
}

/// Reads the source file, exiting with status 2 when it cannot.
fn read_source(file: &str) -> String {
    std::fs::read_to_string(file).unwrap_or_else(|err| {
        eprintln!("{file}: {err}");
        std::process::exit(2);
    })
}

/// `-E`: prints the preprocessed source.
fn run_preprocess(src: &str, file: &str, opts: &Options) {
    match preprocess_to_string(src, file, opts) {
        Ok(s) => print!("{s}"),
        Err(d) => fail(&d),
    }
}

/// Parses, prints the warnings and, with `--dump`, the translation unit.
fn run_parse(src: &str, file: &str, args: &Args) {
    match parse(src, file, &args.opts) {
        Ok(tu) => {
            tu.warnings.iter().for_each(|d| eprintln!("{d}"));
            if args.dump {
                dump(&tu);
            }
        }
        Err(d) => fail(&d),
    }
}

fn main() {
    let mut args = Args::default();
    std::env::args().skip(1).for_each(|a| args.apply(a));
    let Some(file) = args.file.take() else {
        eprintln!(
            "usage: cfront [-E] [-Idir] [-Dn[=v]] [-Un] [--double64|--double40] [--dump] file.c"
        );
        std::process::exit(2);
    };
    let src = read_source(&file);
    if args.preprocess {
        run_preprocess(&src, &file, &args.opts);
    } else {
        run_parse(&src, &file, &args);
    }
}
