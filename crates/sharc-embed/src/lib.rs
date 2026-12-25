// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-EMBED
//! The toolchain in memory (docs/wasm.md): sources and headers in, objects, linked images,
//! WCET bounds and diagnostics out. No files are read or written and no process is started,
//! so the same calls work in a program and in a web page (wasm32-unknown-unknown).
//!
//! The output of a call is the bytes the command-line tools write with the same options:
//! [`compile`] is `sharc-cc -c`, [`link`] is `sharc-cc -o x.elf` of objects, [`wcet`] is
//! `sharc-wcet --entry`, [`faust`] is what `sharc-build` does with a `.dsp` input after Faust
//! has run.
//!
//! On WebAssembly [`compile`] needs `-fwcet-safe` or `-Os`: without them the compiler may bind
//! a loop to a searched kernel, and that search needs a SAT solver that is not built there.

use sharc_cc::driver::{self, Files, Opts, Reads};
use std::path::PathBuf;

#[cfg(feature = "exports")]
pub mod exports;

/// A text held in memory under the path a program names it by.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct File {
    /// Its path. `#include "NAME"` finds NAME in the directory of the including file's path, then
    /// `DIR/NAME` with `-I DIR`.
    pub path: String,
    pub text: String,
}

/// A source to compile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Source {
    /// Its text and the path messages name it by; the extension (`.c`, `.sir`, `.s`) says what
    /// it is.
    pub file: File,
    /// What `#include` and `-T` may read, besides the built-in headers.
    pub files: Vec<File>,
}

/// What Faust printed for a program with `-single -cn NAME` and the backend of `via`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FaustOutput {
    /// The program under the name messages show, and the text Faust printed for it.
    pub printed: File,
    /// The NAME of its type and functions.
    pub name: String,
    pub via: Via,
}

/// How bad a [`Diagnostic`] is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

impl Severity {
    // TRLC-LINKS: REQ-TC-1572
    pub fn name(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note => "note",
        }
    }
}

/// One message of a tool.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub severity: Severity,
    /// The file it is about; empty when the message names none.
    pub file: String,
    /// The line and column, from 1; 0: not known.
    pub line: u32,
    pub col: u32,
    pub message: String,
}

/// A result with the warnings on the way to it, or what stopped it.
pub type Outcome<T> = Result<(T, Vec<Diagnostic>), Vec<Diagnostic>>;

/// A linked image.
#[derive(Clone, Debug)]
pub struct Linked {
    /// The executable (ELF32).
    pub elf: Vec<u8>,
    /// The linker's map text.
    pub map: String,
}

/// What [`wcet`] proves of one entry.
#[derive(Clone, Debug)]
pub struct Bound {
    /// The bound in core cycles; `None`: a loop or call has none (`text` says which).
    pub cycles: Option<u64>,
    /// The report `sharc-wcet` prints.
    pub text: String,
}

pub use sharc_faust::module::{Module as FaustModule, Via};

// TRLC-LINKS: REQ-TC-1572
/// Splits `FILE:LINE:COL: ` or `FILE:LINE: ` off a message.
fn place(line: &str) -> Option<(&str, u32, u32, &str)> {
    let at = line.find(": ")?;
    let (head, rest) = (&line[..at], &line[at + 2..]);
    let (front, last) = head.rsplit_once(':')?;
    let last = last.parse().ok()?;
    match front.rsplit_once(':').map(|(f, l)| (f, l.parse())) {
        Some((file, Ok(l))) => Some((file, l, last, rest)),
        _ => Some((front, last, 0, rest)),
    }
}

// TRLC-LINKS: REQ-TC-1572
/// The diagnostic of one printed line; `default` is the severity of a line that names none.
fn diagnostic(line: &str, default: Severity) -> Diagnostic {
    let (file, l, col, rest) = place(line).unwrap_or(("", 0, 0, line));
    let mut d = Diagnostic {
        severity: default,
        file: file.to_string(),
        line: l,
        col,
        message: rest.to_string(),
    };
    for s in [Severity::Error, Severity::Warning, Severity::Note] {
        if let Some(m) = rest
            .strip_prefix(s.name())
            .and_then(|r| r.strip_prefix(": "))
        {
            d.severity = s;
            d.message = m.to_string();
        }
    }
    d
}

// TRLC-LINKS: REQ-TC-1572
/// The diagnostics of a printed text, one per line.
fn diagnostics(text: &str, default: Severity) -> Vec<Diagnostic> {
    let lines = text.lines().filter(|l| !l.trim().is_empty());
    lines.map(|l| diagnostic(l, default)).collect()
}

// TRLC-LINKS: REQ-TC-1572
fn refuse<T>(m: impl Into<String>) -> Outcome<T> {
    Err(vec![Diagnostic {
        severity: Severity::Error,
        file: String::new(),
        line: 0,
        col: 0,
        message: m.into(),
    }])
}

/// Options that name files, processes or outputs, which a call in memory has none of, and
/// the hooks that need a solver. One that ends with `-` or `=` stands for all that begin so.
const REFUSED: &[&str] = &[
    "-o",
    "-S",
    "-c",
    "--emit-sir",
    "-Map",
    "--units",
    "--whole-program",
    "-fwhole-program",
    "-fprofile-",
    "-fclock-profile-",
    "-fkernel-cache=",
    "-fegraph",
    "-fvalidate",
    "-fproven-peep",
];

// TRLC-LINKS: REQ-TC-1570, REQ-TC-1577
/// The options of a call, reading only `files`.
fn options(args: &[&str], files: &[File]) -> Result<Opts, String> {
    if let Some(a) = args.iter().find(|a| {
        REFUSED
            .iter()
            .any(|r| *a == r || (r.ends_with(['-', '=']) && a.starts_with(r)))
    }) {
        return Err(format!("option {a} is not for a compile in memory"));
    }
    let args: Vec<String> = args.iter().map(ToString::to_string).collect();
    let mut o = driver::parse_args(&args)?;
    if let Some(i) = o.inputs.first() {
        return Err(format!("{i} is not an option"));
    }
    let held = files
        .iter()
        .map(|f| (PathBuf::from(&f.path), f.text.clone()));
    o.reads = Reads::Held(Files::new(held.collect()));
    Ok(o)
}

// TRLC-LINKS: REQ-TC-1572
/// Runs a step of the driver and gives its messages as diagnostics.
fn heard<T>(f: impl FnOnce() -> Result<T, String>) -> Outcome<T> {
    let (r, said) = driver::hearing(f);
    let mut notes: Vec<Diagnostic> = said
        .iter()
        .flat_map(|w| diagnostics(w, Severity::Warning))
        .collect();
    match r {
        Ok(v) => Ok((v, notes)),
        Err(e) => {
            notes.extend(diagnostics(&e, Severity::Error));
            Err(notes)
        }
    }
}

// TRLC-LINKS: REQ-TC-055
/// The module sharc-cc compiles and the header a program includes for a Faust program, behind
/// the licence gate of docs/faust.md.
pub fn faust(o: &FaustOutput) -> Outcome<FaustModule> {
    let req = sharc_faust::gen::Request {
        name: o.name.clone(),
        dsp: o.printed.path.clone(),
        ..Default::default()
    };
    match sharc_faust::module::from_output(&req, o.via, &o.printed.text) {
        Ok(m) => Ok((m, Vec::new())),
        Err(e) => Err(diagnostics(&e.0, Severity::Error)),
    }
}

// TRLC-LINKS: REQ-TC-1573
/// Whether a compile with these options may bind a loop to a searched kernel, which needs the
/// SAT solver.
fn may_search(o: &Opts) -> bool {
    !(o.wcet_safe || o.opt_size)
}

// TRLC-LINKS: REQ-TC-1570, REQ-TC-1573
// ENGMODEL-LINKS: IF-TC-EMBED, FLOW-TC-EMBED
/// `sharc-cc -c`: the object of `source` with command-line options `args`.
pub fn compile(source: &Source, args: &[&str]) -> Outcome<Vec<u8>> {
    let (path, text) = (&*source.file.path, &*source.file.text);
    let o = match options(args, &source.files) {
        Ok(o) => o,
        Err(e) => return refuse(e),
    };
    let asm = path.ends_with(".s") || path.ends_with(".asm");
    if cfg!(target_family = "wasm") && !asm && may_search(&o) {
        return refuse("the compiler in WebAssembly needs -fwcet-safe or -Os");
    }
    heard(|| {
        if asm {
            return Ok(driver::assemble(text, path, &o)?.to_bytes());
        }
        let (asm, abi) = driver::to_asm_abi(text, path, &o)?;
        let mut obj = driver::assemble(&asm, path, &o)?;
        driver::mark_float_abi(&mut obj, abi);
        Ok(obj.to_bytes())
    })
}

// TRLC-LINKS: REQ-TC-1571
// ENGMODEL-LINKS: IF-TC-EMBED, FLOW-TC-EMBED
/// `sharc-cc -o x.elf`: links objects (name and bytes) with the run-time library, or without
/// it (`-nostdlib`); `-T FILE` takes the memory description from `files`.
pub fn link(objects: &[(&str, &[u8])], files: &[File], args: &[&str]) -> Outcome<Linked> {
    let o = match options(args, files) {
        Ok(o) => o,
        Err(e) => return refuse(e),
    };
    let done = heard(|| {
        let mut objs = Vec::new();
        for (name, bytes) in objects {
            let obj = sharc_obj::Object::parse(bytes).map_err(|e| format!("{name}: {e:?}"))?;
            objs.push(((*name).to_string(), obj));
        }
        driver::link(objs, &o)
    });
    done.map(|(out, mut notes)| {
        let warnings = out.warnings.iter();
        notes.extend(warnings.flat_map(|w| diagnostics(w, Severity::Warning)));
        let linked = Linked {
            elf: out.exe.to_bytes(),
            map: out.map,
        };
        (linked, notes)
    })
}

// TRLC-LINKS: REQ-TC-1571
// ENGMODEL-LINKS: IF-TC-EMBED, FLOW-TC-EMBED
/// `sharc-wcet ELF --entry ENTRY --annot ...`: the bound of one call of `entry` in a linked
/// image, with the text of the annotation files.
pub fn wcet(elf: &[u8], entry: &str, annotations: &str) -> Outcome<Bound> {
    heard(|| {
        let im = sharc_wcet::image::Image::from_elf(elf)?;
        let ann = sharc_wcet::annot::Annotations::parse(annotations, &im)?;
        let r = sharc_wcet::analyze((&im, &ann), entry, &sharc_wcet::Config::default())?;
        Ok(Bound {
            cycles: r.wcet,
            text: r.text(&im),
        })
    })
}

#[cfg(test)]
mod tests {
    use super::{diagnostics, may_search, options, Severity};

    // TRLC-LINKS: REQ-TC-1573
    #[test]
    fn only_a_bounded_compile_needs_no_search() {
        let search = |args: &[&str]| may_search(&options(args, &[]).unwrap());
        assert!(search(&[]) && search(&["-O2", "-ffast-math"]));
        assert!(!search(&["-O2", "-fwcet-safe"]) && !search(&["-Os"]));
    }

    // TRLC-LINKS: REQ-TC-1572
    #[test]
    fn each_line_of_a_message_has_its_own_severity() {
        let text =
            "a.c:3:5: error: two of f\na.c:1:4: note: the first\n\nb.s:7: warning: slow\nmore\n";
        let d = diagnostics(text, Severity::Warning);
        let got: Vec<_> = d
            .iter()
            .map(|d| (d.severity, d.line, &*d.message))
            .collect();
        let expected = [
            (Severity::Error, 3, "two of f"),
            (Severity::Note, 1, "the first"),
            (Severity::Warning, 7, "slow"),
            (Severity::Warning, 0, "more"),
        ];
        assert_eq!(got, expected);
        assert_eq!(
            diagnostics("more", Severity::Error)[0].severity,
            Severity::Error
        );
    }
}
