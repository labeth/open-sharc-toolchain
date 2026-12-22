// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-EMBED
//! The in-memory calls against the driver's own path over files, their diagnostics and the
//! options they refuse.

use sharc_cc::driver;
use sharc_embed::{
    faust, link, wcet, Diagnostic, FaustOutput, File, Outcome, Severity, Source, Via,
};
use std::path::PathBuf;

const OPTIONS: &[&str] = &["-O2", "-ffast-math", "-fwcet-safe"];

const PROGRAM: &str = "#include \"gain.h\"
#include <math.h>
float x[32];
void block(void) { for (int i = 0; i < 32; i++) x[i] = sinf(x[i]) * GAIN; }
int main(void) { block(); return 0; }
";

fn header(text: &str) -> File {
    File {
        path: "gain.h".into(),
        text: text.into(),
    }
}

/// The object of a C, sir or assembly text that may include `files`.
fn compile((path, text): (&str, &str), files: &[File], args: &[&str]) -> Outcome<Vec<u8>> {
    let file = File {
        path: path.into(),
        text: text.into(),
    };
    let files = files.to_vec();
    sharc_embed::compile(&Source { file, files }, args)
}

/// A directory of the test's own, holding PROGRAM as `main.c` and its header.
fn on_disk(test: &str, header: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(test);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("gain.h"), header).unwrap();
    std::fs::write(dir.join("main.c"), PROGRAM).unwrap();
    dir
}

fn driver_options() -> driver::Opts {
    let args: Vec<String> = OPTIONS.iter().map(ToString::to_string).collect();
    driver::parse_args(&args).unwrap()
}

/// The messages of a call that must fail.
fn errors<T>(r: Outcome<T>) -> Vec<Diagnostic> {
    r.err().expect("the call is refused")
}

// TRLC-LINKS: REQ-TC-1570
#[test]
fn compiles_like_the_command_line() {
    let text = "#define GAIN 0.5f\n";
    let path = on_disk("compiles", text).join("main.c");
    let path = path.to_str().unwrap();
    let filed = driver::input_object(path, &driver_options()).unwrap();
    let (held, _) = compile(("main.c", PROGRAM), &[header(text)], OPTIONS).unwrap();
    assert_eq!(held, filed.to_bytes());
}

// TRLC-LINKS: REQ-TC-1570
#[test]
fn a_header_on_disk_is_not_read() {
    let path = on_disk("not_read", "#define GAIN 0.5f\n").join("main.c");
    let d = errors(compile((path.to_str().unwrap(), PROGRAM), &[], OPTIONS));
    assert_eq!(d[0].message, "'gain.h' file not found");
}

// TRLC-LINKS: REQ-TC-1571
#[test]
fn links_and_bounds_like_the_command_line() {
    let (object, _) = compile(
        ("main.c", PROGRAM),
        &[header("#define GAIN 2.0f\n")],
        OPTIONS,
    )
    .unwrap();
    let parsed = sharc_obj::Object::parse(&object).unwrap();
    let filed = driver::link(vec![("main.o".into(), parsed)], &driver_options()).unwrap();
    let (held, _) = link(&[("main.o", &object)], &[], OPTIONS).unwrap();
    assert_eq!(held.elf, filed.exe.to_bytes());
    assert_eq!(held.map, filed.map);

    let (bound, _) = wcet(&held.elf, "_block", "").unwrap();
    let cycles = bound.cycles.expect("a counted loop has a bound");
    assert!(cycles > 32 && bound.text.contains(&cycles.to_string()));
}

// TRLC-LINKS: REQ-TC-1571
#[test]
fn an_undefined_symbol_or_entry_is_an_error() {
    let (object, _) = compile(
        ("a.c", "int f(void); int main(void) { return f(); }"),
        &[],
        OPTIONS,
    )
    .unwrap();
    let d = errors(link(&[("a.o", &object)], &[], &[]));
    assert!(d[0].message.contains("_f"), "{d:?}");
    assert!(link(&[("a.o", b"no object")], &[], &[]).is_err());
    assert!(wcet(b"no image", "_main", "").is_err());
}

// TRLC-LINKS: REQ-TC-1572
#[test]
fn errors_and_warnings_have_a_place() {
    let d = errors(compile(
        ("a.c", "int f(void) {\n  return x;\n}\n"),
        &[],
        OPTIONS,
    ));
    let expected = Diagnostic {
        severity: Severity::Error,
        file: "a.c".into(),
        line: 2,
        col: 10,
        message: "'x' undeclared".into(),
    };
    assert_eq!(d, [expected]);

    let (_, d) = compile(("a.c", "#warning slow\nint x;\n"), &[], OPTIONS).unwrap();
    assert_eq!((d[0].severity, d[0].line), (Severity::Warning, 1));

    let d = errors(compile(("a.s", ".section .text;\n R0 = R1 +;\n"), &[], &[]));
    assert_eq!((d[0].file.as_str(), d[0].line, d[0].col), ("a.s", 2, 0));

    let d = errors(compile(("a.c", "int x;"), &[], &["--no-such-option"]));
    assert_eq!((d[0].line, d[0].col), (0, 0));
}

// TRLC-LINKS: REQ-TC-1577
#[test]
fn refuses_options_with_files_or_processes() {
    for option in [
        "-o",
        "--whole-program",
        "-fprofile-use=p",
        "-fegraph",
        "-fkernel-cache",
    ] {
        let d = errors(compile(("a.c", "int x;"), &[], &[option]));
        assert!(d[0].message.contains(option), "{option}: {d:?}");
    }
    let d = errors(compile(("a.c", "int x;"), &[], &["other.c"]));
    assert_eq!(d[0].message, "other.c is not an option");
}

// TRLC-LINKS: REQ-TC-055
#[test]
fn faust_output_without_a_licence_header_is_refused() {
    let printed = File {
        path: "a.dsp".into(),
        text: "no module".into(),
    };
    let output = FaustOutput {
        printed,
        name: "a".into(),
        via: Via::Sir,
    };
    assert!(faust(&output).is_err());
}
