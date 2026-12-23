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
double twice(double v) { return 2 * v; }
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

fn driver_options(options: &[&str]) -> driver::Opts {
    let args: Vec<String> = options.iter().map(ToString::to_string).collect();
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
    for options in [OPTIONS, &["-Os", "-fdouble=40"]] {
        let filed = driver::input_object(path, &driver_options(options)).unwrap();
        let (held, _) = compile(("main.c", PROGRAM), &[header(text)], options).unwrap();
        assert_eq!(held, filed.to_bytes(), "{options:?}");
        assert_ne!(filed.flags, 0, "the interface has a double");
    }
}

// TRLC-LINKS: REQ-TC-1570
#[test]
fn a_header_on_disk_is_not_read() {
    let path = on_disk("not_read", "#define GAIN 0.5f\n").join("main.c");
    let d = errors(compile((path.to_str().unwrap(), PROGRAM), &[], OPTIONS));
    assert_eq!(d[0].message, "'gain.h' file not found");
}

// TRLC-LINKS: REQ-TC-1570
#[test]
fn an_assembly_source_includes_held_files() {
    let program = ".section .text;\n#include \"gain.h\"\n R0 = GAIN;\n";
    let held = |gain: &str| compile(("a.s", program), &[header(gain)], &[]).unwrap().0;
    let plain = compile(("a.s", ".section .text;\n R0 = 7;\n"), &[], &[]).unwrap();
    assert_eq!(held("#define GAIN 7\n"), plain.0);
    assert_ne!(held("#define GAIN 8\n"), plain.0);
}

// TRLC-LINKS: REQ-TC-1571, REQ-TC-1572
#[test]
fn a_held_memory_description_is_used_and_its_warning_told() {
    let (object, _) = compile(("a.c", "int main(void) { return 0; }"), &[], OPTIONS).unwrap();
    let objects: &[(&str, &[u8])] = &[("a.o", &object)];
    let text = include_str!("../../sharc-ld/mem/adsp21469.mem");
    let memory = |text: String| File {
        path: "my.mem".into(),
        text,
    };
    let args = ["-T", "my.mem"];
    let (same, said) = link(objects, &[memory(text.into())], &args).unwrap();
    assert_eq!(same.elf, link(objects, &[], &[]).unwrap().0.elf);
    assert_eq!(said, []);

    let other = memory(text.replace("entry _start", "entry nowhere"));
    let (_, said) = link(objects, &[other], &args).unwrap();
    assert_eq!(said[0].severity, Severity::Warning);
    assert!(said[0].message.contains("nowhere undefined"), "{said:?}");

    let d = errors(link(objects, &[], &args));
    assert_eq!(d[0].message, "my.mem: not found");
}

// TRLC-LINKS: REQ-TC-1571
#[test]
fn an_annotation_bounds_an_open_loop() {
    let wait =
        "int n; void wait(void) { while (n) n = n >> 1; } int main(void) { wait(); return 0; }";
    let (object, _) = compile(("a.c", wait), &[], OPTIONS).unwrap();
    let (image, _) = link(&[("a.o", &object)], &[], &[]).unwrap();
    let cycles = |annotations: &str| wcet(&image.elf, "_wait", annotations).unwrap().0.cycles;
    assert_eq!(cycles(""), None);
    let (some, more) = (cycles("loop _wait#1 = 10"), cycles("loop _wait#1 = 20"));
    assert!(some.is_some() && some < more, "{some:?} {more:?}");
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
    let filed = driver::link(vec![("main.o".into(), parsed)], &driver_options(OPTIONS)).unwrap();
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
    let d = errors(link(&[("a.o", &object), ("b.o", b"no object")], &[], &[]));
    assert_eq!(d[0].severity, Severity::Error);
    let told = format!("{}: {}", d[0].file, d[0].message);
    assert!(told.contains("b.o: ") && !told.contains("a.o"), "{d:?}");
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

    let text = ".section .text;\n LCNTR = 4, DO last UNTIL LCE;\n R1 = R2;\n R1 = R2;\n R1 = R2;\n PCSTK = R0;\n R1 = R2;\n R1 = R2;\n R1 = R2;\nlast: R1 = R2;\n";
    let (_, d) = compile(("a.s", text), &[], &[]).unwrap();
    assert_eq!(d[0].severity, Severity::Warning, "{d:?}");

    let d = errors(compile(("a.c", "int x;"), &[], &["--no-such-option"]));
    assert_eq!((d[0].line, d[0].col), (0, 0));
}

// TRLC-LINKS: REQ-TC-1577
#[test]
fn refuses_options_with_files_or_processes() {
    for option in [
        "-o",
        "-S",
        "-c",
        "--emit-sir",
        "-Map",
        "--units",
        "--whole-program",
        "-fwhole-program",
        "-fprofile-use=p",
        "-fclock-profile-generate",
        "-fegraph",
        "-fkernel-cache=k",
        "-fvalidate",
        "-fproven-peep",
    ] {
        let d = errors(compile(("a.c", "int x;"), &[], &[option]));
        assert!(d[0].message.contains(option), "{option}: {d:?}");
    }
    let d = errors(compile(("a.c", "int x;"), &[], &["other.c"]));
    assert_eq!(d[0].message, "other.c is not an option");
}

/// What the SIR backend prints of a program that uses a library function under `licence`.
fn printed(licence: &str) -> FaustOutput {
    let sir = include_str!("../../sharc-bench/tests/data/faust_sir/hold.sir");
    let own = "; faust-sir declare(\"mylib.lib/fold:license\", ";
    FaustOutput {
        printed: File {
            path: "hold.dsp".into(),
            text: format!("{own}\"{licence}\")\n{sir}"),
        },
        name: "hold".into(),
        via: Via::Sir,
    }
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-1572
#[test]
fn a_library_function_under_a_refused_licence_is_an_error_that_names_it() {
    let (module, said) = faust(&printed("MIT-style STK-4.3 license")).unwrap();
    assert!(module.header.contains("mylib.lib/fold:license: MIT-style"));
    assert_eq!(said, []);
    for licence in ["GPLv3", "AGPL-3.0", ""] {
        let gate = "licence not allowed (docs/faust.md, Licences)";
        let expected = Diagnostic {
            severity: Severity::Error,
            file: String::new(),
            line: 0,
            col: 0,
            message: format!("{gate}: mylib.lib/fold:license: {licence}")
                .trim_end()
                .into(),
        };
        assert_eq!(errors(faust(&printed(licence))), [expected]);
    }
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-1572
#[test]
fn faust_output_without_a_module_is_an_error() {
    let mut output = printed("GPLv3");
    output.printed.text = "no module".into();
    let d = errors(faust(&output));
    assert_eq!(d[0].severity, Severity::Error);
    assert_eq!(d[0].message, "no faust-sir class line in the SIR output");
}
