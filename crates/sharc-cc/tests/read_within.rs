// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `--read-within=DIR` (cfront::reads): a source from somebody else reads its own folder and the
//! named ones, by whatever way it names a file. Every way is tried twice: without the option it
//! reaches the file outside, so that the case shows something, and with it it does not.
#![cfg(unix)]

use sharc_cc::driver::{input_object, parse_args, to_asm, Opts};
use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};

/// What the file outside defines; it must not reach a message either.
const SECRET: &str = "4711";

/// A folder `own` for the source and one beside it, `other`, with the files to keep.
struct Place(PathBuf);

impl Place {
    // TRLC-LINKS: REQ-TC-1640
    fn new(name: &str) -> Place {
        let id = format!("sharc-cc-within-{name}-{}", std::process::id());
        let root = std::env::temp_dir().join(id);
        // (left there when an earlier run was stopped)
        let _ = fs::remove_dir_all(&root);
        for d in ["own/sub", "other"] {
            fs::create_dir_all(root.join(d)).unwrap();
        }
        let p = Place(root.canonicalize().unwrap());
        p.write("other/secret.h", &format!("#define SECRET {SECRET}\n"));
        p.write(
            "other/secret.c",
            &format!("int f(void) {{ return {SECRET}; }}\n"),
        );
        p.write("own/mine.h", "#define SECRET 12\n");
        p
    }

    // TRLC-LINKS: REQ-TC-1640
    fn write(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }

    // TRLC-LINKS: REQ-TC-1640
    fn path(&self, name: &str) -> String {
        self.0.join(name).display().to_string()
    }

    // TRLC-LINKS: REQ-TC-1640
    /// Options that let only the folders `dirs` be read.
    fn within(&self, dirs: &[&str]) -> Opts {
        let of = |d: &&str| format!("--read-within={}", self.path(d));
        parse_args(&dirs.iter().map(of).collect::<Vec<_>>()).unwrap()
    }

    // TRLC-LINKS: REQ-TC-1640
    /// Compiles own/a.c with the text `src`.
    fn build(&self, src: &str, o: &Opts) -> Result<(), String> {
        self.write("own/a.c", src);
        input_object(&self.path("own/a.c"), o).map(drop)
    }
}

impl Drop for Place {
    // TRLC-LINKS: REQ-TC-1640
    fn drop(&mut self) {
        // (what is left in the temporary directory does no harm)
        let _ = fs::remove_dir_all(&self.0);
    }
}

// TRLC-LINKS: REQ-TC-1640
/// A C source that includes `file`, and one whose `asm` does, in both of the assembler's forms (the
/// comment hides the `;` that the compiler puts at the end of each line).
fn includes(file: &str) -> [String; 3] {
    let asm = |line: &str| format!("void f(void) {{ asm(\"\\n{line}\\nR0 = SECRET;\"); }}\n");
    [
        format!("#include \"{file}\"\nint f(void) {{ return SECRET; }}\n"),
        asm(&format!("#include \\\"{file}\\\" //")),
        asm(&format!(".include \\\"{file}\\\";")),
    ]
}

// TRLC-LINKS: REQ-TC-1640
/// Files outside, named by an absolute path, by `..` and through links to a file and a folder.
#[test]
fn a_source_does_not_read_outside() {
    let p = Place::new("outside");
    symlink(p.path("other/secret.h"), p.path("own/file.h")).unwrap();
    symlink(p.path("other"), p.path("own/folder")).unwrap();
    let names = [
        &p.path("other/secret.h"),
        &p.path("own/../other/secret.h"),
        "../other/secret.h",
        "sub/../../other/secret.h",
        "file.h",
        "folder/secret.h",
    ];
    let limited = p.within(&["own"]);
    for src in names.iter().flat_map(|n| includes(n)) {
        let free = p.build(&src, &Opts::default());
        assert_eq!(free, Ok(()), "does not reach the file at all:\n{src}");
        let e = p.build(&src, &limited).expect_err(&src);
        assert!(!e.contains(SECRET), "{e}");
    }
}

// TRLC-LINKS: REQ-TC-1640
/// A file outside and one that does not exist give the same message.
#[test]
fn a_message_does_not_tell_what_exists() {
    let p = Place::new("message");
    let limited = p.within(&["own"]);
    let there = includes("../other/secret.h");
    for (a, b) in there.iter().zip(includes("../other/absent.h")) {
        let e = p.build(a, &limited).expect_err(a);
        let none = p.build(&b, &limited).expect_err(&b);
        assert_eq!(e.replace("secret", "absent"), none);
    }
}

// TRLC-LINKS: REQ-TC-1640
/// The source's own folder, a second one that is named, and the compiler's headers are read.
#[test]
fn what_is_allowed_is_read() {
    let p = Place::new("allowed");
    symlink(p.path("own/mine.h"), p.path("own/sub/link.h")).unwrap();
    for src in ["mine.h", "sub/../mine.h", "sub/link.h"]
        .map(includes)
        .concat()
    {
        assert_eq!(p.build(&src, &p.within(&["own"])), Ok(()), "{src}");
    }
    let both = p.within(&["own", "other"]);
    for src in includes("../other/secret.h") {
        assert_eq!(p.build(&src, &both), Ok(()), "{src}");
    }
    let header = "#include <math.h>\nfloat f(float x) { return sinf(x); }\n";
    assert_eq!(p.build(header, &p.within(&["own"])), Ok(()));
}

// TRLC-LINKS: REQ-TC-1640
/// Inputs, links to a device and the clocking profile beside a source are held to it too.
#[test]
fn inputs_are_held_to_it() {
    let p = Place::new("inputs");
    symlink(p.path("other/secret.c"), p.path("own/link.c")).unwrap();
    symlink("/dev/zero", p.path("own/zero.h")).unwrap();
    let limited = p.within(&["own"]);
    for f in ["own/link.c", "other/secret.c", "own/zero.h"] {
        let e = input_object(&p.path(f), &limited).map(drop).unwrap_err();
        assert!(
            e.contains("not found in the folders of --read-within"),
            "{e}"
        );
    }
    p.write("own/b.c", "int f(void) { return 1; }\n");
    p.write("other/b.c.clockprof", "no profile\n");
    symlink(p.path("other/b.c.clockprof"), p.path("own/b.c.clockprof")).unwrap();
    let b = p.path("own/b.c");
    let free = input_object(&b, &Opts::default()).map(drop);
    assert!(
        free.is_err(),
        "the profile beside the source is not read at all"
    );
    assert_eq!(input_object(&b, &limited).map(drop), Ok(()));
}

// TRLC-LINKS: REQ-TC-1640
/// A folder that does not exist is an error of the command, never a limit that is not there.
#[test]
fn an_absent_folder_is_refused() {
    let gone = "--read-within=/nonexistent/folder";
    let e = parse_args(&[gone.to_string()]).map(drop).unwrap_err();
    assert!(e.contains("/nonexistent/folder"), "{e}");
}

// TRLC-LINKS: REQ-TC-1640
/// Callers that compile a text without a file of its own are held to it as well.
#[test]
fn a_text_from_memory_is_held_to_it() {
    let p = Place::new("text");
    let [src, ..] = includes(&p.path("other/secret.h"));
    assert!(Path::new(&p.path("other/secret.h")).is_file());
    assert!(to_asm(&src, "t.c", &Opts::default()).is_ok());
    assert!(to_asm(&src, "t.c", &p.within(&["own"])).is_err());
}
