// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-LD
//! The memory description interface (IF-TC-MEMORY-DESC): the built-in description that
//! `--print-default-memory` prints, and the errors of invalid lines.

use sharc_ld::memory::{MemoryMap, ADSP21469};
use std::process::Command;

// TRLC-LINKS: REQ-TC-430
/// `sharc-ld --print-default-memory` prints the description a link without `-T` uses, and
/// it parses to the same memory map.
#[test]
fn print_default_memory_is_the_built_in_description() {
    let out = Command::new(env!("CARGO_BIN_EXE_sharc-ld"))
        .arg("--print-default-memory")
        .output()
        .expect("sharc-ld runs");
    assert!(out.status.success());
    let text = String::from_utf8(out.stdout).expect("utf-8");
    assert_eq!(text, ADSP21469);
    assert_eq!(MemoryMap::parse(&text), MemoryMap::parse(ADSP21469));
}

// TRLC-LINKS: REQ-TC-431
/// An unknown statement is rejected with its line number and the statement's name.
#[test]
fn unknown_statement_reports_its_line() {
    let text = "# comment\nmemory B0 internal base 0x80000 normal 0x92000 .. 0x9DFFF\nsection X\n";
    let e = MemoryMap::parse(text).expect_err("unknown statement");
    assert_eq!(e.line, 3);
    assert!(e.msg.contains("unknown statement 'section'"), "{}", e.msg);
}

// TRLC-LINKS: REQ-TC-431
/// A region of an undeclared memory is rejected with its line number.
#[test]
fn region_of_unknown_memory_reports_its_line() {
    let text = "memory B0 internal base 0x80000 normal 0x92000 .. 0x9DFFF\n\nregion R B9 nw32 0x92000 .. 0x92FFF\n";
    let e = MemoryMap::parse(text).expect_err("unknown memory");
    assert_eq!(e.line, 3);
    assert!(!e.msg.is_empty());
}

// TRLC-LINKS: REQ-TC-431
/// `sharc-ld -T` with an invalid description exits with status 1, writes no executable and
/// names the line.
#[test]
fn invalid_description_stops_the_link() {
    let dir = std::env::temp_dir().join(format!("sharc-ld-memdesc-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let mem = dir.join("bad.mem");
    let exe = dir.join("out.elf");
    std::fs::write(&mem, "entry\n").expect("write");
    let out = Command::new(env!("CARGO_BIN_EXE_sharc-ld"))
        .arg("-T")
        .arg(&mem)
        .arg("-o")
        .arg(&exe)
        .output()
        .expect("sharc-ld runs");
    assert_eq!(out.status.code(), Some(1));
    assert!(!exe.exists());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("memory file line 1"), "{err}");
    std::fs::remove_dir_all(&dir).ok();
}
