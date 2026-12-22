// ENGMODEL-OWNER-UNIT: FU-TC-LDR
//! sharc-romldr build IN.elf -o OUT.ldr [--bcode N]
//! sharc-romldr walk  IN.ldr
//!
//! ADSP-2156x (SHARC+) boot ROM streams (sharc_ldr::rom, HWR ch. 40): `build` makes one from
//! an executable linked with `-mcpu=adsp-2156x`; `walk` checks one and lists its blocks.
//! Stream files are the bytes in boot order.

use sharc_ldr::rom;
use std::process::exit;

// TRLC-LINKS: REQ-TC-093
fn fail(m: impl std::fmt::Display) -> ! {
    eprintln!("sharc-romldr: {m}");
    exit(1)
}

// TRLC-LINKS: REQ-TC-093
fn read(path: &str) -> Vec<u8> {
    std::fs::read(path).unwrap_or_else(|e| fail(format!("{path}: {e}")))
}

// TRLC-LINKS: REQ-TC-093
/// The value after option `k`.
fn value(args: &[String], k: usize) -> &str {
    args.get(k + 1)
        .unwrap_or_else(|| fail(format!("{} needs an argument", args[k])))
}

// TRLC-LINKS: REQ-TC-093
fn build(args: &[String]) {
    let mut opts = rom::RomOptions::default();
    let (mut input, mut out) = (None, None);
    let mut k = 0;
    while k < args.len() {
        match args[k].as_str() {
            "-o" => out = Some(value(args, k).to_string()),
            "--bcode" => {
                opts.bcode = value(args, k)
                    .parse()
                    .unwrap_or_else(|_| fail("bad --bcode"))
            }
            a => {
                input = Some(a.to_string());
                k += 1;
                continue;
            }
        }
        k += 2;
    }
    let input = input.unwrap_or_else(|| fail("no input file"));
    let exe =
        sharc_obj::Object::parse(&read(&input)).unwrap_or_else(|e| fail(format!("{input}: {e}")));
    if exe.flags & 0xFF != sharc_obj::EF_SHARC_PLUS {
        fail(format!(
            "{input} is not linked for SHARC+ (-mcpu=adsp-2156x); use sharc-ldr"
        ));
    }
    let blocks = rom::build(&exe, &opts).unwrap_or_else(|e| fail(e));
    let out = out.unwrap_or_else(|| fail("no -o output"));
    std::fs::write(&out, rom::to_bytes(&blocks)).unwrap_or_else(|e| fail(format!("{out}: {e}")));
}

// TRLC-LINKS: REQ-TC-093
fn walk(path: &str) {
    let blocks = rom::walk(&read(path)).unwrap_or_else(|e| fail(e));
    for b in &blocks {
        let h = b.header;
        println!(
            "code {:08X} target {:08X} count {:08X} argument {:08X}",
            h.code, h.target, h.count, h.arg
        );
    }
}

// ENGMODEL-LINKS: IF-TC-LDR-CLI, DO-TC-EXECUTABLE, DO-TC-BOOT-STREAM
// TRLC-LINKS: REQ-TC-093
fn main() {
    if sharc_obj::version_asked("sharc-romldr") {
        return;
    }
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("build") => build(&args[1..]),
        Some("walk") if args.len() == 2 => walk(&args[1]),
        _ => fail("usage: sharc-romldr build IN.elf -o OUT.ldr [--bcode N] | walk IN.ldr"),
    }
}
