// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
//! `sharc-loopcheck [--strict-dag] FILE...`: hardware-loop restrictions (PGR 4-54..4-74),
//! effect-latency hazards, instruction restrictions and ABI facts over objects and
//! executables. `--strict-dag` makes same-DAG loads errors (rule R1). Exit status 1 if any
//! error is found.
use std::process::exit;

// TRLC-LINKS: REQ-TC-033
/// The findings of one file, printed; the number of errors.
fn check(f: &str, strict: bool) -> usize {
    let o = sharc_binutils::read_object_or_exit("sharc-loopcheck", f);
    let mut errors = 0;
    for (sec, at, mut x) in sharc_binutils::loopcheck::check_object(&o) {
        x.error |= strict && sharc_as::restrict::is_r1(&x.msg);
        errors += x.error as usize;
        println!(
            "{f}: {sec} {:#x} {at}: {}: {}",
            x.addr,
            if x.error { "error" } else { "warning" },
            x.msg
        );
    }
    errors
}

// ENGMODEL-LINKS: IF-TC-BINUTILS-CLI, FLOW-TC-INSPECT, DO-TC-LISTING
// TRLC-LINKS: REQ-TC-033
fn main() {
    if sharc_obj::version_asked("sharc-loopcheck") {
        return;
    }
    let mut files: Vec<String> = std::env::args().skip(1).collect();
    let strict = files.iter().any(|a| a == "--strict-dag");
    files.retain(|a| a != "--strict-dag");
    if files.is_empty() {
        eprintln!("usage: sharc-loopcheck [--strict-dag] FILE...");
        exit(2);
    }
    let errors: usize = files.iter().map(|f| check(f, strict)).sum();
    if errors > 0 {
        exit(1);
    }
}
