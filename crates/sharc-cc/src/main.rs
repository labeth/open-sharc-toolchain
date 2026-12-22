// ENGMODEL-OWNER-UNIT: FU-TC-CC-DRIVER
//! `sharc-cc` command line: compiles `.sir` (and, with cfront, `.c`) to SHARC assembly.
//!
//! ```text
//! sharc-cc [-S] [-o out.s] [--emit-sir] [-I dir] [-D name[=v]] input
//! ```
//!
//! Every option: `sharc-cc --help` (`sharc_cc::driver::USAGE`).

use std::process::ExitCode;

// TRLC-LINKS: REQ-TC-227
// ENGMODEL-LINKS: SM-TC-CC-DRIVER, STATE-CCD-FAILED, EVT-SM-CCD-FAILED
fn main() -> ExitCode {
    if sharc_obj::version_asked("sharc-cc") {
        return ExitCode::SUCCESS;
    }
    let args: Vec<String> = std::env::args().skip(1).collect();
    // The command keeps the kernel searches per user (REQ-TC-1400); the library does not.
    sharc_cc::clockk::default_cache_on();
    match sharc_cc::driver::run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("sharc-cc: {}", e);
            ExitCode::FAILURE
        }
    }
}
