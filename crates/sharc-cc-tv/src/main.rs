// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! `sharc-cc-tv`: the `sharc-cc` driver with translation validation registered. Validation
//! runs with `-fvalidate` or `SHARC_CC_VALIDATE=1` (`SHARC_CC_TV=1`); a counterexample fails
//! the compilation. `SIR_TV_REPORT=<file>` appends a per-pass summary.

// TRLC-LINKS: REQ-TC-100, REQ-TC-101
fn main() {
    if sharc_obj::version_asked("sharc-cc-tv") {
        return;
    }
    let v = sharc_cc_tv::install();
    let args: Vec<String> = std::env::args().skip(1).collect();
    let r = sharc_cc::driver::run(&args);
    v.finish();
    if let Err(e) = r {
        eprintln!("sharc-cc: {}", e);
        std::process::exit(1);
    }
}
