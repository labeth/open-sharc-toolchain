// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The command line refuses what it does not know: an unknown `--cpu` once ran silently as the
//! default 2146x.

use std::process::Command;

fn run(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_sharc-ksyn"))
        .args(args)
        .output()
        .expect("run sharc-ksyn")
}

// TRLC-LINKS: REQ-TC-782
#[test]
fn unknown_cpu_is_an_error() {
    for bad in ["2156x", "2146x", "adsp-2157x"] {
        let o = run(&["--cpu", bad, "none.ksd"]);
        assert_eq!(o.status.code(), Some(2), "--cpu {bad}");
        assert!(String::from_utf8_lossy(&o.stderr).contains("unknown processor"));
    }
}

// TRLC-LINKS: REQ-TC-782
#[test]
fn unknown_option_is_an_error() {
    let o = run(&["--cpus", "adsp-2156x", "none.ksd"]);
    assert_eq!(o.status.code(), Some(2));
}
