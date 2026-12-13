// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Validates a function between two `.sir` files: `check_files before.sir after.sir name`
//! (the test cases written by `sharc-cc-tv` on a counterexample or with `SIR_TV_DUMP`).

// TRLC-LINKS: REQ-TC-052
fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() < 4 {
        eprintln!("usage: check_files before.sir after.sir function [k]");
        std::process::exit(2);
    }
    let read = |p: &str| {
        let m = sir::parse_module(&std::fs::read_to_string(p).expect("read")).expect("parse");
        sir::verify_module(&m).expect("verify");
        m
    };
    let (mb, ma) = (read(&a[1]), read(&a[2]));
    let cfg = sir_tv::Config {
        k: a.get(4).and_then(|k| k.parse().ok()).unwrap_or(4),
        // Calls to defined functions expanded (as for inline_calls): SIR_TV_EXPAND=1.
        expand_calls: std::env::var("SIR_TV_EXPAND")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(0),
        ..Default::default()
    };
    let before = sir_tv::Side {
        m: &mb,
        f: mb.func(&a[3]).expect("function in before"),
    };
    let after = sir_tv::Side {
        m: &ma,
        f: ma.func(&a[3]).expect("function in after"),
    };
    let v = sir_tv::validate(before, after, cfg);
    println!("{}", v);
}
