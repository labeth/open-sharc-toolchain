// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The clocking pipeline's default and the WCET-safe option (docs/design/clocking.md 4.24,
//! REQ-TC-944..946, REQ-TC-949): the driver binds the band program's loop to its kernel and
//! weighs it against the plain loop. With the default bound on the fire rate (12.5%) the
//! kernel does not pay (its break-even rate is about 8%), so the default listing is the
//! listing without the pass (`SIR_CLOCK=0`); with a bound of 1% the kernel is kept, and
//! the program computes in the simulator what the original computes in the interpreter.
//! With `-fwcet-safe` (and with `-Os`) the listing is today's whatever the bound.
//! One test: the settings are environment variables of the process.

mod clockk_bands;
mod simrun;
use clockk_bands::{got, module, want};
use sharc_isa::target::Cpu;

// TRLC-LINKS: REQ-TC-944, REQ-TC-946
/// The listing of the band program through the driver with the arguments `args`, as a
/// `.sir` input (so the driver's options reach its functions).
fn listing(args: &[&str]) -> String {
    let mut all: Vec<String> = args.iter().map(|a| a.to_string()).collect();
    all.push("f.sir".into());
    let o = sharc_cc::driver::parse_args(&all).unwrap();
    let text = module("pm").to_string();
    sharc_cc::driver::to_asm(&text, "f.sir", &o).unwrap_or_else(|e| panic!("{e}\n{text}"))
}

// TRLC-LINKS: REQ-TC-944, REQ-TC-945, REQ-TC-946, REQ-TC-949
#[test]
fn the_default_clocks_and_wcet_safe_keeps_the_loop() {
    let set: Vec<String> = std::env::vars()
        .map(|(k, _)| k)
        .filter(|k| k.starts_with("SIR_CLOCK") || k.starts_with("SIR_PROOFS"))
        .collect();
    for k in &set {
        std::env::remove_var(k);
    }
    for (cpu, mcpu) in [
        (Cpu::Adsp2146x, "-mcpu=adsp-2146x"),
        (Cpu::Adsp2156x, "-mcpu=adsp-2156x"),
    ] {
        let default = listing(&["-O2", mcpu]);
        // A bound of 1% fires a sample: the kernel pays.
        std::env::set_var("SIR_CLOCK_FIRE_RATE", "10");
        let clocked = listing(&["-O2", mcpu]);
        let safe = listing(&["-O2", "-fwcet-safe", mcpu]);
        let size = listing(&["-Os", mcpu]);
        let undone = listing(&["-O2", "-fwcet-safe", "-fno-wcet-safe", mcpu]);
        std::env::remove_var("SIR_CLOCK_FIRE_RATE");
        std::env::set_var("SIR_CLOCK", "0");
        let today = listing(&["-O2", mcpu]);
        let today_size = listing(&["-Os", mcpu]);
        std::env::remove_var("SIR_CLOCK");
        // The default bound: the gain decision keeps the plain loop.
        assert_eq!(default, today, "{cpu:?}: the kernel does not pay at 12.5%");
        // At 1%: the loop is bound (the kernel and the exact iteration), and it computes
        // the original's words on every pattern.
        let kernel = "_ckf_1:";
        assert!(
            clocked.contains(kernel),
            "{cpu:?}: the loop is bound\n{clocked}"
        );
        assert_ne!(clocked, today, "{cpu:?}: the default is not today's code");
        let l = simrun::build_for(&clocked, "f", cpu).unwrap_or_else(|e| panic!("{e}\n{clocked}"));
        for (n, p) in [(1, 0), (64, 0), (64, 4), (33, 5)] {
            assert_eq!(got(&l, n, p), want("pm", n, p), "{cpu:?} n = {n} p = {p}");
        }
        // WCET-safe and size: today's listing, byte for byte; -fno-wcet-safe undoes it.
        assert_eq!(safe, today, "{cpu:?}: -fwcet-safe is today's code");
        assert_eq!(size, today_size, "{cpu:?}: -Os is today's code");
        assert_eq!(undone, clocked, "{cpu:?}: -fno-wcet-safe");
    }
}
