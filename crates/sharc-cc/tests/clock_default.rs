// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The clocking pipeline's switch and the WCET-safe option (docs/design/clocking.md 4.25,
//! REQ-TC-944..946, REQ-TC-949). By default the pass is off: the band program's listing is
//! today's. With `SIR_CLOCK=1 SIR_CLOCK_KERNEL=1` (the rest of the settings at their
//! defaults, the measured configuration) the driver binds its loop to a kernel and weighs
//! it against the plain loop (4.27): with no rate given or measured the unprofiled bound
//! (4.30) refuses it, since every sample firing would cost about three times the plain
//! loop, and the listing stays today's; without the bound (`SIR_CLOCK_UNPROFILED=call`), at
//! one fire a call of 32 samples, the kernel pays (its break-even rate is about 20%) and is
//! kept, as at a given rate of 1%, and the program computes in the simulator what the
//! original computes in the interpreter; at the rate the test's own patterns fire (most
//! samples after an early event: the band's set and clear conditions overlap, so its mode
//! toggles on every sample while the envelope decays), given for its loop alone, the
//! listing stays today's. Measured rates: clock_profile.rs.
//! With `-fwcet-safe` (and with `-Os`) the listing is today's whatever the settings say.
//! One test: the settings are environment variables of
//! the process.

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

// TRLC-LINKS: REQ-TC-949, REQ-TC-1002, REQ-TC-1023
/// With the switch on, the band program's listing with the defaults (the unprofiled
/// bound), at one fire a call without the bound, at its patterns' rate given for its loop
/// alone (about half the samples) and at a given rate of 1% for every loop (left set).
fn weighed(mcpu: &str) -> [String; 4] {
    let on = listing(&["-O2", mcpu]);
    std::env::set_var("SIR_CLOCK_UNPROFILED", "call");
    let call = listing(&["-O2", mcpu]);
    std::env::remove_var("SIR_CLOCK_UNPROFILED");
    std::env::set_var("SIR_CLOCK_FIRE_RATES", "f=500,_g=10");
    let busy = listing(&["-O2", mcpu]);
    std::env::remove_var("SIR_CLOCK_FIRE_RATES");
    std::env::set_var("SIR_CLOCK_FIRE_RATE", "10");
    [on, call, busy, listing(&["-O2", mcpu])]
}

// TRLC-LINKS: REQ-TC-943
/// Unsets every clocking setting of the environment (their defaults then apply).
fn unset_settings() {
    let set: Vec<String> = std::env::vars()
        .map(|(k, _)| k)
        .filter(|k| k.starts_with("SIR_CLOCK") || k.starts_with("SIR_PROOFS"))
        .collect();
    for k in &set {
        std::env::remove_var(k);
    }
}

// TRLC-LINKS: REQ-TC-944, REQ-TC-945, REQ-TC-946, REQ-TC-949, REQ-TC-1002, REQ-TC-1023
#[test]
fn the_switch_clocks_and_wcet_safe_keeps_the_loop() {
    unset_settings();
    for (cpu, mcpu) in [
        (Cpu::Adsp2146x, "-mcpu=adsp-2146x"),
        (Cpu::Adsp2156x, "-mcpu=adsp-2156x"),
    ] {
        // The default: the pass is off.
        let today = listing(&["-O2", mcpu]);
        let today_size = listing(&["-Os", mcpu]);
        std::env::set_var("SIR_CLOCK", "0");
        let off = listing(&["-O2", mcpu]);
        // The switch on, the rest of the settings at their defaults.
        std::env::set_var("SIR_CLOCK", "1");
        std::env::set_var("SIR_CLOCK_KERNEL", "1");
        let [on, call, busy, clocked] = weighed(mcpu);
        let safe = listing(&["-O2", "-fwcet-safe", mcpu]);
        let size = listing(&["-Os", mcpu]);
        let undone = listing(&["-O2", "-fwcet-safe", "-fno-wcet-safe", mcpu]);
        for k in ["SIR_CLOCK", "SIR_CLOCK_KERNEL", "SIR_CLOCK_FIRE_RATE"] {
            std::env::remove_var(k);
        }
        assert_eq!(today, off, "{cpu:?}: the pass is off by default");
        // No rate given or measured: the unprofiled bound refuses the kernel. One fire a
        // call without the bound: the kernel pays; at the patterns' rate it does not.
        assert_eq!(
            on, today,
            "{cpu:?}: the unprofiled bound refuses the kernel"
        );
        assert_eq!(call, clocked, "{cpu:?}: the kernel pays at one fire a call");
        assert_eq!(busy, today, "{cpu:?}: the kernel does not pay at 50%");
        // At 1%: the loop is bound (the kernel and the exact iteration), and it computes
        // the original's words on every pattern.
        let kernel = "_ckf_1:";
        assert!(
            clocked.contains(kernel),
            "{cpu:?}: the loop is bound\n{clocked}"
        );
        assert_ne!(
            clocked, today,
            "{cpu:?}: the clocked loop is not today's code"
        );
        let l = simrun::build_for(&clocked, "f", cpu).unwrap_or_else(|e| panic!("{e}\n{clocked}"));
        for (n, p) in [(1, 0), (64, 0), (64, 4), (33, 5)] {
            assert_eq!(got(&l, n, p), want("pm", n, p), "{cpu:?} n = {n} p = {p}");
        }
        // WCET-safe and size, the switch on: today's listing, byte for byte;
        // -fno-wcet-safe undoes it.
        assert_eq!(safe, today, "{cpu:?}: -fwcet-safe is today's code");
        assert_eq!(size, today_size, "{cpu:?}: -Os is today's code");
        assert_eq!(undone, clocked, "{cpu:?}: -fno-wcet-safe");
    }
}
