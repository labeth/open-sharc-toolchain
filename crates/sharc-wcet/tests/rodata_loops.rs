// SPDX-License-Identifier: GPL-3.0-or-later
//! Loop limits from read-only data (crate::rodata): sharc-cc moves the loop immediates of a
//! loop with a call into the function's constant pool (`_run.cpool` in `.rodata`, sharc-cc
//! `cpool.rs`), so the exit test compares the counter with `DM(1, I2)`. The analyser reads the
//! pool word as the constant it is and bounds the loop; the bound covers every simulated call.
//! The same image with the pool's section writable is UNBOUNDED (the word may change).

mod common;

use sharc_cc::driver::{assemble, link, to_asm, Opts};
use sharc_wcet::Config;

/// A branch loop (the call keeps it out of a DO loop) whose 32 and float constants go to the
/// pool: the fast tanh needs about 30 of them; two of them keep every register busy, so the
/// limit is not kept in a register across the loop either.
const SRC: &str = r#"
#include <sharc_math.h>
#define N 32
volatile float vin[N];
float out[N];
static int hits;

__attribute__((noinline)) float clip(float y)
{
    hits++;
    return y > 0.5f ? 0.5f : y;
}

__attribute__((noinline)) void run(float lim)
{
    for (int i = 0; i < N; i++) {
        float y = tanhf_fast(vin[i]) * 0.75f + 0.125f + tanhf_fast(vin[i] * 0.5f) * 0.0625f;
        if (y > lim)
            y = clip(y);
        out[i] = y;
    }
}

int main(void)
{
    for (int i = 0; i < N; i++)
        vin[i] = (float)(i - 16) * 0.11f;
    run(0.3f);
    run(-1.0f);
    return 5;
}
"#;

const ANN: &str = "entry _run\nend\n";

/// The linked program of `asm`.
fn image(asm: &str, o: &Opts) -> sharc_obj::Object {
    let obj = assemble(asm, "ro.c", o).unwrap();
    link(vec![("ro.o".into(), obj)], o).unwrap().exe
}

/// The compiled program; asserts that the loop limit comes from the pool.
fn pooled_asm(o: &Opts) -> String {
    let asm = to_asm(SRC, "ro.c", o).unwrap();
    let k = asm
        .find("_run.cpool:")
        .unwrap_or_else(|| panic!("no pool:\n{asm}"));
    let pool: Vec<&str> = asm[k..]
        .lines()
        .skip(1)
        .take_while(|l| l.contains(".word"))
        .collect();
    assert!(
        pool.iter().any(|l| l.contains("0x20;")),
        "32 not pooled: {pool:?}"
    );
    assert!(asm.contains("= _run.cpool;"), "{asm}");
    asm
}

// TRLC-LINKS: REQ-TC-115, REQ-TC-110
#[test]
fn loop_limit_from_the_constant_pool_is_bounded() {
    let o = Opts::default();
    let exe = image(&pooled_asm(&o), &o);
    let mut s = common::load(&exe);
    let calls = common::measure_calls(
        &mut s,
        (common::sym(&exe, "_start"), common::sym(&exe, "_run")),
        20_000_000,
    );
    assert_eq!(calls.len(), 2);
    let r = common::bound(&exe, ("_run", ANN), &Config::default());
    common::check("cpool loop limit", &r, &calls);
    assert!(
        r.assumptions
            .iter()
            .any(|a| a.contains("read-only data") && a.contains(".rodata")),
        "{:?}",
        r.assumptions
    );
}

// TRLC-LINKS: REQ-TC-115, REQ-TC-111
#[test]
fn writable_pool_section_stays_unbounded() {
    let o = Opts::default();
    let asm = pooled_asm(&o).replace(
        "    .section .rodata;",
        "    .section .rodata, \"aw\", nw32;",
    );
    let exe = image(&asm, &o);
    let ro = exe.sections.iter().find(|s| s.name == ".rodata").unwrap();
    assert!(ro.flags.write, "section not writable");
    let r = common::bound(&exe, ("_run", ANN), &Config::default());
    assert!(
        r.wcet.is_none(),
        "bounded from a writable word: {:?}",
        r.wcet
    );
    assert!(!r.assumptions.iter().any(|a| a.contains("read-only data")));
}
