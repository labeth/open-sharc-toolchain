// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Shared tap offsets (`SIR_SHARE_OFFSETS=1`, `sir::reassoc::share_offsets`): two delay-line
//! taps `(IOTA - ((t + 1) & 255)) & 255` of one position become `(IOTA - 1) - t` with one
//! `IOTA - 1`, so the listing has fewer `R = R - 1` steps; the simulator's outputs equal the
//! interpreter's bit for bit on both CPUs, with and without the setting.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

const SRC: &str = r#"
typedef struct { int IOTA; float buf[256]; float z; } dl_t;
dl_t D;
float in[64], out[256];

__attribute__((noinline)) void run(dl_t *d, const float *x, float *o, int n, float m0, float m1)
{
    for (int i = 0; i < n; i++) {
        float v = x[i];
        d->buf[d->IOTA & 255] = v + 0.5f * d->z;
        float p0 = m0 + 10.0f * v;
        int t0 = (int)p0;
        float p1 = m1 - 7.0f * v;
        int t1 = (int)p1;
        float a0 = d->buf[(d->IOTA - ((t0 + 1) & 255)) & 255];
        float a1 = d->buf[(d->IOTA - ((t1 + 1) & 255)) & 255];
        d->z = (p0 - (float)t0) * a0 + (p1 - (float)t1) * a1;
        o[i] = d->z;
        d->IOTA = d->IOTA + 1;
    }
}

int main(void)
{
    for (int i = 0; i < 64; i++)
        in[i] = (float)((i * 37) % 19) * 0.05f - 0.4f;
    D.IOTA = 250;
    for (int b = 0; b < 4; b++)
        run(&D, in, out + 64 * b, 64, 20.0f + (float)b, 40.0f);
    return 256;
}
"#;

/// The interpreter's `out` (unoptimised IR).
fn interp() -> Vec<u32> {
    let tu = cfront::parse(SRC, "tap.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    assert_eq!(it.call("_main", &[]).unwrap(), Some(sir::Val::W(256)));
    it.read_global("_out", 256).unwrap()
}

/// The listing and the simulator's `out`, compiled for `cpu` with the setting `on`.
fn build(cpu: Cpu, on: bool) -> (String, Vec<u32>) {
    std::env::set_var("SIR_SHARE_OFFSETS", if on { "1" } else { "0" });
    let o = Opts {
        cpu,
        ..Default::default()
    };
    let asm = sharc_cc::driver::to_asm(SRC, "tap.c", &o).unwrap();
    let (code, _, s, exe) = simrun::run_c_program_opts(&[("tap.c", SRC)], &o).unwrap();
    std::env::remove_var("SIR_SHARE_OFFSETS");
    assert_eq!(code, 256);
    let a = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    (asm, (0..256).map(|k| s.read_dm32(a + k).unwrap()).collect())
}

/// `R = R - 1` steps of a listing.
fn minus_ones(asm: &str) -> usize {
    asm.lines()
        .filter(|l| {
            let w: Vec<&str> = l.split_whitespace().collect();
            matches!(w[..], [_, "=", _, "-", "1;"])
        })
        .count()
}

// TRLC-LINKS: REQ-TC-1282
#[test]
fn shared_tap_offsets_agree_and_save_steps() {
    let want = interp();
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (plain, got) = build(cpu, false);
        assert_eq!(got, want, "{cpu:?} off");
        let (shared, got) = build(cpu, true);
        assert_eq!(got, want, "{cpu:?} on");
        assert!(
            minus_ones(&shared) < minus_ones(&plain),
            "{cpu:?}: {} -> {}",
            minus_ones(&plain),
            minus_ones(&shared)
        );
    }
}
