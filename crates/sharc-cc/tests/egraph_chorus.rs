// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! an application's -fegraph miscompile of its chorus (`_chorus_proc`,
//! toolchain 7e1ad29), reduced to its loops: the same buffer is written and read back
//! through two pointers (`l[i] = dry * x[i]; r[i] = l[i];`), the e-graph optimiser shares
//! one value for both, and the backend then (a) packed the store and the load into one
//! multifunction instruction (`peep::pack`) and (b) addressed `p + 1` from a pointer it had
//! already stepped in place (isel). Compiled with -fegraph and without, the program must
//! agree with the interpreter.

mod common;
use sir::interp::Val;

const SRC: &str = r#"
float xin[48], lo[48], ro[48], tap[48];
float *ins[1] = { xin };
float *outs[2] = { lo, ro };
float dprev[3];

static void proc(float *const *in, float *const *out, unsigned n, float dry, float wet)
{
    float *x = in[0], *l = out[0], *r = out[1];
    unsigned i, k;
    for (i = 0; i < n; i++) {
        l[i] = dry * x[i];
        r[i] = l[i];
    }
    for (k = 0; k < 3u; k++) {
        float off = (float)k / 3.0f;
        float gl = 0.5f * (1.0f - off) * wet, gr = 0.5f * (1.0f + off) * wet;
        for (i = 0; i < n; i++)
            tap[i] = x[i] * off + dprev[k];
        for (i = 0; i < n; i++) {
            l[i] += gl * tap[i];
            r[i] += gr * tap[i];
        }
        dprev[k] = tap[n - 1];
    }
}

unsigned entry(int seed, float g)
{
    unsigned s = (unsigned)seed, h = 0x9E3779B9u;
    for (int i = 0; i < 48; i++) {
        s = s * 1664525u + 1013904223u;
        xin[i] = (float)((int)(s >> 20) - 2048) * (1.0f / 2048.0f);
    }
    proc(ins, outs, 40u, 0.75f, g);
    for (int i = 0; i < 48; i++) {
        union { float f; unsigned u; } a, b;
        a.f = lo[i];
        b.f = ro[i];
        h = (h ^ a.u) * 16777619u ^ b.u;
    }
    return h;
}
"#;

// TRLC-LINKS: REQ-TC-052
#[test]
fn chorus_loops_with_and_without_egraph() {
    for flags in [&[][..], &["-fegraph"][..], &["-fegraph", "-Os"][..]] {
        let mut args: Vec<String> = flags.iter().map(|s| s.to_string()).collect();
        args.extend(["-S".to_string(), "c.c".to_string()]);
        let o = sharc_cc::driver::parse_args(&args).unwrap();
        let m = sharc_cc::c_to_sir(SRC, "c.c", &o).unwrap();
        for seed in [1, 77, 4242] {
            common::Diff(&m).check(
                "_entry",
                &[Val::W(seed), Val::W(0.6f32.to_bits())],
                &[("_lo", 48), ("_ro", 48)],
            );
        }
    }
}
