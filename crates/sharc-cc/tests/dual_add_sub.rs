// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Dual add/subtract (`Ra = Rx + Ry, Rs = Rx - Ry`, PGR 12-13): butterflies of an 8-point
//! Hadamard mix (float, the FDN shape of compiler-ideas/simd), a fixed-point butterfly and a
//! butterfly whose addition has its operands the other way round. Checked bit for bit:
//! interpreter against mirsim and the `sharc` simulator at `-O2` and `-Os`, with signed
//! zeros, infinities and NaN among the inputs; the dual form must appear in the Hadamard's
//! assembly.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
float v[8][32];
float ab[64];
float xs[32];
unsigned iv[32];
float out[512];
unsigned iout[64];
int nout;

/* compiler-ideas/simd/repro/fdn8_rows.c's mix: rows 32 words apart. */
__attribute__((noinline)) void mix(float *vv, const float *xx, float *ab)
{
    float v0, v1, v2, v3, v4, v5, v6, v7, t;
    for (int i = 0; i < 32; i++, vv++) {
        v0 = vv[0]; v1 = vv[32]; v2 = vv[64]; v3 = vv[96];
        v4 = vv[128]; v5 = vv[160]; v6 = vv[192]; v7 = vv[224];
        ab[i] = (((v0 - v1) + (v2 - v3)) + (v4 - v5)) + (v6 - v7);
        ab[32 + i] = (((v0 + v1) - (v2 + v3)) + (v4 + v5)) - (v6 + v7);
        t = v0; v0 = t + v1; v1 = t - v1;  t = v2; v2 = t + v3; v3 = t - v3;
        t = v4; v4 = t + v5; v5 = t - v5;  t = v6; v6 = t + v7; v7 = t - v7;
        t = v0; v0 = t + v2; v2 = t - v2;  t = v1; v1 = t + v3; v3 = t - v3;
        t = v4; v4 = t + v6; v6 = t - v6;  t = v5; v5 = t + v7; v7 = t - v7;
        t = v0; v0 = t + v4; v4 = t - v4;  t = v1; v1 = t + v5; v5 = t - v5;
        t = v2; v2 = t + v6; v6 = t - v6;  t = v3; v3 = t + v7; v7 = t - v7;
        t = xx[i];
        vv[0] = 0.35355339f * v0 + t; vv[32] = 0.35355339f * v1 + t;
        vv[64] = 0.35355339f * v2 + t; vv[96] = 0.35355339f * v3 + t;
        vv[128] = 0.35355339f * v4 + t; vv[160] = 0.35355339f * v5 + t;
        vv[192] = 0.35355339f * v6 + t; vv[224] = 0.35355339f * v7 + t;
    }
}

/* Fixed point, and the addition's operands swapped. */
__attribute__((noinline)) void ibfly(int n)
{
    for (int i = 0; i + 1 < n; i += 2) {
        unsigned a = iv[i], b = iv[i + 1];
        iv[i] = b + a;
        iv[i + 1] = a - b;
    }
}

unsigned seed = 31u;
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 9)) * (1.0f / 4194304.0f) - 1.0f;
}

int main(void)
{
    union { unsigned u; float f; } sp[6] = {{0x80000000u}, {0x7F800000u}, {0xFF800000u},
                                            {0x7FC00000u}, {0x00000000u}, {0x7F7FFFFFu}};
    for (int k = 0; k < 8; k++)
        for (int i = 0; i < 32; i++)
            v[k][i] = rnd();
    for (int i = 0; i < 32; i++)
        xs[i] = rnd();
    for (int k = 0; k < 6; k++)
        v[k][31 - k] = sp[k].f;
    for (int i = 0; i < 32; i++)
        iv[i] = (seed >> 3) + (unsigned)i * 0x10000001u;
    for (int r = 0; r < 3; r++) {
        mix(&v[0][0], xs, ab);
        ibfly(32 - r);
        for (int k = 0; k < 8; k++)
            for (int i = 0; i < 32; i += 2)
                out[nout++ & 511] = v[k][i];
        for (int i = 0; i < 64; i += 3)
            out[nout++ & 511] = ab[i];
    }
    for (int i = 0; i < 32; i++)
        iout[i] = iv[i];
    return 3;
}
"#;

type Res = (Vec<u32>, Vec<u32>);

fn interp() -> Res {
    let tu = cfront::parse(SRC, "das.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    (
        it.read_global("_out", 512).unwrap(),
        it.read_global("_iout", 64).unwrap(),
    )
}

// TRLC-LINKS: REQ-TC-242
#[test]
fn dual_add_sub_bit_exact() {
    let want = interp();
    let m = sharc_cc::c_to_sir(SRC, "das.c", &Opts::default()).unwrap();
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 50_000_000;
    s.call("_main", &[], &[]).unwrap();
    let got = (
        s.read_global("_out", 512).unwrap(),
        s.read_global("_iout", 64).unwrap(),
    );
    assert_eq!(got, want, "mirsim");
    for (name, o) in [
        ("-O2", Opts::default()),
        (
            "-Os",
            Opts {
                opt_size: true,
                ..Default::default()
            },
        ),
    ] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("das.c", SRC)], &o).unwrap();
        assert_eq!(code, 3, "{}", name);
        let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
        let rd = |n: &str, len: u32| -> Vec<u32> {
            (0..len).map(|k| s.read_dm32(sym(n) + k).unwrap()).collect()
        };
        assert_eq!((rd("_out", 512), rd("_iout", 64)), want, "{}", name);
    }
}

// TRLC-LINKS: REQ-TC-242
#[test]
fn dual_add_sub_in_assembly() {
    let m = sharc_cc::c_to_sir(SRC, "das.c", &Opts::default()).unwrap();
    let asm = sharc_cc::compile(&m).unwrap();
    let dual = |l: &str, f: char| {
        // `Fa = Fx + Fy, Fs = Fx - Fy` with the same x and y.
        let Some((add, sub)) = l.trim().trim_end_matches(';').split_once(", ") else {
            return false;
        };
        let ops = |s: &str, op: &str| -> Option<(String, String)> {
            let rhs = s.split_once(" = ")?.1;
            let (x, y) = rhs.split_once(op)?;
            (x.starts_with(f) && y.starts_with(f)).then(|| (x.to_string(), y.to_string()))
        };
        matches!((ops(add, " + "), ops(sub, " - ")), (Some(a), Some(b)) if a == b)
    };
    let body = |name: &str| {
        let rest = &asm[asm.find(name).unwrap()..];
        rest[..rest.find(".size").unwrap_or(rest.len())].to_string()
    };
    assert!(
        body("_mix:").lines().filter(|l| dual(l, 'F')).count() >= 8,
        "{}",
        body("_mix:")
    );
}
