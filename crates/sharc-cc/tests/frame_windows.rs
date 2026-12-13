// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The packing-aware frame (docs/abi.md "Stack and frames", `sharc_cc::frame::hot_layout`):
//! functions whose spill slots exceed one 31-word window put their hottest slots near I6 and
//! near I7, share slots whose live ranges do not overlap, and keep loop constants in the
//! frame when no DAG1 index register is free (`sharc_cc::cpool::frame_constants`). The
//! interpreter, mirsim and the `sharc` simulator agree at `-O2` and `-Os`.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
#define N 24
float st[48];
float x[N];
float y[N];
float a[N], b[N], c[N], d[N], e[N], f[N];
float st2[48];
float y2[N];

void chain(float *__restrict__ st, int count, const float *__restrict__ x, float *__restrict__ y)
{
    float s0 = st[0], s1 = st[1], s2 = st[2], s3 = st[3], s4 = st[4], s5 = st[5], s6 = st[6], s7 = st[7], s8 = st[8], s9 = st[9], s10 = st[10], s11 = st[11], s12 = st[12], s13 = st[13], s14 = st[14], s15 = st[15], s16 = st[16], s17 = st[17], s18 = st[18], s19 = st[19], s20 = st[20], s21 = st[21], s22 = st[22], s23 = st[23], s24 = st[24], s25 = st[25], s26 = st[26], s27 = st[27], s28 = st[28], s29 = st[29], s30 = st[30], s31 = st[31], s32 = st[32], s33 = st[33], s34 = st[34], s35 = st[35];
    float c0 = st[36], c1 = st[37], c2 = st[38], c3 = st[39], c4 = st[40], c5 = st[41];
    for (int i = 0; i < count; i++) {
        float v = x[i];
        s0 = s0 * c0 + v;
        s1 = s1 * c1 + s0;
        s2 = s2 * c2 + s1;
        s3 = s3 * c3 + s2;
        s4 = s4 * c4 + s3;
        s5 = s5 * c5 + s4;
        s6 = s6 * c0 + s5;
        s7 = s7 * c1 + s6;
        s8 = s8 * c2 + s7;
        s9 = s9 * c3 + s8;
        s10 = s10 * c4 + s9;
        s11 = s11 * c5 + s10;
        s12 = s12 * c0 + s11;
        s13 = s13 * c1 + s12;
        s14 = s14 * c2 + s13;
        s15 = s15 * c3 + s14;
        s16 = s16 * c4 + s15;
        s17 = s17 * c5 + s16;
        s18 = s18 * c0 + s17;
        s19 = s19 * c1 + s18;
        s20 = s20 * c2 + s19;
        s21 = s21 * c3 + s20;
        s22 = s22 * c4 + s21;
        s23 = s23 * c5 + s22;
        s24 = s24 * c0 + s23;
        s25 = s25 * c1 + s24;
        s26 = s26 * c2 + s25;
        s27 = s27 * c3 + s26;
        s28 = s28 * c4 + s27;
        s29 = s29 * c5 + s28;
        s30 = s30 * c0 + s29;
        s31 = s31 * c1 + s30;
        s32 = s32 * c2 + s31;
        s33 = s33 * c3 + s32;
        s34 = s34 * c4 + s33;
        s35 = s35 * c5 + s34;
        y[i] = s35 + s3 * s9;
    }
    st[0] = s0; st[1] = s1; st[2] = s2; st[3] = s3; st[4] = s4; st[5] = s5; st[6] = s6; st[7] = s7; st[8] = s8; st[9] = s9; st[10] = s10; st[11] = s11; st[12] = s12; st[13] = s13; st[14] = s14; st[15] = s15; st[16] = s16; st[17] = s17; st[18] = s18; st[19] = s19; st[20] = s20; st[21] = s21; st[22] = s22; st[23] = s23; st[24] = s24; st[25] = s25; st[26] = s26; st[27] = s27; st[28] = s28; st[29] = s29; st[30] = s30; st[31] = s31; st[32] = s32; st[33] = s33; st[34] = s34; st[35] = s35;
}

__attribute__((noinline)) float mix(float p, float q, float r, float s, float t, float u)
{
    return p * q + r * s - t * u;
}

/* Calls in the loop: every value lives on the stack, and the call's stack arguments sit
 * below window B. */
void calls(float *__restrict__ st, int count, const float *__restrict__ x, float *__restrict__ y)
{
    float s0 = st[0], s1 = st[1], s2 = st[2], s3 = st[3], s4 = st[4], s5 = st[5], s6 = st[6], s7 = st[7];
    float s8 = st[8], s9 = st[9], s10 = st[10], s11 = st[11], s12 = st[12], s13 = st[13];
    float s14 = st[14], s15 = st[15], s16 = st[16], s17 = st[17], s18 = st[18], s19 = st[19];
    float s20 = st[20], s21 = st[21], s22 = st[22], s23 = st[23], s24 = st[24], s25 = st[25];
    float s26 = st[26], s27 = st[27], s28 = st[28], s29 = st[29], s30 = st[30], s31 = st[31];
    float s32 = st[32], s33 = st[33], s34 = st[34], s35 = st[35], s36 = st[36], s37 = st[37];
    for (int i = 0; i < count; i++) {
        float v = x[i];
        s0 = s0 * 0.5f + v; s1 = s1 * 0.25f + s0; s2 = s2 * 0.75f + s1; s3 = s3 * 0.125f + s2;
        s4 = s4 * 0.5f + s3; s5 = s5 * 0.25f + s4; s6 = s6 * 0.75f + s5; s7 = s7 * 0.125f + s6;
        s8 = s8 * 0.5f + s7; s9 = s9 * 0.25f + s8; s10 = s10 * 0.75f + s9; s11 = s11 * 0.125f + s10;
        s12 = s12 * 0.5f + s11; s13 = s13 * 0.25f + s12; s14 = s14 * 0.75f + s13;
        s15 = s15 * 0.125f + s14; s16 = s16 * 0.5f + s15; s17 = s17 * 0.25f + s16;
        s18 = s18 * 0.75f + s17; s19 = s19 * 0.125f + s18; s20 = s20 * 0.5f + s19;
        s21 = s21 * 0.25f + s20; s22 = s22 * 0.75f + s21; s23 = s23 * 0.125f + s22;
        s24 = s24 * 0.5f + s23; s25 = s25 * 0.25f + s24; s26 = s26 * 0.75f + s25;
        s27 = s27 * 0.125f + s26; s28 = s28 * 0.5f + s27; s29 = s29 * 0.25f + s28;
        s30 = s30 * 0.75f + s29; s31 = s31 * 0.125f + s30; s32 = s32 * 0.5f + s31;
        s33 = s33 * 0.25f + s32; s34 = s34 * 0.75f + s33; s35 = s35 * 0.125f + s34;
        s36 = mix(s35, s1, s7, s13, s19, s25) + s36 * 0.5f;
        s37 = mix(s36, s2, s8, s14, s20, s26) + s37 * 0.25f;
        y[i] = s37 + s3 * s9 - s31 * s33;
    }
    st[0] = s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14;
    st[1] = s15 + s16 + s17 + s18 + s19 + s20 + s21 + s22 + s23 + s24 + s25 + s26 + s27;
    st[2] = s28 + s29 + s30 + s31 + s32 + s33 + s34 + s35 + s36 + s37;
}

/* Six pointers take DAG1's free index registers: the loop constants go into the frame. */
void consts(float *__restrict__ a, float *__restrict__ b, float *__restrict__ c,
            float *__restrict__ d, float *__restrict__ e, float *__restrict__ f, int n)
{
    for (int i = 0; i < n; i++) {
        float x = a[i], y = b[i], z = c[i];
        float p = x * 0.3713f + y * 0.1234f - z * 0.9172f;
        float q = x * 1.7311f - y * 0.0071f + z * 0.5513f;
        float r = (p + 0.25f) * (q - 0.125f) * 0.8191f;
        d[i] = p * 0.4421f + r;
        e[i] = q * 0.6619f - r;
        f[i] = r * 1.0919f + 0.0313f;
    }
}

int main(void)
{
    for (int i = 0; i < 48; i++) {
        st[i] = (float)(i % 7) * 0.0625f - 0.1f;
        st2[i] = (float)(i % 5) * 0.03125f;
    }
    for (int i = 0; i < N; i++) {
        x[i] = (float)(i - 9) * 0.07f;
        a[i] = (float)i * 0.1f;
        b[i] = (float)(N - i) * 0.05f;
        c[i] = (float)(i % 3) - 1.0f;
    }
    chain(st, N, x, y);
    calls(st2, N, x, y2);
    consts(a, b, c, d, e, f, N);
    return 5;
}
"#;

/// Globals the program writes: (name, words).
const OUTS: &[(&str, u32)] = &[
    ("_st", 48),
    ("_y", 24),
    ("_st2", 48),
    ("_y2", 24),
    ("_d", 24),
    ("_e", 24),
    ("_f", 24),
];

fn interp() -> Vec<Vec<u32>> {
    let tu = cfront::parse(SRC, "fw.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    OUTS.iter()
        .map(|(g, n)| it.read_global(g, *n).unwrap())
        .collect()
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-140, REQ-TC-141, REQ-TC-142
#[test]
fn frame_windows_agree() {
    let want = interp();
    let asm = sharc_cc::driver::to_asm(SRC, "fw.c", &Opts::default()).unwrap();
    assert!(asm.contains(", I7)"), "no slot in window B:\n{}", asm);
    {
        let m = sharc_cc::c_to_sir(SRC, "fw.c", &Opts::default()).unwrap();
        let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
        let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
        s.fuel = 50_000_000;
        s.call("_main", &[], &[]).unwrap();
        for ((g, n), w) in OUTS.iter().zip(&want) {
            assert_eq!(&s.read_global(g, *n).unwrap(), w, "mirsim {}", g);
        }
    }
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
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("fw.c", SRC)], &o).unwrap();
        assert_eq!(code, 5, "{}", name);
        for ((g, n), w) in OUTS.iter().zip(&want) {
            let a = exe.symbols.iter().find(|x| x.name == *g).unwrap().value;
            let got: Vec<u32> = (0..*n).map(|k| s.read_dm32(a + k).unwrap()).collect();
            assert_eq!(&got, w, "{} {}", name, g);
        }
    }
}
