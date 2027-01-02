// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Neutral audio kernels, including odd-tail paired PM cascades, through the simulator.
mod simrun;

// TRLC-LINKS: REQ-TC-096
#[test]
fn filter_state_across_a_call_avoids_pm_conflicts() {
    let source = r#"
float state[18], in[16], out[16];
volatile int n=16;
__attribute__((noinline)) void init(float *x, int n) {
    for (int i=0; i<n; ++i) x[i]=i+1;
}
__attribute__((noinline)) void filter(float *x,float *y,int n,float *s) {
    init(x,n);
    for (int i=0; i<n; ++i) {
        float a=x[i];
#define STAGE(k) a += s[k]; s[k]=a*0.5f;
        STAGE(0) STAGE(1) STAGE(2) STAGE(3) STAGE(4) STAGE(5)
        STAGE(6) STAGE(7) STAGE(8) STAGE(9) STAGE(10) STAGE(11)
        STAGE(12) STAGE(13) STAGE(14) STAGE(15) STAGE(16) STAGE(17)
        y[i]=a;
    }
}
int main(void) {
    unsigned a,b;
    __asm volatile ("%0 = emuclk;" : "=r" (a));
    filter(in,out,n,state);
    __asm volatile ("%0 = emuclk;" : "=r" (b));
    return b-a;
}"#;
    let opts = sharc_cc::driver::parse_args(&["-mcpu=adsp-21489".into(), "-O2".into()]).unwrap();
    let (cycles, _, sim, exe) = simrun::run_c_program_opts(&[("filter.c", source)], &opts).unwrap();
    let base = exe.symbols.iter().find(|s| s.name == "_out").unwrap().value;
    let mut state = [0f32; 18];
    for i in 0..16 {
        let mut a = (i + 1) as f32;
        for z in &mut state {
            a += *z;
            *z = a * 0.5;
        }
        assert_eq!(sim.read_dm32(base + i).unwrap(), a.to_bits());
    }
    assert!(cycles < 810, "{cycles} cycles");
}

// TRLC-LINKS: REQ-TC-053
#[test]
fn nested_gain_with_a_short_tail() {
    let source = r#"
float buf[256], gain[32];
__attribute__((noinline)) void run(float *p, float *g) {
    for (int i = 0; i < 32; ++i) {
        if (i < 30) {
            for (int k = 0; k < 8; ++k) p[8*i+k] = p[8*i+k] * g[i] + g[i];
        } else p[8*i] = 13.f;
    }
}
int main(void) {
    for (int i = 0; i < 32; ++i) gain[i] = i+1;
    unsigned start, end;
    __asm volatile ("%0 = emuclk;" : "=r" (start));
    run(buf, gain);
    __asm volatile ("%0 = emuclk;" : "=r" (end));
    return end - start;
}"#;
    let opts = sharc_cc::driver::parse_args(&["-mcpu=adsp-21489".into(), "-O2".into()]).unwrap();
    let (cycles, _, sim, exe) = simrun::run_c_program_opts(&[("tail.c", source)], &opts).unwrap();
    let base = exe.symbols.iter().find(|s| s.name == "_buf").unwrap().value;
    for i in 0..256 {
        let want = if i < 240 {
            (i / 8 + 1) as f32
        } else if i % 8 == 0 {
            13.
        } else {
            0.
        };
        assert_eq!(sim.read_dm32(base + i).unwrap(), want.to_bits(), "{i}");
    }
    assert!(cycles < 1025, "{cycles} cycles");
}

// TRLC-LINKS: REQ-TC-096
#[test]
fn nested_mix_keeps_hot_cursors_in_both_banks() {
    // The row bases survive the outer loops. Reloading them once per row
    // is cheaper than spilling the advancing cursors on every sample.
    let mut source = String::from(
        "int data[15][16], *rows[15], result; volatile int a=2,b=3,c=16;\n\
         __attribute__((noinline)) int mix(int **p,int blocks,int reps,int n){int s=0;\n",
    );
    for i in 1..=14 {
        source.push_str(&format!("int *x{i}=p[{i}];\n"));
    }
    source.push_str("for(int t=0;t<blocks;t++) for(int i=0;i<reps;i++) for(int j=0;j<n;j++){\n");
    for i in 1..=14 {
        source.push_str(&format!("s+=x{i}[j];\n"));
    }
    source.push_str(
        r#"} return s; }
int main(void) {
    for(int i=1;i<=14;i++) {
        rows[i]=data[i];
        for(int j=0;j<16;j++) data[i][j]=i*i+j;
    }
    unsigned start,end;
    __asm volatile ("%0 = emuclk;" : "=r" (start));
    result=mix(rows,a,b,c);
    __asm volatile ("%0 = emuclk;" : "=r" (end));
    return end-start;
}"#,
    );
    for cpu in ["adsp-21489", "adsp-21371"] {
        let opts = sharc_cc::driver::parse_args(&[format!("-mcpu={cpu}"), "-O2".into()]).unwrap();
        let (cycles, _, machine, exe) =
            simrun::run_c_program_opts(&[("mix.c", &source)], &opts).unwrap();
        let addr = exe
            .symbols
            .iter()
            .find(|s| s.name == "_result")
            .unwrap()
            .value;
        assert_eq!(machine.read_dm32(addr).unwrap(), 6 * (16 * 1015 + 14 * 120));
        // 1,746 cycles with both banks available for eviction, 4,913 without.
        assert!(cycles < 2200, "{cpu}: {cycles} cycles");
    }
}

/// 24 rows of an in-place leveller, each with its own parameters and state.
const TAGGED_ROWS: &str = r#"
typedef struct { float rate, scale, bias, trim; } Params;
typedef struct { float z; int age; } State;
float data[24][32];
Params params[24];
State saved[24];
unsigned tags[24], cycles;
int main(void) {
    for (int i=0;i<24;i++) {
        tags[i]=3;
        params[i].rate=0.125f;
        params[i].scale=0.5f+i*0.015625f;
        params[i].bias=0.0625f;
        params[i].trim=0.5f;
        saved[i].z=(float)i*0.125f;
    }
    for (int i=0;i<24;i++) for (int j=0;j<32;j++) data[i][j]=(i-j)*0.015625f;
    unsigned a,b;
    __asm volatile("%0 = emuclk;":"=r"(a));
    for (int i=0;i<24;i++) {
        if (tags[i]!=3) {
            /* In-place compressor: bypass (0) and skip both leave the row alone. */
            if (tags[i]==0 || tags[i]==2) continue;
            continue;
        }
        float gain=params[i].scale, sum=0;
        for (int j=0;j<32;j++) { float x=data[i][j]; sum+=x*x; }
        float target=sum*params[i].trim+params[i].bias;
        float c=params[i].rate, z=saved[i].z;
        for (int j=0;j<32;j++) { z+=c*(target-z); data[i][j]=data[i][j]*z*gain; }
        saved[i].z=z;
    }
    __asm volatile("%0 = emuclk;":"=r"(b));
    cycles=b-a;
    return 0;
}"#;

// TRLC-LINKS: REQ-TC-054
#[test]
fn tagged_rows_keep_order_and_independent_state() {
    let opts = sharc_cc::driver::parse_args(&[
        "-mcpu=adsp-21489".into(),
        "-O2".into(),
        "-finternal-pointers".into(),
    ])
    .unwrap();
    let (_, _, machine, exe) =
        simrun::run_c_program_opts(&[("rows.c", TAGGED_ROWS)], &opts).unwrap();
    let addr = |name: &str| exe.symbols.iter().find(|s| s.name == name).unwrap().value;
    let word = |address| machine.read_dm32(address).unwrap();
    for i in 0..24 {
        let x = |j: u32| (i as f32 - j as f32) / 64.0;
        let target = (0..32).fold(0.0, |s, j| s + x(j) * x(j)) * 0.5 + 0.0625;
        let mut z = i as f32 / 8.0;
        for j in 0..32 {
            z += 0.125 * (target - z);
            let sample = x(j) * z * (0.5 + i as f32 / 64.0);
            assert_eq!(
                word(addr("_data") + 32 * i + j),
                sample.to_bits(),
                "row {i}, sample {j}"
            );
        }
        assert_eq!(word(addr("_saved") + 2 * i), z.to_bits());
    }
    // The paired schedule includes the tag guards. Scalar takes over 3900 cycles.
    let cycles = word(addr("_cycles"));
    assert!(cycles < 3400, "tagged rows took {cycles} cycles");
}

fn values(v: &[f32]) -> String {
    v.iter()
        .map(|x| format!("{x:.9}f"))
        .collect::<Vec<_>>()
        .join(",")
}

// TRLC-LINKS: REQ-TC-053
#[test]
fn recursive_gain_in_place() {
    let mut samples: Vec<f32> = (0..34).map(|i| (i * 19 % 37 - 18) as f32 / 32.0).collect();
    let source = format!(
        r#"
float samples[34] = {{{}}}, last;
__attribute__((noinline)) float ramp(float *p, float state, float target, float rate, float trim) {{
    #pragma loop_count(32)
    for (int i = 0; i < 32; ++i) {{
        state += rate * (target - state);
        p[i] = p[i] * state * trim;
    }}
    return state;
}}
int main(void) {{
    unsigned a, b;
    __asm volatile ("%0 = emuclk;" : "=r" (a));
    last = ramp(samples + 1, 0.9375f, 0.13f, 0.17f, 1.19f);
    __asm volatile ("%0 = emuclk;" : "=r" (b));
    return b - a;
}}
"#,
        values(&samples)
    );
    let mut state = 0.9375_f32;
    for x in &mut samples[1..33] {
        state += 0.17 * (0.13 - state);
        *x = *x * state * 1.19;
    }
    for cpu in ["adsp-21371", "adsp-21489"] {
        let opts = sharc_cc::driver::parse_args(&[format!("-mcpu={cpu}"), "-O2".into()]).unwrap();
        let (cycles, _, machine, exe) =
            simrun::run_c_program_opts(&[("gain.c", &source)], &opts).unwrap();
        for (name, want) in [
            ("_samples", samples.as_slice()),
            ("_last", std::slice::from_ref(&state)),
        ] {
            let base = exe.symbols.iter().find(|s| s.name == name).unwrap().value;
            let got: Vec<_> = (0..want.len() as u32)
                .map(|i| machine.read_dm32(base + i).unwrap())
                .collect();
            let want: Vec<_> = want.iter().map(|x| x.to_bits()).collect();
            assert_eq!(got, want, "{cpu} {name}");
        }
        assert!(cycles <= 140, "{cpu}: {cycles} cycles");
    }
}

// TRLC-LINKS: REQ-TC-061
/// The coefficients of section `s` of the test cascade.
fn section(s: usize) -> [f32; 5] {
    [0.75, 0.125, -0.0625, 0.25 + s as f32 / 64.0, -0.125]
}

// TRLC-LINKS: REQ-TC-061
/// The coefficients of a cascade in the paired layout: two sections interleaved, a last odd
/// one by itself.
fn packed_sections(sections: usize) -> Vec<f32> {
    let mut packed = vec![0.0; (sections * 5).max(1)];
    for s in 0..sections {
        let alone = s == sections - 1 && s % 2 == 0;
        let stride = if alone { 1 } else { 2 };
        let base = s / 2 * 10 + s % 2;
        for (k, c) in section(s).into_iter().enumerate() {
            packed[base + k * stride] = c;
        }
    }
    packed
}

// TRLC-LINKS: REQ-TC-061
/// Independent direct-form-I difference equation, zero initial history.
fn direct_form_1(c: [f32; 5], samples: &mut [f32]) {
    let (mut x1, mut x2, mut y1, mut y2) = (0.0, 0.0, 0.0, 0.0);
    for v in samples {
        let x = *v;
        let y = c[0] * x + c[1] * x1 + c[2] * x2 + c[3] * y1 + c[4] * y2;
        x2 = x1;
        x1 = x;
        y2 = y1;
        y1 = y;
        *v = y;
    }
}

// TRLC-LINKS: REQ-TC-061
/// Filters `input` in one block, in blocks of several sizes and through the paired routine.
fn cascade_source(input: &[f32], sections: usize) -> String {
    let packed = packed_sections(sections);
    format!(
        r#"
#include <sharc_dsp.h>
float a[32] = {{{input}}};
float b[32] = {{{input}}};
float p[32] = {{{input}}};
float __pm c[{nc}] = {{{coef}}};
float za[{nz}], zb[{nz}], zp[{nz}];
int main(void) {{
    sharc_biquad_trans_pm_f(a,c,za,32,{sections});
    sharc_biquad_trans_pm_f(b,c,zb,0,{sections});
    sharc_biquad_trans_pm_f(b,c,zb,1,{sections});
    sharc_biquad_trans_pm_f(b+1,c,zb,6,{sections});
    sharc_biquad_trans_pm_f(b+7,c,zb,25,{sections});
    sharc_biquad_paired_pm_f(p,c,zp,0,{sections});
    sharc_biquad_paired_pm_f(p,c,zp,1,{sections});
    sharc_biquad_paired_pm_f(p+1,c,zp,31,{sections});
    return 1234;
}}
"#,
        input = values(input),
        nc = packed.len(),
        coef = values(&packed),
        nz = (sections * 2).max(1)
    )
}

// TRLC-LINKS: REQ-TC-061
/// Runs `source` with `flags`; its outputs must agree with each other and with `want`.
fn check_cascade(source: &str, sections: usize, (want, flags): (&[f32], [&str; 2])) {
    let opts = sharc_cc::driver::parse_args(&flags.map(String::from)).unwrap();
    let (code, _, machine, exe) =
        simrun::run_c_program_opts(&[("audio.c", source), ("dsp.c", libsharc_rt::DSP_C)], &opts)
            .unwrap();
    assert_eq!(code, 1234);
    let read = |name: &str, n: usize| {
        if n == 0 {
            return Vec::new();
        }
        let addr = exe
            .symbols
            .iter()
            .find(|s| s.name == format!("_{name}"))
            .unwrap()
            .value;
        (0..n)
            .map(|i| machine.read_dm32(addr + i as u32).unwrap())
            .collect::<Vec<_>>()
    };
    assert_eq!(read("a", 32), read("b", 32), "block continuity {flags:?}");
    assert_eq!(read("za", sections * 2), read("zb", sections * 2));
    assert_eq!(read("a", 32), read("p", 32), "paired output {flags:?}");
    let mut paired = read("za", sections * 2);
    for pair in paired.chunks_exact_mut(4) {
        pair.swap(1, 2);
    }
    assert_eq!(paired, read("zp", sections * 2), "paired state {flags:?}");
    for (i, (bits, expected)) in read("a", 32).iter().zip(want).enumerate() {
        let got = f32::from_bits(*bits);
        assert!(
            (got - expected).abs() < 2e-6,
            "{flags:?} sections={sections} i={i}: {got} != {expected}"
        );
    }
}

// TRLC-LINKS: REQ-TC-061
#[test]
fn paired_pm_cascade_streaming() {
    let input: Vec<f32> = (0..32)
        .map(|i| ((i * 13 % 29) as f32 - 14.0) / 16.0)
        .collect();
    for sections in 0..=5 {
        let mut want = input.clone();
        for s in 0..sections {
            direct_form_1(section(s), &mut want);
        }
        let source = cascade_source(&input, sections);
        for flags in [
            ["-mcpu=adsp-21371", "-O2"],
            ["-mcpu=adsp-21371", "-Os"],
            ["-mcpu=adsp-21489", "-O2"],
            ["-mcpu=adsp-21489", "-Os"],
        ] {
            check_cascade(&source, sections, (&want, flags));
        }
    }
}

// TRLC-LINKS: REQ-TC-061
#[test]
fn vectors_window_and_df2() {
    let source = r#"
#include <sharc_dsp.h>
float a[5]={1,2,3,4,5}, b[5]={5,4,3,2,1}, w[18];
float c[5]={0.5f,0.25f,0.125f,-0.25f,0.125f};
float x[5]={1,0,0,0,0}, y[5], z[2];
int main(void) {
    sharc_vec_add_f(a,b,a,5);
    sharc_vec_sub_f(a,b,b,5);
    sharc_vec_mul_f(a,b,a,5);
    sharc_vec_scale_f(a,0.5f,a,5);
    sharc_vec_offset_f(a,-1.0f,a,5);
    sharc_vec_scale_f(a,9.0f,a,0);
    sharc_window_hann_f(w,2,9);
    sharc_biquad_df2_f(x,y,5,c,z,1);
    return 1234;
}
"#;
    let (code, _, machine, exe) =
        simrun::run_c_program(&[("audio.c", source), ("dsp.c", libsharc_rt::DSP_C)]).unwrap();
    assert_eq!(code, 1234);
    let read = |name: &str, i: usize| {
        let addr = exe
            .symbols
            .iter()
            .find(|s| s.name == format!("_{name}"))
            .unwrap()
            .value;
        f32::from_bits(machine.read_dm32(addr + i as u32).unwrap())
    };
    for i in 0..5 {
        assert_eq!(read("a", i), 3.0 * (i + 1) as f32 - 1.0);
    }
    for i in 0..9 {
        let expected = 0.5 - 0.5 * (2.0 * std::f64::consts::PI * i as f64 / 8.0).cos();
        assert!((f64::from(read("w", 2 * i)) - expected).abs() < 1e-6);
        assert_eq!(read("w", 2 * i + 1), 0.0);
    }
    let expected = [0.5, 0.375, 0.15625, -0.0078125, -0.021484375];
    for (i, y) in expected.iter().enumerate() {
        assert_eq!(read("y", i), *y);
    }
}
