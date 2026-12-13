// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! If-converted loop bodies (sir `if_convert`, conditional compute and shared compares in
//! isel, flag groups in the modulo scheduler): clamps, a ring position wrap, a two-value
//! diamond, a conditional multiply-accumulate and an integer select chain. The interpreter
//! (unoptimised IR), mirsim and the `sharc` simulator agree at `-O2`, `-Os` and
//! `-ffast-math`; the clamp and wrap loops become branch-free hardware loops.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
#define N 24
volatile float vin[N] = {0.5f, -0.25f, 3.0f, -4.0f, 0.0f, -0.0f, 1.0f, -1.0f,
                         2.5f, -2.5f, 0.75f, 7.0f, -9.0f, 1.5f, 0.125f, -0.5f,
                         6.0f, -6.0f, 0.99f, -0.99f, 1.01f, -1.01f, 100.0f, -100.0f};
volatile int inv[N] = {3, -1, 4, 1, -5, 9, 2, -6, 5, 3, -5, 8, 9, 7, 9, 3,
                       -20, 20, 0, 1, -1, 31, 32, -32};
float fout[4 * N];
int iout[4 * N];
float buf[N];
int ibuf[N];

void clamp_loop(float *o, const float *x, int n, float t)
{
    for (int k = 0; k < n; k++) {
        float v = x[k];
        v = v > t ? t : v;
        v = v < -t ? -t : v;
        o[k] = v;
    }
}

int wrap_loop(int *o, int n, int len, int p)
{
    for (int k = 0; k < n; k++) {
        p = p + 1;
        if (p == len)
            p = 0;
        o[k] = p;
    }
    return p;
}

float diamond_loop(float *o, const float *x, int n)
{
    float s = 0.0f, g = 1.0f;
    for (int k = 0; k < n; k++) {
        float v = x[k];
        if (v < 0.0f) {
            g = g * 0.5f;
            s = s - v;
        } else {
            g = g + 0.25f;
            s = s + v * g;
        }
        o[k] = s;
    }
    return g;
}

float cond_mac(const float *x, int n)
{
    float s = 0.0f;
    for (int k = 0; k < n; k++)
        s = x[k] > 1.0f ? s + x[k] * 2.0f : s;
    return s;
}

int int_chain(int *o, const int *x, int n)
{
    int c = 0;
    for (int k = 0; k < n; k++) {
        int v = x[k];
        v = v > 7 ? 7 : v;
        v = v < -7 ? -7 : v;
        c = v == 0 ? c + 1 : c;
        o[k] = v ^ (c << 4);
    }
    return c;
}

int main(void)
{
    for (int k = 0; k < N; k++) {
        buf[k] = vin[k];
        ibuf[k] = inv[k];
    }
    clamp_loop(fout, buf, N, 1.0f);
    iout[0] = wrap_loop(iout + 1, N, 5, 2);
    fout[N] = diamond_loop(fout + N + 1, buf, N - 1);
    fout[2 * N] = cond_mac(buf, N);
    iout[2 * N] = int_chain(iout + 2 * N + 1, ibuf, N - 1);
    return 5;
}
"#;

fn interp() -> (Vec<u32>, Vec<u32>) {
    let tu = cfront::parse(SRC, "ic.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 10_000_000;
    it.call("_main", &[]).unwrap();
    (
        it.read_global("_fout", 96).unwrap(),
        it.read_global("_iout", 96).unwrap(),
    )
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070, REQ-TC-207
#[test]
fn if_converted_loops_agree() {
    let want = interp();
    {
        let m = sharc_cc::c_to_sir(SRC, "ic.c", &Opts::default()).unwrap();
        let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
        let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
        s.fuel = 10_000_000;
        s.call("_main", &[], &[]).unwrap();
        let got = (
            s.read_global("_fout", 96).unwrap(),
            s.read_global("_iout", 96).unwrap(),
        );
        assert_eq!(got, want, "mirsim");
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
        (
            "-ffast-math",
            Opts {
                fast_math: true,
                ..Default::default()
            },
        ),
    ] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("ic.c", SRC)], &o).unwrap();
        assert_eq!(code, 5, "{}", name);
        let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
        let rd = |n: &str, len: u32| -> Vec<u32> {
            (0..len).map(|k| s.read_dm32(sym(n) + k).unwrap()).collect()
        };
        assert_eq!((rd("_fout", 96), rd("_iout", 96)), want, "{}", name);
    }
}

/// The clamp and ring-wrap loops have no conditional jump left: their bodies are one block,
/// a hardware loop the modulo scheduler may pipeline.
// TRLC-LINKS: REQ-TC-052
#[test]
fn clamp_and_wrap_are_branch_free() {
    let asm = sharc_cc::driver::to_asm(SRC, "ic.c", &Opts::default()).unwrap();
    for f in ["_clamp_loop", "_wrap_loop"] {
        let start = asm.find(&format!("{}:", f)).unwrap();
        let body = &asm[start..];
        let end = body[1..].find("\n_").map_or(body.len(), |e| e + 1);
        let body = &body[..end];
        assert!(body.contains("DO "), "{} has no DO loop:\n{}", f, body);
        // Guards in front of a loop (trip count, a SIMD pairing's checks) may branch; no
        // hardware loop body may.
        let inside = loop_bodies(body)
            .iter()
            .flatten()
            .filter(|l| l.contains("IF ") && l.contains("JUMP"))
            .count();
        assert_eq!(inside, 0, "{}:\n{}", f, body);
    }
}

// TRLC-LINKS: REQ-TC-052
/// The lines of each hardware loop of `asm`: from its `DO .. UNTIL` to the instruction after
/// its end label (the last of the body).
fn loop_bodies(asm: &str) -> Vec<Vec<&str>> {
    let lines: Vec<&str> = asm.lines().collect();
    let mut out = Vec::new();
    for (k, l) in lines.iter().enumerate() {
        let Some(label) = l.split("DO ").nth(1).and_then(|r| r.split(' ').next()) else {
            continue;
        };
        let end = lines[k..]
            .iter()
            .position(|m| m.trim() == format!("{label}:"))
            .map_or(lines.len(), |e| (k + e + 2).min(lines.len()));
        out.push(lines[k + 1..end].to_vec());
    }
    out
}
