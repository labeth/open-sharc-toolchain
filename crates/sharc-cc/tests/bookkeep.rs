// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Bookkeeping rewrites of Faust-style sample loops (research asm-ref/trk/GAP2.md rows E, F;
//! ADR-TC-BOOKKEEP-VALUES): negated products with a constant (`-(0.3f * e)`), selects with a
//! zero arm (`c ? x : 0`, `c ? 0 : x`, integer and float), compares used in later blocks
//! (a crossing flag that guards a region and is tested again after it) and repeated
//! constants. The unoptimised interpreter, mirsim and the `sharc` simulator agree at `-O2`,
//! `-Os` and with `-ffast-math`, over NaN, infinities, signed zeros and denormals.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
#define N 12
volatile float vf[N] = {0.5f, -0.25f, 0.0f, -0.0f, 1.0f, 0.0f, -3.0f, 0.0f / 0.0f,
                        1.0f / 0.0f, -1.0f / 0.0f, 3e38f, 0.0f};
/* Denormal encodings for elements 5 and 11 (a literal that small is zero). */
volatile unsigned vd[2] = {0x000116c2u, 0x800116c2u};
volatile int vi[N] = {3, -1, 0, 0, 7, 1, -2147483647 - 1, 2147483647, 5, -5, 1, 0};
int iout[8 * N];
float fout[8 * N];
float bf[N];
int bi[N];
float st[4];
int ist[4];

/* One band of a zero-crossing tracker: armed flag, counter, crossing flag tested in the
   event region and again after it. */
int band(float y, float yp, float e, int k)
{
    int t = (y > 0.0f) * ist[0] * (yp <= 0.0f);
    int nt = 1 - t;
    ist[0] = (y < -(0.3f * e)) ? 1 : ist[0] * nt;
    int c = t != 0;
    int cnt = nt * (ist[1] + 1);
    ist[1] = cnt;
    if (c) {
        st[0] = yp / (yp - y + (float)(yp == y));
        ist[2] = ist[2] + k;
    }
    float l = st[0] * 1.6f;
    int g = (e > 0.01f) * ((float)cnt < l);
    if (c)
        st[1] = st[1] + y;
    return g + (c ? 4 : 0) + (cnt > 2 ? 0 : 8);
}

float fsel(float a, float b, float x)
{
    float p = a < b ? x : 0.0f;
    float q = a > 0.0f ? 0.0f : x;
    float r = -(x * 0.75f) + -(2.5f * a);
    return p + q * 2.0f + r;
}

int isel(int a, int b, int x)
{
    int p = a < b ? x : 0;
    int q = a != 0 ? 0 : x;
    return p * 3 + q;
}

int main(void)
{
    for (int k = 0; k < N; k++) {
        bf[k] = vf[k];
        bi[k] = vi[k];
    }
    for (int k = 0; k < 2; k++) {
        union { unsigned u; float f; } d;
        d.u = vd[k];
        bf[5 + 6 * k] = d.f;
    }
    ist[0] = 1;
    int o = 0, p = 0;
    for (int r = 0; r < 4; r++)
        for (int i = 0; i < N; i++) {
            iout[o++] = band(bf[i], bf[(i + r + 1) % N], bf[(i * 5 + r) % N], i);
            iout[o++] = isel(bi[i], bi[(i + r) % N], bi[(i * 7 + r) % N]);
            fout[p++] = fsel(bf[i], bf[(i + r) % N], bf[(i * 7 + r) % N]);
            fout[p++] = st[0] + st[1];
        }
    return 5;
}
"#;

const NI: u32 = 8 * 12;
const NF: u32 = 8 * 12;

/// The program's outputs in the reference interpreter (unoptimised IR).
fn interp() -> (Vec<u32>, Vec<u32>) {
    let tu = cfront::parse(SRC, "bk.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 50_000_000;
    it.call("_main", &[]).unwrap();
    (
        it.read_global("_iout", NI).unwrap(),
        it.read_global("_fout", NF).unwrap(),
    )
}

/// The outputs in mirsim (`-O2`).
fn mirsim() -> (Vec<u32>, Vec<u32>) {
    let m = sharc_cc::c_to_sir(SRC, "bk.c", &Opts::default()).unwrap();
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    s.fuel = 50_000_000;
    s.call("_main", &[], &[]).unwrap();
    (
        s.read_global("_iout", NI).unwrap(),
        s.read_global("_fout", NF).unwrap(),
    )
}

// TRLC-LINKS: REQ-TC-310, REQ-TC-312, REQ-TC-313, REQ-TC-314
#[test]
fn bookkeeping_rewrites_agree_with_the_interpreter() {
    let want = interp();
    assert_eq!(mirsim(), want, "mirsim");
    let fast = Opts {
        fast_math: true,
        ..Default::default()
    };
    let size = Opts {
        opt_size: true,
        ..Default::default()
    };
    for (name, o) in [
        ("-O2", Opts::default()),
        ("-Os", size),
        ("-ffast-math", fast),
    ] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("bk.c", SRC)], &o).unwrap();
        assert_eq!(code, 5, "{}", name);
        let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
        let rd = |n: &str, len: u32| -> Vec<u32> {
            (0..len).map(|k| s.read_dm32(sym(n) + k).unwrap()).collect()
        };
        // -ffast-math may reassociate sums; this program has none it may change.
        assert_eq!((rd("_iout", NI), rd("_fout", NF)), want, "{}", name);
    }
}

/// The body of function `f` in `asm`.
fn body<'a>(asm: &'a str, f: &str) -> &'a str {
    let start = asm.find(&format!("{}:", f)).unwrap();
    let b = &asm[start..];
    let end = b[1..].find("\n_").map_or(b.len(), |e| e + 1);
    &b[..end]
}

/// Selects with a zero arm clear a register under the condition instead of loading 0, and
/// a negated product by a constant is one multiply.
// TRLC-LINKS: REQ-TC-310, REQ-TC-312
#[test]
fn zero_arms_clear_and_negated_products_fold() {
    let asm = sharc_cc::driver::to_asm(SRC, "bk.c", &Opts::default()).unwrap();
    let f = body(&asm, "_fsel");
    assert!(f.contains("XOR"), "{}", f);
    assert!(!f.contains("= -F"), "{}", f);
    let i = body(&asm, "_isel");
    assert!(i.contains("XOR"), "{}", i);
}

/// A pointer select with a null arm is not cleared by XOR: the pointer lives in an I
/// register, which has no XOR (`IF NE I4 = I4 XOR I4` did not assemble).
// TRLC-LINKS: REQ-TC-312
#[test]
fn null_pointer_arm_assembles() {
    let src = r#"
void put(int c);
void show(const int *cls)
{
    const char *w = 0;
    if (cls[0] == 2)
        w = "inf";
    else if (cls[0] == 3)
        w = "nan";
    else if (cls[0] == 0)
        w = "0";
    if (w) {
        for (; *w; w++)
            put(*w);
    }
}
"#;
    let o = Opts {
        opt_size: true,
        ..Default::default()
    };
    let asm = sharc_cc::driver::to_asm(src, "np.c", &o).unwrap();
    assert!(!asm.contains("I4 XOR") && !asm.contains(" XOR I"), "{asm}");
    sharc_cc::driver::assemble(&asm, "np.s", &o).unwrap();
}
