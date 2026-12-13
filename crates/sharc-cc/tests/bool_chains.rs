// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Bool arithmetic and branch layout: Faust-style products of compares (`(a < b) * (c > d)`,
//! `1 - c`, `x * c`, `(p * q) != 0`, `(float)(a < b)`), which sir `bool_arith` turns into
//! `i1` logic and isel into flag chains, over every compare kind with NaN, infinities and
//! signed zeros; and hand-written `&&` chains and if/else joins in loops (sharc-cc
//! `branch`). The interpreter (unoptimised IR), mirsim and the `sharc` simulator agree at
//! `-O2` and `-Os`, with the branch layout on.

mod simrun;

use sharc_cc::driver::Opts;

const SRC: &str = r#"
#define N 12
volatile float vf[N] = {0.5f, -0.25f, 0.0f, -0.0f, 1.0f, 1.0f, -3.0f, 0.0f / 0.0f,
                        1.0f / 0.0f, -1.0f / 0.0f, 2.0f, 0.0f / 0.0f};
volatile int vi[N] = {3, -1, 0, 0, 7, 7, -2147483647 - 1, 2147483647, 5, -5, 1, 0};
int iout[16 * N * N];
float fout[4 * N * N];
float bf[N];
int bi[N];

int fprod(float a, float b, float c)
{
    int r = 0;
    r = r + r + (a < b) * (b > c);
    r = r + r + (a <= b) * (1 - (b >= c));
    r = r + r + ((a == b) * (b != c) != 0);
    r = r + r + (((a < c) * (c < b) * (a != a)) == 0);
    r = r + r + ((1 - (a > b)) * (1 - (b < c)));
    return r;
}

int iprod(int a, int b, int c, int cnt)
{
    int t = (a > 0) * (b <= 0) * (c != a);
    int nc = 1 - t;
    return nc * (cnt + 1) + ((a < b) * (a >= c)) * 16 + ((a == b) | (b > c)) * 64;
}

float fsel(float a, float b, float x)
{
    float g = (float)(a < b);
    float h = ((a > b) * (b > 0.0f) != 0) ? x : -x;
    return g * 3.0f + h;
}

/* Hand C: && chains in a loop, an if/else join and a rare call. */
int ext(int v);
int chain_loop(const int *x, const float *f, int n, float th)
{
    int sel = -1, cnt = 0;
    for (int k = 0; k < n; k++) {
        cnt++;
        if (sel < 0 && x[k] > 0 && f[k] < th && (float)cnt < 2.5f * f[k])
            sel = k;
        if (x[k] == 7)
            cnt = ext(cnt);
        else if (x[k] < 0)
            cnt += 2;
        else
            cnt -= 1;
    }
    return sel * 100 + cnt;
}
int ext(int v) { return v * 3 + 1; }

int main(void)
{
    for (int k = 0; k < N; k++) {
        bf[k] = vf[k];
        bi[k] = vi[k];
    }
    int o = 0;
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++) {
            iout[o++] = fprod(bf[i], bf[j], bf[(i + j) % N]);
            iout[o++] = iprod(bi[i], bi[j], bi[(i + j) % N], j);
            fout[i * N + j] = fsel(bf[i], bf[j], bf[(i * j) % N]);
        }
    iout[o++] = chain_loop(bi, bf, N, 1.5f);
    iout[o++] = chain_loop(bi + 1, bf + 2, N - 2, 0.75f);
    return 5;
}
"#;

const NI: u32 = 2 * 12 * 12 + 2;
const NF: u32 = 12 * 12;

fn interp() -> (Vec<u32>, Vec<u32>) {
    let tu = cfront::parse(SRC, "bc.c", &cfront::Options::default()).unwrap();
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

// TRLC-LINKS: REQ-TC-052, REQ-TC-133, REQ-TC-134
#[test]
fn bool_products_and_branch_chains_agree() {
    let want = interp();
    {
        let m = sharc_cc::c_to_sir(SRC, "bc.c", &Opts::default()).unwrap();
        let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
        let mut s = sharc_cc::mirsim::Sim::new(&lm, &funcs);
        s.fuel = 50_000_000;
        s.call("_main", &[], &[]).unwrap();
        let got = (
            s.read_global("_iout", NI).unwrap(),
            s.read_global("_fout", NF).unwrap(),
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
    ] {
        let (code, _, s, exe) = simrun::run_c_program_opts(&[("bc.c", SRC)], &o).unwrap();
        assert_eq!(code, 5, "{}", name);
        let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
        let rd = |n: &str, len: u32| -> Vec<u32> {
            (0..len).map(|k| s.read_dm32(sym(n) + k).unwrap()).collect()
        };
        assert_eq!((rd("_iout", NI), rd("_fout", NF)), want, "{}", name);
    }
}

/// The products of compares need no multiply, and `1 - c` no subtraction from 1.
// TRLC-LINKS: REQ-TC-134
#[test]
fn bool_products_have_no_multiplies() {
    let asm = sharc_cc::driver::to_asm(SRC, "bc.c", &Opts::default()).unwrap();
    for f in ["_fprod", "_iprod"] {
        let start = asm.find(&format!("{}:", f)).unwrap();
        let body = &asm[start..];
        let end = body[1..].find("\n_").map_or(body.len(), |e| e + 1);
        let body = &body[..end];
        // iprod's `* 16` and `* 64` are shifts or a multiply by a constant; no `R * R (SSI)`
        // of two compare results.
        let muls = body.lines().filter(|l| l.contains("(SSI)")).count();
        assert!(muls <= 2, "{}:\n{}", f, body);
    }
}

/// `IF cc JUMP L1; JUMP L2; L1:` (no delay slots).
fn skips_a_jump(w: &[&str]) -> bool {
    fn target(l: &str) -> Option<&str> {
        l.split("JUMP ")
            .nth(1)
            .map(|t| t.trim_end_matches(';').trim())
    }
    let plain = |l: &str| l.contains("JUMP") && !l.contains("(DB)");
    let cond = w[0].starts_with("IF ") && plain(w[0]);
    let uncond = w[1].starts_with("JUMP .") && plain(w[1]);
    let lands = target(w[0]).is_some_and(|t| w[2] == format!("{}:", t));
    [cond, uncond, lands].iter().all(|x| *x)
}

/// No conditional jump skips only an unconditional one.
// TRLC-LINKS: REQ-TC-133
#[test]
fn no_jump_over_jump() {
    let asm = sharc_cc::driver::to_asm(SRC, "bc.c", &Opts::default()).unwrap();
    let lines: Vec<&str> = asm.lines().map(str::trim).collect();
    for w in lines.windows(3) {
        assert!(!skips_a_jump(w), "{:?}", w);
    }
}
