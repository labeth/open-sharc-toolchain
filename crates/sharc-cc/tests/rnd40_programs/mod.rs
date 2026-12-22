// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The C programs of `tests/rnd40_sim.rs`: loops and branches of `float` and `__f40`.

/// What every program sees: its inputs, set by [`INIT`], and its results.
pub const HEAD: &str = r#"
#define N 48
extern float a[N], b[N];
extern __f40 xa[N], xb[N], res[N];
extern int n;
"#;

/// The inputs' definitions and values.
pub const INIT: &str = r#"
#define N 48
float a[N], b[N];
__f40 xa[N], xb[N], res[N];
int n;
void bench_init(void)
{
    n = N;
    for (int i = 0; i < N; i++) {
        a[i] = 1.0f / (float)(i + 3) - 0.11f;
        b[i] = 0.7f - 1.0f / (float)(2 * i + 7);
        xa[i] = (__f40)a[i] * 1.1w;
        xb[i] = (__f40)b[i] + 0.3w;
    }
}
"#;

/// The programs: name, whether every float operation of its loops is a 40-bit one, and the
/// code with `run`, whose results go to `res`.
pub const PROGRAMS: &[(&str, bool, &str)] = &[
    ("dot", true, "
void run(void) { __f40 s = 0.0w; for (int i = 0; i < n; i++) s += (__f40)a[i] * (__f40)b[i]; res[0] = s; }"),
    ("dot of 40-bit arrays", true, "
void run(void) { __f40 s = 0.0w; for (int i = 0; i < n; i++) s += xa[i] * xb[i]; res[0] = s; }"),
    ("biquad", true, BIQUAD),
    ("gain", true, "
void run(void) { __f40 g = xa[1]; for (int i = 0; i < n; i++) res[i] = (__f40)a[i] * g; }"),
    ("float gain", true, "
static float fo[N];
void run(void) { __f40 g = xa[1]; for (int i = 0; i < n; i++) fo[i] = (float)((__f40)a[i] * g);
  for (int i = 0; i < n; i++) res[i] = fo[i]; }"),
    ("nested", true, "
void run(void) { __f40 s = 0.0w, k = xa[2];
  for (int i = 0; i < n; i++) { for (int j = 0; j < 7; j++) s = s * k + (__f40)b[j]; s += (__f40)a[i]; res[i] = s; } }"),
    ("nested, float outside", false, "
void run(void) { float t = 0.3f; __f40 k = xa[2];
  for (int i = 0; i < n; i++) { __f40 s = t; for (int j = 0; j < i; j++) s = s * k + (__f40)b[j];
    t = t * a[i] + b[i]; res[i] = s + (__f40)t; } }"),
    ("mixed", false, "
void run(void) { __f40 s = 0.0w; float t = 0.0f;
  for (int i = 0; i < n; i++) { float p = a[i] * b[i] + t; t = p * 0.77f; s += (__f40)p * (__f40)b[i]; }
  res[0] = s; res[1] = t; }"),
    ("interleaved", false, "
void run(void) { __f40 s = 0.1w, u = 0.2w; float t = 0.3f, v = 0.4f;
  for (int i = 0; i < n; i++) { t = t * b[i] + a[i]; s = s * xb[i] + xa[i]; v = v * a[i] + b[i]; u = u * xa[i] + xb[i]; }
  res[0] = s; res[1] = t; res[2] = u; res[3] = v; }"),
    ("calls", false, "
__attribute__((noinline)) static float f(float x) { return x * 0.9f + 0.01f; }
__attribute__((noinline)) static __f40 w(__f40 x) { return x * 0.9w + 0.01w; }
void run(void) { __f40 s = 0.0w;
  for (int i = 0; i < n; i++) { s = s * 0.5w + (__f40)f(a[i]); if (i & 1) s = w(s) * 1.1w; res[i] = s; } }"),
    ("divisions", false, "
void run(void) { __f40 s = 0.0w; float t = 0.0f;
  for (int i = 0; i < n; i++) { s = s + xa[i] / (xb[i] + 1.0w); t = t + a[i] / (b[i] + 1.0f); res[i] = s + (__f40)t; } }"),
    ("break and continue", true, "
void run(void) { __f40 s = 0.0w; int i;
  for (i = 0; i < n; i++) { __f40 x = a[i]; if (x < -0.05w) continue; s = s + x * x; if (s > 0.09w) break; }
  res[0] = s; res[1] = (__f40)i; }"),
    ("early return", false, "
__attribute__((noinline)) static float find(float lim) { __f40 s = 0.0w; float t = 1.0f;
  for (int i = 0; i < n; i++) { s = s + xa[i] * 0.25w; if (s > (__f40)lim) return t * 1.1f; t = t * b[i]; }
  return (float)s; }
void run(void) { for (int i = 0; i < 8; i++) res[i] = find((float)i * 0.03f); }"),
    ("arms of either type", false, "
void run(void) { __f40 s = 0.0w; float t = 0.0f;
  for (int i = 0; i < n; i++) { if (a[i] > 0.0f) { t = t * 0.9f; t = t + a[i]; } else { s = s * 0.9w; s = s - xa[i]; } }
  res[0] = s; res[1] = t; }"),
    ("cold float arm", false, "
void run(void) { __f40 s = 0.0w; float t = 1.0f;
  for (int i = 0; i < n; i++) { s = s * 0.9w + xa[i]; if (i == 40) { t = t * a[i]; t = t + b[i]; } }
  res[0] = s; res[1] = t; }"),
    ("volatile", true, "
static volatile float va; static volatile __f40 vx;
void run(void) { __f40 s = 0.0w;
  for (int i = 0; i < n; i++) { va = a[i]; s = s * 0.9w + (__f40)va; vx = s; s = s + vx * 0.1w; }
  res[0] = s; }"),
    ("float moves in 40-bit code", true, "
void run(void) { __f40 s = 0.0w; float m = 0.0f;
  for (int i = 0; i < n; i++) { float x = a[i]; m = x > m ? x : m; s = s * 0.9w + (__f40)x; }
  res[0] = s; res[1] = m; }"),
];

const BIQUAD: &str = "
void run(void) {
  __f40 b0 = 0.2w, b1 = 0.35w, b2 = 0.15w, a1 = -0.6w, a2 = 0.25w, z1 = 0.0w, z2 = 0.0w;
  static float y[N];
  for (int i = 0; i < n; i++) {
    __f40 x = a[i], r = b0 * x + z1;
    z1 = b1 * x - a1 * r + z2;
    z2 = b2 * x - a2 * r;
    y[i] = (float)r;
  }
  res[0] = z1; res[1] = z2;
  for (int i = 2; i < N; i++) res[i] = y[i];
}";

/// The sources of a program that runs `programs` one after another: `out` holds the 48 results
/// (two words each) of every one.
pub fn sources(programs: &[(&str, bool, &str)]) -> Vec<(String, String)> {
    let (mut calls, mut decls) = (String::new(), String::new());
    let mut out = Vec::new();
    for (k, (_, _, code)) in programs.iter().enumerate() {
        out.push((
            format!("{HEAD}#define run run_{k}\n{code}\n"),
            format!("p{k}.c"),
        ));
        decls += &format!("void run_{k}(void);\n");
        calls += &format!("    run_{k}(); keep(out + {k} * N);\n");
    }
    let main = format!(
        "{INIT}{decls}__f40 out[{} * N];
static void keep(__f40 *to) {{ for (int i = 0; i < N; i++) {{ to[i] = res[i]; res[i] = 0.0w; }} }}
void bench_run(void)\n{{\n{calls}}}\n",
        programs.len()
    );
    out.push((main, "main_all.c".into()));
    out
}
