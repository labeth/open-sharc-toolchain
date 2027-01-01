// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* libsharc-rt DSP kernels in portable C for sharc-cc (CHAR_BIT = 32: every element below
 * is one 32-bit word). Fixed-point kernels accumulate in the 80-bit multiplier register
 * (PGR 3-14) through the __builtin_mac family; float kernels use SHARC single precision. */

#include <stdfix.h>

// TRLC-LINKS: REQ-TC-061
/* Elementary vector algebra; exact input/output aliasing is supported, partial overlap
 * is not. Nonpositive lengths access no storage. No restrict: mixer calls are in place. */
void sharc_vec_add_f(const float *a, const float *b, float *out, int n)
{
    int i;
    for (i = 0; i < n; ++i) out[i] = a[i] + b[i];
}

// TRLC-LINKS: REQ-TC-061
void sharc_vec_sub_f(const float *a, const float *b, float *out, int n)
{
    int i;
    for (i = 0; i < n; ++i) out[i] = a[i] - b[i];
}

// TRLC-LINKS: REQ-TC-061
void sharc_vec_mul_f(const float *a, const float *b, float *out, int n)
{
    int i;
    for (i = 0; i < n; ++i) out[i] = a[i] * b[i];
}

// TRLC-LINKS: REQ-TC-061
void sharc_vec_scale_f(const float *a, float gain, float *out, int n)
{
    int i;
    for (i = 0; i < n; ++i) out[i] = a[i] * gain;
}

// TRLC-LINKS: REQ-TC-061
void sharc_vec_offset_f(const float *a, float offset, float *out, int n)
{
    int i;
    for (i = 0; i < n; ++i) out[i] = a[i] + offset;
}

/* Transposed direct form II with additive feedback and paired-section PM taps:
 * [b0(s), b0(s+1), b1(s), b1(s+1), b2(s), b2(s+1), f1(s), f1(s+1),
 * f2(s), f2(s+1)]. An unpaired final section is contiguous [b0,b1,b2,f1,f2].
 * State is [z1,z2] per section; f1=-a1, f2=-a2. Derived from the difference
 * equation y=b0*x+z1, z1'=b1*x+f1*y+z2, z2'=b2*x+f2*y.
 * The original sharc_biquad_f below intentionally retains its different API. */
#if defined(__SHARC__) && !defined(__SHARC_PLUS__)
/* PGR 4-70, 9-22: keep the five multiplications in parallel with the
 * four ordered additions and sample transfers. Prime x and b0*x, then
 * drain the last sample separately: no speculative load beyond the block.
 * The two scalar cursors also work for external memory. */
// Assembly implementation of the REQ-TC-061 paired PM biquad.
#define BT_ENTER(label) \
"    R0 = DM(1, I6);\n" \
"    R1 = DM(2, I6);\n" \
"    R2 = MIN(R0, R1), I13 = R12;\n" \
"    R2 = PASS R2, I12 = R4;\n" \
"    IF LE JUMP " label "_return;\n" \
"    R2 = I5;\n" \
"    DM(I7, M7) = R2;\n" \
"    DM(I7, M7) = R3;\n" \
"    DM(I7, M7) = R5;\n" \
"    DM(I7, M7) = R6;\n" \
"    DM(I7, M7) = R7;\n" \
"    R7 = R0 - 1, DM(I7, M7) = R9;\n" \
"    R2 = 0xfffffffe;\n" \
"    M4 = 2;\n" \
"    DM(I7, M7) = R11;\n" \
"    R11 = R1 AND R2, DM(I7, M7) = R13;\n" \
"    DM(I7, M7) = R14;\n" \
"    DM(I7, M7) = R15;\n" \
"    I5 = R8;\n" \
"    LCNTR = R1, DO " label "_section UNTIL LCE;\n" \
"    R11 = R11 - 1, I4 = I12;\n" \
"    IF LT M4 = M6;\n"
/* R11 goes negative only for the unpaired tail. After four stride-two
 * reads the last tap steps -7 to lane B or +1 to the next pair. BTST
 * selects the step via SZ, independently of the single-sample AZ test.
 * Both paths finish the first sample's sum in the branch delay slot. */
#define BT_SAMPLES(label) \
"    R15 = PASS R7, R1 = DM(I5, M4);\n" \
"    F8 = F0 * F4, R2 = DM(I5, M4);\n" \
"    R6 = DM(I5, M4);\n" \
"    IF SZ R5 = DM(I5, 1);\n" \
"    IF EQ JUMP " label "_drain (DB);\n" \
"    IF NOT SZ R5 = DM(I5, -7);\n" \
"    F9 = F1 * F4, F3 = F8 + F12;\n" \
"    LCNTR = R7, DO (PC, 5) UNTIL LCE;\n" \
"    F14 = F3 * F6, DM(I4, M6) = R3;\n" \
"    F15 = F2 * F4, F8 = F9 + F14;\n" \
"    F9 = F3 * F5, F12 = F8 + F13, R4 = DM(I4, M5);\n" \
"    F8 = F0 * F4, F13 = F9 + F15;\n" \
"    F9 = F1 * F4, F3 = F8 + F12;\n" \
label "_drain:\n" \
"    F14 = F3 * F6, DM(I4, M6) = R3;\n" \
"    F15 = F2 * F4, F8 = F9 + F14;\n" \
"    F9 = F3 * F5, F12 = F8 + F13;\n"
#define BT_LEAVE(label) \
"    R2 = DM(-2, I6);\n" \
"    I5 = R2;\n" \
"    R3 = DM(-3, I6);\n" \
"    R5 = DM(-4, I6);\n" \
"    R6 = DM(-5, I6);\n" \
"    R7 = DM(-6, I6);\n" \
"    R9 = DM(-7, I6);\n" \
"    R11 = DM(-8, I6);\n" \
"    I12 = DM(-1, I6);\n" \
"    R13 = DM(-9, I6);\n" \
"    R14 = DM(-10, I6);\n" \
"    JUMP (M14, I12) (DB);\n" \
"    R15 = DM(-11, I6);\n" \
"    RFRAME;\n" \
label "_return:\n" \
"    I12 = DM(-1, I6);\n" \
"    JUMP (M14, I12) (DB);\n" \
"    NOP;\n" \
"    RFRAME;\n"
asm(
"    .global _sharc_biquad_trans_pm_f;\n"
"    .type _sharc_biquad_trans_pm_f, @function;\n"
"_sharc_biquad_trans_pm_f:\n"
BT_ENTER(".L_bt")
"    R12 = PM(I13, M14);\n"
"    BTST R11 BY 0, R4 = DM(I4, M5);\n"
"    R0 = DM(I5, M4), R13 = PM(I13, M15);\n"
BT_SAMPLES(".L_bt")
"    F13 = F9 + F15, PM(I13, M14) = R12;\n"
".L_bt_section: PM(I13, M14) = R13;\n"
BT_LEAVE(".L_bt")
"    .size _sharc_biquad_trans_pm_f, . - _sharc_biquad_trans_pm_f;\n"
);
/* Paired delays: z2 is two words beyond z1 except in the odd tail.
 * From z2A step back to z1B; from z2B advance to the next pair. */
asm(
"    .global _sharc_biquad_paired_pm_f;\n"
"    .type _sharc_biquad_paired_pm_f, @function;\n"
"_sharc_biquad_paired_pm_f:\n"
"    M12 = 2;\n"
BT_ENTER(".L_bp")
"    IF LT M12 = M14;\n"
"    BTST R11 BY 0, R4 = DM(I4, M5);\n"
"    R0 = DM(I5, M4), R12 = PM(I13, M13);\n"
"    R13 = PM(M12, I13);\n"
BT_SAMPLES(".L_bp")
"    F13 = F9 + F15, PM(I13, M12) = R12;\n"
"    IF NOT SZ PM(I13, -1) = R13;\n"
".L_bp_section: IF SZ PM(I13, 1) = R13;\n"
BT_LEAVE(".L_bp")
"    .size _sharc_biquad_paired_pm_f, . - _sharc_biquad_paired_pm_f;\n"
);
#undef BT_ENTER
#undef BT_SAMPLES
#undef BT_LEAVE
#else
// TRLC-LINKS: REQ-TC-061
/* Share the cascade at -Os instead of inlining it into both entry points. */
static void transposed_pm(float *samples, const float __pm *coef,
                          float *state, int n, int sections, int paired)
{
    int i, s;
    if (n <= 0) sections = 0;
    /* Run one section per pass so the delays and taps stay in registers. */
    for (s = 0; s < sections; ++s) {
        float b0 = coef[0], b1, b2, f1, f2;
        if (s == (sections & ~1)) {
            b1 = coef[1]; b2 = coef[2]; f1 = coef[3]; f2 = coef[4];
        } else {
            b1 = coef[2]; b2 = coef[4]; f1 = coef[6]; f2 = coef[8];
            /* Move to the other lane, then to the next ten-word pair. */
            coef += (s & 1) ? 9 : 1;
        }
        int interleaved = paired && s < (sections & ~1);
        int first = 2 * s - (interleaved ? (s & 1) : 0);
        int second = first + (interleaved ? 2 : 1);
        float z1 = state[first], z2 = state[second];
        for (i = 0; i < n; ++i) {
            float v = samples[i];
            float out = b0 * v + z1;
            z1 = b1 * v + f1 * out + z2;
            z2 = b2 * v + f2 * out;
            samples[i] = out;
        }
        state[first] = z1;
        state[second] = z2;
    }
}

// TRLC-LINKS: REQ-TC-061
__attribute__((hot)) void sharc_biquad_trans_pm_f(float *samples, const float __pm *coef,
                            float *state, int n, int sections)
{
    transposed_pm(samples, coef, state, n, sections, 0);
}

// TRLC-LINKS: REQ-TC-061
__attribute__((hot)) void sharc_biquad_paired_pm_f(float *samples, const float __pm *coef,
                            float *state, int n, int sections)
{
    transposed_pm(samples, coef, state, n, sections, 1);
}
#endif

/* Canonical direct form II, section-major [b0,b1,b2,a1,a2], DM taps and
 * [w(n-1),w(n-2)] state. Coefficients are normalized to a0=1. */
// TRLC-LINKS: REQ-TC-061
void sharc_biquad_df2_f(const float *x, float *y, int n, const float *coef,
                        float *state, int sections)
{
    int i, s;
    for (i = 0; i < n; ++i) {
        float v = x[i];
        for (s = 0; s < sections; ++s) {
            const float *c = coef + 5 * s;
            float *z = state + 2 * s;
            float w = v - c[3] * z[0] - c[4] * z[1];
            v = c[0] * w + c[1] * z[0] + c[2] * z[1];
            z[1] = z[0];
            z[0] = w;
        }
        y[i] = v;
    }
}

/* Block FIR in 1.31 fract. `state` holds the last taps-1 inputs (oldest first) and is
 * updated, so consecutive blocks filter a continuous stream:
 *   y[n] = sat( sum_{k=0}^{taps-1} h[k] * x[n-k] )
 * with exact 80-bit accumulation and one saturation/truncation per output. */
// TRLC-LINKS: REQ-TC-061
__attribute__((hot)) void sharc_fir_fr(const fract *x, fract *y, int n, const fract *h, int taps, fract *state)
{
    int i, k;
    for (i = 0; i < n; i++) {
        accum a = 0.0k;
        /* taps that reach back into x, then the ones that reach into the saved state:
         * two branch-free inner loops (hardware DO loops with stepped pointers) */
        int kx = i + 1 < taps ? i + 1 : taps;
        for (k = 0; k < kx; k++)
            a = __builtin_mac(a, h[k], x[i - k]);
        for (k = kx; k < taps; k++)
            a = __builtin_mac(a, h[k], state[taps - 1 + i - k]);
        y[i] = __builtin_acc_sat_fract(a);
    }
    /* keep the last taps-1 inputs */
    for (k = 0; k < taps - 1; k++) {
        int j = n - (taps - 1) + k;
        state[k] = j >= 0 ? x[j] : state[k + n];
    }
}

/* Cascade of biquads, transposed direct form II, float. Per section `coef` holds b0, b1,
 * b2, a1, a2 (y = b0 x + s1; s1 = b1 x - a1 y + s2; s2 = b2 x - a2 y) and `state` s1, s2. */
// TRLC-LINKS: REQ-TC-061
__attribute__((hot)) void sharc_biquad_f(const float *x, float *y, int n, const float *coef, float *state, int sections)
{
    int i, s;
    for (i = 0; i < n; i++) {
        float v = x[i];
        for (s = 0; s < sections; s++) {
            const float *c = coef + 5 * s;
            float *st = state + 2 * s;
            float out = c[0] * v + st[0];
            st[0] = c[1] * v - c[3] * out + st[1];
            st[1] = c[2] * v - c[4] * out;
            v = out;
        }
        y[i] = v;
    }
}

/* Twiddle table for sharc_fft_f: tw[2k] = cos(2 pi k / n), tw[2k+1] = -sin(2 pi k / n),
 * k < n/2, by rotation from an exact starting point with periodic re-anchoring at the
 * octants is not needed for the sizes used here: a direct Taylor series per entry. */
// TRLC-LINKS: REQ-TC-061
static float sin_taylor(float x)
{
    /* |x| <= pi/4 after range reduction by the caller */
    float x2 = x * x;
    return x * (1.0f - x2 * (1.0f / 6 - x2 * (1.0f / 120 - x2 * (1.0f / 5040 - x2 * (1.0f / 362880)))));
}

// TRLC-LINKS: REQ-TC-061
static float cos_taylor(float x)
{
    float x2 = x * x;
    return 1.0f - x2 * (0.5f - x2 * (1.0f / 24 - x2 * (1.0f / 720 - x2 * (1.0f / 40320 - x2 * (1.0f / 3628800)))));
}

// TRLC-LINKS: REQ-TC-061
void sharc_fft_twiddles(float *tw, int n)
{
    int k;
    const float pi = 3.14159265358979f;
    for (k = 0; k < n / 2; k++) {
        /* angle = 2 pi k / n in [0, pi): reduce to octants */
        int oct = (8 * k) / n;          /* 0..3 */
        float r = 2 * pi * (float)k / (float)n - (float)oct * (pi / 4);
        float c, s;
        float cr = cos_taylor(r), sr = sin_taylor(r);
        float h = 0.70710678118654752f;
        switch (oct) {
        case 0: c = cr; s = sr; break;
        case 1: c = h * (cr - sr); s = h * (cr + sr); break;
        case 2: c = -sr; s = cr; break;
        default: c = -h * (cr + sr); s = h * (cr - sr); break;
        }
        tw[2 * k] = c;
        tw[2 * k + 1] = -s;
    }
}

/* Symmetric Hann window: w[k*stride]=(1-cos(2*pi*k/(n-1)))/2. The single
 * sample convention is unity. Nonpositive n/stride leaves storage unchanged. */
// TRLC-LINKS: REQ-TC-061
void sharc_window_hann_f(float *w, int stride, int n)
{
    int k;
    const float pi = 3.14159265358979f;
    if (stride <= 0 || n <= 0) return;
    if (n == 1) { w[0] = 1.0f; return; }
    for (k = 0; k < n; ++k) {
        int j = k < n - 1 - k ? k : n - 1 - k;
        float a = 2.0f * pi * (float)j / (float)(n - 1);
        float c;
        if (a <= pi / 4) c = cos_taylor(a);
        else if (a <= 3 * pi / 4) c = -sin_taylor(a - pi / 2);
        else c = -cos_taylor(pi - a);
        w[k * stride] = 0.5f - 0.5f * c;
    }
}

/* In-place radix-2 decimation-in-time complex FFT of n points (n a power of two),
 * interleaved re/im, with a table from sharc_fft_twiddles(tw, n). */
// TRLC-LINKS: REQ-TC-061
__attribute__((hot)) void sharc_fft_f(float *d, int n, const float *tw)
{
    int i, j, k, len;
    /* bit reversal */
    for (i = 1, j = 0; i < n; i++) {
        int bit = n >> 1;
        for (; j & bit; bit >>= 1)
            j ^= bit;
        j ^= bit;
        if (i < j) {
            float tr = d[2 * i], ti = d[2 * i + 1];
            d[2 * i] = d[2 * j];
            d[2 * i + 1] = d[2 * j + 1];
            d[2 * j] = tr;
            d[2 * j + 1] = ti;
        }
    }
    for (len = 2; len <= n; len <<= 1) {
        int half = len >> 1, step = n / len;
        for (i = 0; i < n; i += len) {
            for (k = 0; k < half; k++) {
                float wr = tw[2 * k * step], wi = tw[2 * k * step + 1];
                float *a = d + 2 * (i + k), *b = d + 2 * (i + k + half);
                float xr = b[0] * wr - b[1] * wi;
                float xi = b[0] * wi + b[1] * wr;
                b[0] = a[0] - xr;
                b[1] = a[1] - xi;
                a[0] = a[0] + xr;
                a[1] = a[1] + xi;
            }
        }
    }
}
