// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* exp, exp2, exp10 and expm1 in the 40-bit format (__sharc_exp40, __sharc_exp240,
 * __sharc_exp1040, __sharc_expm140: what <math.h> names exp ... under -fdouble=40).
 * Table-driven after P. T. P. Tang, "Table-driven implementation of the exponential
 * function in IEEE floating-point arithmetic", ACM TOMS 15(2), 1989:
 *     x = (32 m + j) c/32 + r,  b^x = 2^m 2^(j/32) e^(r ln b),  |r| <= c/64
 * (c = ln 2 for exp, 1 for exp2, log10 2 for exp10), with 2^(j/32) = T_HI[j] + T_LO[j] and
 * e^s - 1 a minimax polynomial. exp and exp10 subtract k c/32 in two parts (W. J. Cody and
 * W. Waite, "Software Manual for the Elementary Functions", 1980): the first has 19 bits,
 * so k times it is exact for |k| < 2^13. The result is T_HI + (T_HI p + T_LO), one rounding
 * of a sum whose second term is below 2^-6 of the first, then a scaling by 2^m that is exact
 * unless it overflows to infinity or flushes to zero below 2^-126 (the format has no
 * subnormals). expm1 near zero is x + x^2/2 + x^3 Q(x) with x^2 exact (Dekker); elsewhere
 * 2^m T_HI - 1 as an exact sum plus the small terms (Tang, "Table-driven implementation of
 * the Expm1 function in IEEE floating-point arithmetic", ACM TOMS 18(2), 1992). Measured
 * errors: docs/libm.md. */
#include "f40_core.h"

/* scripts/libm/gen_f40.py exp */
/* 2^(j/32) = T_HI[j] + T_LO[j], T_HI rounded to the 40-bit format, T_LO a float */
static const __f40 T_HI[32] = {
    0x1p+0w,
    0x1.059b0d32p+0w,
    0x1.0b5586dp+0w,
    0x1.11301d02p+0w,
    0x1.172b83c8p+0w,
    0x1.1d487316p+0w,
    0x1.2387a6e8p+0w,
    0x1.29e9df52p+0w,
    0x1.306fe0a4p+0w,
    0x1.371a7374p+0w,
    0x1.3dea64c2p+0w,
    0x1.44e08606p+0w,
    0x1.4bfdad54p+0w,
    0x1.5342b56ap+0w,
    0x1.5ab07dd4p+0w,
    0x1.6247eb04p+0w,
    0x1.6a09e668p+0w,
    0x1.71f75e8ep+0w,
    0x1.7a11473ep+0w,
    0x1.82589994p+0w,
    0x1.8ace5422p+0w,
    0x1.93737b0cp+0w,
    0x1.9c49182ap+0w,
    0x1.a5503b24p+0w,
    0x1.ae89f996p+0w,
    0x1.b7f76f3p+0w,
    0x1.c199bdd8p+0w,
    0x1.cb720dcep+0w,
    0x1.d5818ddp+0w,
    0x1.dfc97338p+0w,
    0x1.ea4afa2ap+0w,
    0x1.f50765b6p+0w,
};
static const float T_LO[32] = {
    0.0f,
    -0x1.4f5178p-33f,
    -0x1.9dbc28p-34f,
    -0x1.b495ecp-33f,
    -0x1.574292p-35f,
    0x1.17355p-33f,
    -0x1.53b8f4p-33f,
    -0x1.08f69ep-39f,
    -0x1.c91d5ap-33f,
    -0x1.558d56p-34f,
    -0x1.b97bbap-33f,
    0x1.892d04p-36f,
    -0x1.3abb1cp-33f,
    -0x1.583f1p-35f,
    0x1.0a852cp-33f,
    -0x1.6a9ed4p-34f,
    -0x1.8866dep-37f,
    0x1.8bee7cp-33f,
    0x1.6030dap-33f,
    0x1.99c252p-33f,
    0x1.541b6cp-33f,
    0x1.b8bc9ep-33f,
    0x1.f8480ep-35f,
    -0x1.daa374p-36f,
    -0x1.4b14a8p-34f,
    -0x1.286e46p-34f,
    0x1.54a708p-34f,
    0x1.f20d22p-33f,
    -0x1.16de36p-34f,
    -0x1.192852p-34f,
    0x1.243662p-34f,
    0x1.c8a80cp-33f,
};
#define E_INV 0x1.71547652p+5w /* 1 / C */
#define E_C1 0x1.62e44p-6w /* C to 19 bits */
#define E_C2 -0x1.0105c61p-26w /* C - C1 */
#define E10_INV 0x1.a934f098p+6w /* 1 / C */
#define E10_C1 0x1.34414p-7w /* C to 19 bits */
#define E10_C2 -0x1.5ec10c02p-28w /* C - C1 */
/* EP: weighted error 2^-51.41 (unrounded minimax 2^-53.35), 4 coefficients on [-0.0108413, 0.0108413] */
#define EP0 0x1p-1w
#define EP1 0x1.55555556p-3w
#define EP2 0x1.5555acf8p-5w
#define EP3 0x1.110f1ed4p-7w
/* E2P: weighted error 2^-42.79 (unrounded minimax 2^-53.36), 5 coefficients on [-0.015625, 0.015625] */
#define E2P0 0x1.62e42ffp-1w
#define E2P1 0x1.ebfbdff8p-3w
#define E2P2 0x1.c6af1bep-5w
#define E2P3 0x1.3b2b30e2p-7w
#define E2P4 0x1.d66cd0bcp-9w
/* E10P: weighted error 2^-41.56 (unrounded minimax 2^-53.36), 5 coefficients on [-0.0047083, 0.0047083] */
#define E10P0 0x1.26bb1bbcp+1w
#define E10P1 0x1.53524c74p+1w
#define E10P2 0x1.046e8354p+1w
#define E10P3 0x1.2bd49d74p+0w
#define E10P4 0x1.465a8bccp+1w

/* scripts/libm/gen_f40.py expm1 */
/* EM: weighted error 2^-43.40 (unrounded minimax 2^-47.22), 7 coefficients on [-0.25, 0.25] */
#define EM0 0x1.55555556p-3w
#define EM1 0x1.55555556p-5w
#define EM2 0x1.11110d2cp-7w
#define EM3 0x1.6c16b43p-10w
#define EM4 0x1.a0330f32p-13w
#define EM5 0x1.a0939edp-16w
#define EM6 0x1.41c490c2p-19w

/* 1.5 2^31: adding and subtracting it rounds |z| < 2^30 to an integer */
#define LM40_SHIFT 0x1.8p+31w

/* 2^(k/32) (1 + p), k = 32 m + j */
// TRLC-LINKS: REQ-TC-1481
static inline __f40 exp_finish(int k, __f40 p)
{
    int j = k & 31;
    __f40 th = T_HI[j];
    return lm40_scale(th + (th * p + (__f40)T_LO[j]), k >> 5);
}

/* The results for |x| at or above the limit, where every function overflows or
 * underflows, and for NaN. */
// TRLC-LINKS: REQ-TC-1481
static inline __f40 exp_special(__f40 x)
{
    if (x != x)
        return x + x;
    return x > 0.0w ? LM40_INF : 0.0w;
}

/* e^(xh + xl) for |xh| < 89 and |xl| <= 2^-20 |xh| (pow) */
// TRLC-LINKS: REQ-TC-1481
__f40 __sharc_libm40_exp_pair(__f40 xh, __f40 xl)
{
    __f40 kf = (xh * E_INV + LM40_SHIFT) - LM40_SHIFT; /* rint(x 32/ln2) */
    int k = (int)kf;
    __f40 r = ((xh - kf * E_C1) - kf * E_C2) + xl; /* x - k ln2/32 */
    __f40 p = r + r * r * (EP0 + r * (EP1 + r * (EP2 + r * EP3)));
    return exp_finish(k, p);
}

/* e^x = 2^m (*th + *c) for |x| < 90: returns m; *th is 2^(j/32) rounded, |*c| < 2^-5,
 * and the sum is good to 2^-38 (the hyperbolic functions, f40_hyp.c) */
// TRLC-LINKS: REQ-TC-1481
int __sharc_libm40_exp_parts(__f40 x, __f40 *th, __f40 *c)
{
    __f40 kf = (x * E_INV + LM40_SHIFT) - LM40_SHIFT;
    int k = (int)kf;
    __f40 r = (x - kf * E_C1) - kf * E_C2;
    __f40 p = r + r * r * (EP0 + r * (EP1 + r * (EP2 + r * EP3)));
    int j = k & 31;
    __f40 t = T_HI[j];
    *th = t;
    *c = t * p + (__f40)T_LO[j];
    return k >> 5;
}

// TRLC-LINKS: REQ-TC-1481
__f40 __sharc_exp40(__f40 x)
{
    if (!(__builtin_fabsf40(x) < 89.0w))
        return exp_special(x);
    return __sharc_libm40_exp_pair(x, 0.0w);
}

// TRLC-LINKS: REQ-TC-1481
__f40 __sharc_exp240(__f40 x)
{
    if (!(__builtin_fabsf40(x) < 130.0w))
        return exp_special(x);
    __f40 kf = (x * 32.0w + LM40_SHIFT) - LM40_SHIFT;
    int k = (int)kf;
    __f40 r = x - kf * 0x1p-5w; /* exact: |r| <= 1/64 and on x's grid */
    __f40 p = r * (E2P0 + r * (E2P1 + r * (E2P2 + r * (E2P3 + r * E2P4))));
    return exp_finish(k, p);
}

// TRLC-LINKS: REQ-TC-1481
__f40 __sharc_exp1040(__f40 x)
{
    if (!(__builtin_fabsf40(x) < 39.0w))
        return exp_special(x);
    __f40 kf = (x * E10_INV + LM40_SHIFT) - LM40_SHIFT; /* rint(x 32 log2(10)) */
    int k = (int)kf;
    __f40 r = (x - kf * E10_C1) - kf * E10_C2; /* x - k log10(2)/32 */
    __f40 p = r * (E10P0 + r * (E10P1 + r * (E10P2 + r * (E10P3 + r * E10P4))));
    return exp_finish(k, p);
}

// TRLC-LINKS: REQ-TC-1481
__f40 __sharc_expm140(__f40 x)
{
    __f40 ax = __builtin_fabsf40(x);
    if (!(ax < 89.0w)) {
        if (x != x)
            return x + x;
        return x > 0.0w ? LM40_INF : -1.0w;
    }
    if (ax < 0x1p-33w)
        return x; /* x^2/2 is below a quarter of an ulp; keeps -0 */
    if (ax < 0.25w) {
        /* x + x^2/2 + x^3 Q(x): x^2 = h + hl exactly, x + h/2 = u + ue exactly */
        __f40 h, hl, u, ue;
        lm40_two_prod(x, x, &h, &hl);
        lm40_fast2sum(x, 0.5w * h, &u, &ue);
        __f40 q = EM0 + x * (EM1 + x * (EM2 + x * (EM3 + x * (EM4 + x * (EM5 + x * EM6)))));
        return u + (ue + (0.5w * hl + x * h * q));
    }
    if (x < -23.0w)
        return -1.0w; /* e^x < 2^-33: half an ulp below 1 */
    __f40 kf = (x * E_INV + LM40_SHIFT) - LM40_SHIFT;
    int k = (int)kf;
    __f40 r = (x - kf * E_C1) - kf * E_C2;
    __f40 p = r + r * r * (EP0 + r * (EP1 + r * (EP2 + r * EP3)));
    int m = k >> 5;
    if (m > 40)
        return exp_finish(k, p); /* the 1 is below 2^-8 ulp */
    /* 2^m (T_HI + T_LO + T_HI p) - 1 with A = 2^m T_HI: A - 1 = u + ue exactly */
    int j = k & 31;
    __f40 s = lm40_pow2(m), a = T_HI[j] * s, u, ue;
    lm40_two_sum(a, -1.0w, &u, &ue);
    return u + (ue + (a * p + (__f40)T_LO[j] * s));
}
