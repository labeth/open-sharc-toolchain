// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* log, log2, log10 and log1p in the 40-bit format (__sharc_log40, __sharc_log240,
 * __sharc_log1040, __sharc_log1p40). Table-driven after P. T. P. Tang, "Table-driven
 * implementation of the logarithm function in IEEE floating-point arithmetic", ACM TOMS
 * 16(4), 1990, with the reciprocal table of S. Gal's accurate tables turned around: for
 * x = 2^e m, m in [1, 2), the cell j of m (its top 6 fraction bits) gives an 8-bit
 * reciprocal 1/c, and
 *     ln x = k ln 2 + ln c + log1p(z),  z = m/c - 1,  |z| < 2^-6,
 * where z is computed exactly: m = mh + ml (the 24-bit float part and the low byte), mh/c
 * has 32 bits, mh/c - 1 cancels exactly, ml/c has 16 bits, and TwoSum gives z = zh + zl.
 * Cells above sqrt 2 use c/2 and k = e + 1, so the result never cancels: around x = 1 both
 * cells have c = 1 (or 2) and ln c = 0, and ln x = log1p(x - 1). log1p(z) = z - z^2/2 +
 * z^3 P(z) with z^2 exact (Dekker) and P a minimax polynomial; k ln 2 + ln c is exact in
 * its high part (ln 2 and ln c on a 2^-24 grid). The kernel returns ln x as a pair with a
 * relative error below 2^-45 (pow needs it); log rounds the pair once, log2 and log10
 * multiply it by 1/ln 2 and 1/ln 10 as pairs (Dekker), so powers of 2 and of 10 give
 * exact integers. Measured errors: docs/libm.md. */
#include "f40_core.h"

/* scripts/libm/gen_f40.py log */
/* cell j of the significand (its top 6 fraction bits): 1/c = INVC[j] (8 bits), and
 * -log(INVC[j]) (minus ln 2 from cell 27 on, where the exponent is one more) =
 * LOGC_HI[j] (a multiple of 2^-24) + LOGC_LO[j] */
static const float INVC[64] = {
    0x1p+0f,
    0x1.f4p-1f,
    0x1.ecp-1f,
    0x1.e6p-1f,
    0x1.dep-1f,
    0x1.d8p-1f,
    0x1.dp-1f,
    0x1.cap-1f,
    0x1.c4p-1f,
    0x1.bep-1f,
    0x1.b8p-1f,
    0x1.b2p-1f,
    0x1.acp-1f,
    0x1.a6p-1f,
    0x1.a2p-1f,
    0x1.9cp-1f,
    0x1.98p-1f,
    0x1.92p-1f,
    0x1.8ep-1f,
    0x1.88p-1f,
    0x1.84p-1f,
    0x1.8p-1f,
    0x1.7ap-1f,
    0x1.76p-1f,
    0x1.72p-1f,
    0x1.6ep-1f,
    0x1.6ap-1f,
    0x1.66p-1f,
    0x1.62p-1f,
    0x1.5ep-1f,
    0x1.5ap-1f,
    0x1.58p-1f,
    0x1.54p-1f,
    0x1.5p-1f,
    0x1.4cp-1f,
    0x1.4ap-1f,
    0x1.46p-1f,
    0x1.42p-1f,
    0x1.4p-1f,
    0x1.3cp-1f,
    0x1.3ap-1f,
    0x1.36p-1f,
    0x1.34p-1f,
    0x1.3p-1f,
    0x1.2ep-1f,
    0x1.2cp-1f,
    0x1.28p-1f,
    0x1.26p-1f,
    0x1.24p-1f,
    0x1.2p-1f,
    0x1.1ep-1f,
    0x1.1cp-1f,
    0x1.1ap-1f,
    0x1.16p-1f,
    0x1.14p-1f,
    0x1.12p-1f,
    0x1.1p-1f,
    0x1.0ep-1f,
    0x1.0cp-1f,
    0x1.0ap-1f,
    0x1.08p-1f,
    0x1.06p-1f,
    0x1.04p-1f,
    0x1p-1f,
};
static const float LOGC_HI[64] = {
    0.0f,
    0x1.84924p-6f,
    0x1.466aep-5f,
    0x1.aaef2p-5f,
    0x1.1973cp-4f,
    0x1.4d311p-4f,
    0x1.9335ep-4f,
    0x1.c8858p-4f,
    0x1.fe891p-4f,
    0x1.1aa2b8p-3f,
    0x1.365fc8p-3f,
    0x1.527e6p-3f,
    0x1.6f0128p-3f,
    0x1.8bebp-3f,
    0x1.9f6c4p-3f,
    0x1.bd087p-3f,
    0x1.d1038p-3f,
    0x1.ef5aep-3f,
    0x1.01eae4p-2f,
    0x1.1178e8p-2f,
    0x1.1bf998p-2f,
    0x1.26962p-2f,
    0x1.36b678p-2f,
    0x1.419b44p-2f,
    0x1.4c9e08p-2f,
    0x1.57bf74p-2f,
    0x1.63003p-2f,
    -0x1.57677p-2f,
    -0x1.4be5f8p-2f,
    -0x1.404308p-2f,
    -0x1.347dd8p-2f,
    -0x1.2e8e2cp-2f,
    -0x1.22942p-2f,
    -0x1.1675ccp-2f,
    -0x1.0a325p-2f,
    -0x1.040258p-2f,
    -0x1.ef0aep-3f,
    -0x1.d5c218p-3f,
    -0x1.c8ff8p-3f,
    -0x1.af3c98p-3f,
    -0x1.a23bcp-3f,
    -0x1.87fa08p-3f,
    -0x1.7ab89p-3f,
    -0x1.5ff308p-3f,
    -0x1.526e6p-3f,
    -0x1.44d2b8p-3f,
    -0x1.29553p-3f,
    -0x1.1b72bp-3f,
    -0x1.0d77e8p-3f,
    -0x1.e2707p-4f,
    -0x1.c5e55p-4f,
    -0x1.a926dp-4f,
    -0x1.8c346p-4f,
    -0x1.51b07p-4f,
    -0x1.341d8p-4f,
    -0x1.16537p-4f,
    -0x1.f0a3p-5f,
    -0x1.b42dep-5f,
    -0x1.77458p-5f,
    -0x1.39e88p-5f,
    -0x1.f829cp-6f,
    -0x1.7b91cp-6f,
    -0x1.fc0a8p-7f,
    0.0f,
};
static const __f40 LOGC_LO[64] = {
    0.0w,
    0x1.28c8cabep-26w,
    0x1.a85bc7d4p-26w,
    0x1.a1f621f8p-26w,
    -0x1.75cd54cap-27w,
    0x1.7481fab2p-26w,
    0x1.75652622p-26w,
    0x1.bc4b2368p-32w,
    0x1.cedeab2cp-27w,
    -0x1.dc08d61cp-31w,
    0x1.80ac80b2p-26w,
    -0x1.b5e4a73p-27w,
    0x1.6ead5774p-28w,
    -0x1.4c70173ep-27w,
    0x1.c2259904p-29w,
    0x1.c1dec568p-26w,
    -0x1.b3543094p-28w,
    -0x1.b23001a2p-27w,
    0x1.626c691p-26w,
    0x1.13f23dfp-29w,
    -0x1.ca5946b2p-26w,
    0x1.134db928p-26w,
    -0x1.283ddd22p-27w,
    -0x1.c2a1738ep-26w,
    0x1.e172c3bep-26w,
    0x1.3c8d1faep-26w,
    0x1.67558928p-27w,
    -0x1.7455a6c6p-26w,
    -0x1.57778a0ep-26w,
    -0x1.a1a9f8fp-28w,
    -0x1.a987d54ep-26w,
    0x1.47b8b3d8p-28w,
    0x1.0c21a698p-28w,
    0x1.45459f2p-26w,
    0x1.d8c6f1cap-26w,
    -0x1.4b4d040ep-26w,
    0x1.a11d364ep-26w,
    0x1.4b0446eap-27w,
    0x1.c32b2ef2p-26w,
    0x1.8bfa006ap-26w,
    -0x1.fe2b5632p-27w,
    0x1.adf36ef6p-27w,
    -0x1.086c848ep-30w,
    0x1.eb0d8586p-28w,
    0x1.c5e4bc86p-27w,
    0x1.33482e1ap-27w,
    0x1.f802b72cp-29w,
    0x1.5684c2fep-26w,
    0x1.97b8d34cp-30w,
    -0x1.b8abcb98p-26w,
    0x1.c290e2f4p-26w,
    -0x1.d256ab1cp-27w,
    0x1.4e7326f8p-27w,
    -0x1.f830c1fcp-27w,
    0x1.a790b8bep-26w,
    0x1.15c851f2p-28w,
    -0x1.8022c54cp-26w,
    0x1.1dcd1c82p-26w,
    -0x1.ec65b9f8p-26w,
    0x1.18050a82p-27w,
    0x1.e30f9ap-27w,
    0x1.f0549dcap-27w,
    -0x1.61f807c8p-28w,
    0.0w,
};
#define LOG_UP 27 /* the first cell above sqrt 2 */
#define LN2_HI 0x1.62e43p-1w /* ln 2 to a multiple of 2^-24 */
#define LN2_LO -0x1.05c610cap-29w
#define INVLN2_HI 0x1.71547652p+0w /* 1 / ln 2 */
#define INVLN2_LO 0x1.705fc2eep-33w
#define INVLN10_HI 0x1.bcb7b152p-2w /* 1 / ln 10 */
#define INVLN10_LO 0x1.b9438caap-36w
/* LP: weighted error 2^-49.95 (unrounded minimax 2^-53.01), 5 coefficients on [-0.00904224, 0.0156406] */
#define LP0 0x1.55555556p-2w
#define LP1 -0x1.0000000ep-2w
#define LP2 0x1.99996adep-3w
#define LP3 -0x1.554e84dep-3w
#define LP4 0x1.21128054p-3w

/* ln(2^e (m + c)) as a pair, for the significand m of x (x finite, positive, not zero), its
 * exponent e and a small c (|c| <= 2^-31: the rounding error of the sum that made x, scaled
 * by 2^-e; zero for log): returns the high part, *lo the low part (|*lo| < 2^-12 of it). */
// TRLC-LINKS: REQ-TC-1482
static __f40 log_kernel(__f40 x, __f40 c, int e, __f40 *lo)
{
    unsigned hi = lm40_hi(x);
    int j = (int)(hi >> 17) & 63;
    __f40 ic = (__f40)INVC[j];
    __f40 mh = lm40_make((hi & 0x007FFFFFu) | 0x3F800000u, 0u);
    __f40 ml = (__f40)(int)lm40_lo(x) * 0x1p-31w;
    __f40 zh, zl, s, sl, t, e1, e2;
    lm40_two_sum(mh * ic - 1.0w, (ml + c) * ic, &zh, &zl);
    int k = e + (j >= LOG_UP);
    __f40 w = (__f40)k * LN2_HI + (__f40)LOGC_HI[j]; /* exact */
    lm40_two_prod(zh, zh, &s, &sl);
    __f40 q = zh * s * (LP0 + zh * (LP1 + zh * (LP2 + zh * (LP3 + zh * LP4))));
    lm40_fast2sum(w, zh, &t, &e1);
    lm40_fast2sum(t, -0.5w * s, &t, &e2);
    *lo = ((e1 + e2) + ((q - (0.5w * sl + zh * zl)) + zl)) + ((__f40)k * LN2_LO + LOGC_LO[j]);
    return t;
}

/* ln x = result + *lo for finite x > 0 (pow) */
// TRLC-LINKS: REQ-TC-1482
__f40 __sharc_libm40_log_pair(__f40 x, __f40 *lo)
{
    return log_kernel(x, 0.0w, (int)(lm40_hi(x) >> 23) - 127, lo);
}

/* ln(2^n (xh + xl)) = result + *lo for finite xh > 0, |xl| <= 2^-32 xh and xh + xl >= 1
 * (the inverse hyperbolic functions, f40_invhyp.c). The error is below 2^-45 of the result
 * or 2^-56 of xh, whichever is larger. */
// TRLC-LINKS: REQ-TC-1482
__f40 __sharc_libm40_log_scaled(__f40 xh, __f40 xl, int n, __f40 *lo)
{
    int e = (int)(lm40_hi(xh) >> 23) - 127;
    return log_kernel(xh, xl * lm40_pow2(-e), e + n, lo);
}

/* The result for an argument that is zero (a subnormal encoding reads as zero), negative,
 * infinite or NaN; sets *special. */
// TRLC-LINKS: REQ-TC-1482
static inline __f40 log_special(__f40 x, int *special)
{
    unsigned hi = lm40_hi(x);
    unsigned e = (hi >> 23) & 0xFFu;
    *special = 1;
    if (e == 0u)
        return -LM40_INF;
    if (x != x)
        return x + x;
    if (hi >> 31)
        return LM40_NAN;
    if (e == 255u)
        return x;
    *special = 0;
    return x;
}

// TRLC-LINKS: REQ-TC-1482
__f40 __sharc_log40(__f40 x)
{
    int sp;
    __f40 lo, r = log_special(x, &sp);
    if (sp)
        return r;
    r = __sharc_libm40_log_pair(x, &lo);
    return r + lo;
}

/* (h + l) (CH + CL) rounded once */
// TRLC-LINKS: REQ-TC-1482
static inline __f40 log_times(__f40 h, __f40 l, __f40 ch, __f40 cl)
{
    __f40 p, pl;
    lm40_two_prod(h, ch, &p, &pl);
    return p + (pl + (h * cl + l * ch));
}

// TRLC-LINKS: REQ-TC-1482
__f40 __sharc_log240(__f40 x)
{
    int sp;
    __f40 lo, r = log_special(x, &sp);
    if (sp)
        return r;
    r = __sharc_libm40_log_pair(x, &lo);
    return log_times(r, lo, INVLN2_HI, INVLN2_LO);
}

// TRLC-LINKS: REQ-TC-1482
__f40 __sharc_log1040(__f40 x)
{
    int sp;
    __f40 lo, r = log_special(x, &sp);
    if (sp)
        return r;
    r = __sharc_libm40_log_pair(x, &lo);
    return log_times(r, lo, INVLN10_HI, INVLN10_LO);
}

// TRLC-LINKS: REQ-TC-1482
__f40 __sharc_log1p40(__f40 x)
{
    __f40 ax = __builtin_fabsf40(x), u, c, lo, r;
    if (x != x)
        return x + x;
    if (ax < 0x1p-33w)
        return x; /* x^2/2 is below a quarter of an ulp; keeps -0 */
    if (x >= -0x1p-7w && x < 0x1p-6w) {
        /* 1 + x lies in a cell with c = 1: z = x */
        __f40 s, sl, t, e2;
        lm40_two_prod(x, x, &s, &sl);
        __f40 q = x * s * (LP0 + x * (LP1 + x * (LP2 + x * (LP3 + x * LP4))));
        lm40_fast2sum(x, -0.5w * s, &t, &e2);
        return t + (e2 + (q - 0.5w * sl));
    }
    lm40_two_sum(1.0w, x, &u, &c); /* 1 + x = u + c exactly */
    int sp;
    r = log_special(u, &sp);
    if (sp)
        return r;
    int e = (int)(lm40_hi(u) >> 23) - 127;
    c = e < 64 ? c * lm40_pow2(-e) : 0.0w;
    r = log_kernel(u, c, e, &lo);
    return r + lo;
}
