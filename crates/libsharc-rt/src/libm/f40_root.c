// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* cbrt, hypot and sqrt in the 40-bit format (__sharc_cbrt40, __sharc_hypot40,
 * __sharc_sqrt40).
 *
 * cbrt: x = 2^(3q) M, M in [1, 8). r ~ M^(-1/3) from a cubic seed and one Newton step
 * (r <- r + r (1 - M r^3)/3, no division), y0 = M r^2 cut to 16 bits, so y0^2 and y0^3 are
 * exact (as two 32-bit products), M - y0^3 is exact, and
 *     cbrt M = y0 (1 - rho)^(-1/3) = y0 + y0 rho (1/3 + 2 rho/9 + ...),  rho = (M - y0^3)/M,
 * a correction below 2^-13 of the result: one rounding in the final sum.
 *
 * hypot: the arguments scaled by a power of two, x^2 + y^2 as an exact pair (Dekker
 * products and Fast2Sum), its correctly rounded square root r0 and the correction
 * (S - r0^2)/(2 r0) with S - r0^2 exact and a float reciprocal.
 *
 * sqrt is the correctly rounded __sharc_fsqrt40 (<math.h> makes the call inline; this is
 * the function &sqrt names). Measured errors: docs/libm.md. */
#include "f40_core.h"

/* scripts/libm/gen_f40.py cbrt */
/* RP: weighted error 2^-11.95 (unrounded minimax 2^-11.95), 4 coefficients on [1, 2] */
#define RP0 0x1.8ab91a42p+0w
#define RP1 -0x1.9eb319fep-1w
#define RP2 0x1.45621a36p-2w
#define RP3 -0x1.99153dcap-5w
static const __f40 RK[3] = {0x1p+0w, 0x1.965fea54p-1w, 0x1.428a2f98p-1w}; /* 2^(-i/3) */
#define THIRD 0x1.55555556p-2w
#define TWO_NINTHS 0x1.c71c71c8p-3w

// TRLC-LINKS: REQ-TC-1485
__f40 __sharc_cbrt40(__f40 x)
{
    unsigned hi = lm40_hi(x);
    int e = (int)((hi >> 23) & 0xFFu);
    if (e == 0 || e == 255)
        return x + x; /* zero (with its sign), infinity, NaN */
    e -= 127;
    int q = (e + 129) / 3 - 43, i = e - 3 * q; /* e = 3 q + i */
    __f40 m = lm40_make((hi & 0x007FFFFFu) | 0x3F800000u, lm40_lo(x)); /* [1, 2) */
    __f40 mm = m * lm40_pow2(i); /* M */
    __f40 r = (RP0 + m * (RP1 + m * (RP2 + m * RP3))) * RK[i];
    r = r + r * (1.0w - mm * (r * r * r)) * THIRD;
    __f40 y0 = lm40_top16(mm * r * r);
    __f40 sq = y0 * y0; /* exact */
    __f40 sqh = lm40_top16(sq);
    __f40 res = (mm - y0 * sqh) - y0 * (sq - sqh); /* M - y0^3 */
    __f40 rho = res * (r * r * r);
    __f40 y = (y0 + y0 * rho * (THIRD + TWO_NINTHS * rho)) * lm40_pow2(q);
    return (hi >> 31) ? -y : y;
}

// TRLC-LINKS: REQ-TC-1485
__f40 __sharc_hypot40(__f40 x, __f40 y)
{
    __f40 ax = __builtin_fabsf40(x), ay = __builtin_fabsf40(y);
    unsigned hx = lm40_hi(x) & 0x7FFFFFFFu, hy = lm40_hi(y) & 0x7FFFFFFFu;
    if ((hx == 0x7F800000u && lm40_lo(x) == 0u) || (hy == 0x7F800000u && lm40_lo(y) == 0u))
        return LM40_INF; /* an infinity, whatever the other argument */
    if (ax != ax || ay != ay)
        return LM40_NAN;
    if (ax < ay) {
        __f40 t = ax;
        unsigned ht = hx;
        ax = ay, ay = t, hx = hy, hy = ht;
    }
    int ea = (int)(hx >> 23), eb = (int)(hy >> 23);
    if (eb == 0 || ea - eb > 34)
        return ax; /* y is zero or below 2^-33 ulp of the result */
    /* a = |x| 2^-ea in [1, 2), b = |y| 2^-ea */
    __f40 a = lm40_make((hx & 0x007FFFFFu) | 0x3F800000u, lm40_lo(ax));
    __f40 b = lm40_make((hy & 0x007FFFFFu) | ((unsigned)(eb - ea + 127) << 23), lm40_lo(ay));
    __f40 s1, t1, s2, t2, s, t, p, pl;
    lm40_two_prod(a, a, &s1, &t1);
    lm40_two_prod(b, b, &s2, &t2);
    lm40_fast2sum(s1, s2, &s, &t); /* a^2 + b^2 = s + (t + t1 + t2) */
    __f40 r0 = __builtin_sqrtf40(s);
    lm40_two_prod(r0, r0, &p, &pl);
    __f40 d = ((s - p) - pl) + (t + (t1 + t2));
    return lm40_scale(r0 + d * (__f40)(0.5f / (float)r0), ea - 127);
}

// TRLC-LINKS: REQ-TC-1485
__f40 __sharc_sqrt40(__f40 x)
{
    return __builtin_sqrtf40(x);
}
