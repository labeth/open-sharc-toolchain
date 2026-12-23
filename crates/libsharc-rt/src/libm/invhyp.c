// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* asinhf, acoshf, atanhf (C11 7.12.5.2, 7.12.5.1, 7.12.5.3). Each is a logarithm of an
 * argument that is kept as a float pair, so that the only rounding worth counting is the
 * last addition:
 *     asinh x = log(x + sqrt(x^2 + 1)),  acosh x = log(x + sqrt(x^2 - 1)),
 *     atanh x = log((1 + x)/(1 - x))/2.
 * x^2 +- 1 is a pair (Dekker's exact product, "A floating-point technique for extending the
 * available precision", Numerische Mathematik 18, 1971, and Knuth's two-sum), its square
 * root a pair from an inverse square root iteration and the exact residual (as hypotf in
 * pow.c), the sum with x a pair again; (1 + x)/(1 - x) is the rounded quotient of the two
 * rounded sums plus its exact residual. log(wh + wl) = log wh + wl/wh with log.c's core,
 * which returns a pair with relative error near 2^-33; wl/wh is below 2^-22 of the result,
 * so its own rounding does not count. The results there are at least 0.24.
 * Where the logarithm would cancel the functions are polynomials (minimax fits,
 * scripts/libm/fit.py asinh, atanh, acosh1): x + x^3 P(x^2) for |x| < 1/4, and
 * acosh(1 + t) = sqrt(2t) (1 + t Q(t)) for t < 1/4 with sqrt(2t) as a pair. From 2^13 on
 * asinh and acosh are log x + ln 2 (the missing 1/(4 x^2) is below 2^-28 of the result).
 * Measured bounds: docs/libm.md. */
#include "libm.h"

float __sharc_libm_log_pair(float x, float *lo);

// TRLC-LINKS: REQ-TC-1584
static inline float libm_two_sum(float a, float b, float *e)
{
    float s = a + b;
    float bb = s - a;
    *e = (a - (s - bb)) + (b - bb);
    return s;
}

/* a b = hi + *lo exactly (Dekker; the heads are the upper 12 significant bits) */
// TRLC-LINKS: REQ-TC-1584
static inline float libm_two_prod(float a, float b, float *lo)
{
    float p = a * b;
    float ah = libm_asfloat(libm_asuint(a) & 0xfffff000u), al = a - ah;
    float bh = libm_asfloat(libm_asuint(b) & 0xfffff000u), bl = b - bh;
    *lo = ((ah * bh - p) + (ah * bl + al * bh)) + al * bl;
    return p;
}

/* sqrt(sh + sl) = s + *c for sh >= 0 (zero gives zero) and |sl| <= 2^-22 sh: r = 1/sqrt(sh)
 * from a bit seed (within 3.5 %) and three Newton steps, s = sh r, and the residual
 * sh + sl - s^2, formed exactly, times r/2. */
// TRLC-LINKS: REQ-TC-1584
static inline float libm_sqrt_pair2(float sh, float sl, float *c)
{
    float h = 0.5f * sh;
    float r = libm_asfloat(0x5f3759dfu - (libm_asuint(sh) >> 1));
    r = r * (1.5f - h * r * r);
    r = r * (1.5f - h * r * r);
    r = r * (1.5f - h * r * r);
    float s = sh * r;
    float ql;
    float qh = libm_two_prod(s, s, &ql);
    *c = (((sh - qh) - ql) + sl) * (0.5f * r);
    return s;
}

/* log(wh + wl) for wh >= 1.25, |wl| <= 2^-22 wh */
// TRLC-LINKS: REQ-TC-1584
static inline float libm_log_of_pair(float wh, float wl)
{
    float lo;
    float hi = __sharc_libm_log_pair(wh, &lo);
    return hi + (lo + wl / wh);
}

/* log x + ln 2 for x >= 2^13 (ln 2 as 0x1.62e43p-1 - 0x1.05c61p-29) */
// TRLC-LINKS: REQ-TC-1584
static inline float libm_log_of_twice(float x)
{
    float lo;
    float hi = __sharc_libm_log_pair(x, &lo);
    float t = hi + 0x1.62e43p-1f;
    float e = (hi - t) + 0x1.62e43p-1f; /* exact: hi > ln 2 */
    return t + (e + (lo - 0x1.05c61p-29f));
}

// TRLC-LINKS: REQ-TC-1584
float asinhf(float x)
{
    unsigned ux = libm_asuint(x);
    unsigned sx = ux & 0x80000000u, ax = ux & 0x7fffffffu;
    if (ax < 0x39800000u)
        return x; /* |x| < 2^-12: x - x^3/6 rounds to x; keeps -0 and flushed inputs */
    if (ax >= 0x7f800000u)
        return ax == 0x7f800000u ? x : libm_asfloat(0x7fc00000u);
    float a = libm_asfloat(ax), r;
    if (ax < 0x3e800000u) { /* below 1/4 */
        float z = a * a;
        float p = -0x1.555556p-3f + z * (0x1.33331ep-4f + z * (-0x1.6daa6cp-5f
            + z * (0x1.ee9ac6p-6f + z * -0x1.3ec158p-6f)));
        r = a + a * z * p;
    } else if (ax >= 0x46000000u) { /* from 2^13 */
        r = libm_log_of_twice(a);
    } else {
        float pl, sl, c, wl;
        float ph = libm_two_prod(a, a, &pl);
        float sh = libm_two_sum(ph, 1.0f, &sl);
        float s = libm_sqrt_pair2(sh, sl + pl, &c);
        float wh = libm_two_sum(s, a, &wl);
        r = libm_log_of_pair(wh, wl + c);
    }
    return libm_asfloat(libm_asuint(r) | sx);
}

// TRLC-LINKS: REQ-TC-1585
float acoshf(float x)
{
    unsigned ux = libm_asuint(x);
    if ((int)ux < 0x3f800000)
        return libm_asfloat(0x7fc00000u); /* below 1, negative numbers included */
    if (ux >= 0x7f800000u)
        return ux == 0x7f800000u ? x : libm_asfloat(0x7fc00000u);
    if (ux >= 0x46000000u) /* from 2^13 */
        return libm_log_of_twice(x);
    float c;
    if (ux < 0x3fa00000u) { /* below 5/4 */
        float t = x - 1.0f; /* exact */
        float s = libm_sqrt_pair2(2.0f * t, 0.0f, &c);
        float q = -0x1.555554p-4f + t * (0x1.33320cp-6f + t * (-0x1.6d601ap-8f
            + t * (0x1.e682fap-10f + t * -0x1.16eebep-11f)));
        return s + (c + s * (t * q));
    }
    float pl, sl, wl;
    float ph = libm_two_prod(x, x, &pl);
    float sh = libm_two_sum(ph, -1.0f, &sl);
    float s = libm_sqrt_pair2(sh, sl + pl, &c);
    float wh = libm_two_sum(x, s, &wl);
    return libm_log_of_pair(wh, wl + c);
}

// TRLC-LINKS: REQ-TC-1586
float atanhf(float x)
{
    unsigned ux = libm_asuint(x);
    unsigned sx = ux & 0x80000000u, ax = ux & 0x7fffffffu;
    if (ax < 0x39800000u)
        return x; /* |x| < 2^-12: x + x^3/3 rounds to x; keeps -0 and flushed inputs */
    if (ax >= 0x3f800000u) /* +-1: an infinity of x's sign; beyond, and NaN: NaN */
        return libm_asfloat(ax == 0x3f800000u ? (sx | 0x7f800000u) : 0x7fc00000u);
    float a = libm_asfloat(ax), r;
    if (ax < 0x3e800000u) { /* below 1/4 */
        float z = a * a;
        float p = 0x1.555556p-2f + z * (0x1.99999cp-3f + z * (0x1.24919cp-3f
            + z * (0x1.c75becp-4f + z * (0x1.6e8324p-4f + z * 0x1.7daf2p-4f))));
        r = a + a * z * p;
    } else {
        float nl, dl, pl;
        float nh = libm_two_sum(1.0f, a, &nl);
        float dh = libm_two_sum(1.0f, -a, &dl);
        float q = nh / dh;
        float ph = libm_two_prod(q, dh, &pl);
        /* the quotient is q (1 + rho), rho = (nh + nl - q (dh + dl))/(q dh) */
        float rho = ((((nh - ph) - pl) + nl) - q * dl) / ph;
        float lo;
        float hi = __sharc_libm_log_pair(q, &lo);
        r = 0.5f * (hi + (lo + rho));
    }
    return libm_asfloat(libm_asuint(r) | sx);
}
