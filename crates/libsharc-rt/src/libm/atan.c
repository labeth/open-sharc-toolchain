// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* atanf, atan2f, asinf, acosf (C11 7.12.4.3, 7.12.4.4, 7.12.4.2, 7.12.4.1).
 * atan: the ratio a/b (0 <= a <= b) is reduced with atan(a/b) = atan(c) + atan(t),
 * t = (a - c b)/(b + c a), c in {0, 1/2, 1} (Muller, "Elementary Functions", 3rd ed. 2016,
 * ch. 6; the breakpoints 7/16 and 11/16 keep |t| <= 7/16), so one correctly rounded
 * division per call, and a - c b is exact (Sterbenz). atan t = t + t^3 P(t^2), P a degree-5
 * minimax fit (scripts/libm/fit.py atan 5). atan(c) is a float pair.
 * asin: |x| <= 1/2 directly by x + x^3 P(x^2) (fit.py asin 4); above, asin x =
 * pi/2 - 2 asin(sqrt((1 - |x|)/2)) with the square root s = sh + d as a float pair: sh (12
 * bits, so sh^2 is exact) from an inverse-square-root iteration, d from the exact residual
 * z - sh^2. acos uses the same pieces. Constants such as pi/2 are float pairs and the sums
 * are two-sums (Knuth, TAOCP vol. 2, 4.2.2), so the final rounding dominates.
 * Measured bounds: docs/libm.md. */
#include "libm.h"

#define PIO2_HI 0x1.921fb6p+0f
#define PIO2_LO -0x1.777a5cp-25f
#define PI_HI 0x1.921fb6p+1f
#define PI_LO -0x1.777a5cp-24f
#define PIO4_HI 0x1.921fb6p-1f
#define PIO4_LO -0x1.777a5cp-26f
#define ATANH_HI 0x1.dac67p-2f /* atan(1/2) */
#define ATANH_LO 0x1.586ed4p-28f

// TRLC-LINKS: REQ-TC-062
static inline float libm_two_sum(float a, float b, float *e)
{
    float s = a + b;
    float bb = s - a;
    *e = (a - (s - bb)) + (b - bb);
    return s;
}

/* t + t^3 P(t^2) - t: the odd tail of atan */
// TRLC-LINKS: REQ-TC-062
static inline float libm_atan_tail(float t)
{
    float z = t * t;
    return t * z * (-0x1.555554p-2f + z * (0x1.9998c6p-3f + z * (-0x1.2475b8p-3f
           + z * (0x1.c38366p-4f + z * (-0x1.565634p-4f + z * 0x1.70d268p-5f)))));
}

/* atan(a/b) = hi + *lo for finite 0 <= a <= b, b > 0, b + a finite, b/2 normal */
// TRLC-LINKS: REQ-TC-062
static float libm_atan_ratio(float a, float b, float *lo)
{
    float t, ch, cl;
    if (a < 0.4375f * b) {
        t = a / b;
        ch = 0.0f;
        cl = 0.0f;
    } else if (a < 0.6875f * b) {
        t = (a - 0.5f * b) / (b + 0.5f * a);
        ch = ATANH_HI;
        cl = ATANH_LO;
    } else {
        t = (a - b) / (b + a);
        ch = PIO4_HI;
        cl = PIO4_LO;
    }
    *lo = cl + (t + libm_atan_tail(t));
    return ch;
}

// TRLC-LINKS: REQ-TC-062
float atanf(float x)
{
    unsigned ux = libm_asuint(x);
    unsigned sx = ux & 0x80000000u;
    float a = __builtin_fabsf(x);
    if (a != a)
        return x + x;
    if (a < 0x1p-12f)
        return x; /* atan x = x (1 - x^2/3) rounds to x */
    float r;
    if (a < 0.4375f) {
        r = a + libm_atan_tail(a); /* no division */
    } else if (a <= 1.0f) {
        float lo;
        float hi = libm_atan_ratio(a, 1.0f, &lo);
        r = hi + lo;
    } else {
        /* atan a = pi/2 - atan(1/a) */
        float lo, e;
        float hi = libm_atan_ratio(1.0f, a, &lo);
        float h = libm_two_sum(PIO2_HI, -hi, &e);
        r = h + ((PIO2_LO - lo) + e);
    }
    return libm_asfloat(libm_asuint(r) | sx);
}

// TRLC-LINKS: REQ-TC-062
float atan2f(float y, float x)
{
    unsigned uy = libm_asuint(y), ux = libm_asuint(x);
    unsigned sy = uy & 0x80000000u;
    float a = __builtin_fabsf(y), b = __builtin_fabsf(x);
    if ((uy & 0x7fffffffu) < 0x00800000u)
        a = 0.0f;
    if ((ux & 0x7fffffffu) < 0x00800000u)
        b = 0.0f;
    if (a != a || b != b)
        return x + y;
    float r;
    int xneg = (int)(ux >> 31);
    if (a == 0.0f) {
        r = xneg ? PI_HI : 0.0f; /* atan2(+-0, -0 or x < 0) = +-pi */
    } else if (b == 0.0f) {
        r = PIO2_HI;
    } else if (a == b && a > 0x1.fffffep+127f) { /* both infinite */
        r = xneg ? 0x1.2d97c8p+1f : PIO4_HI; /* 3 pi/4 rounded */
    } else if (b > 0x1.fffffep+127f) {
        r = xneg ? PI_HI : 0.0f;
    } else if (a > 0x1.fffffep+127f) {
        r = PIO2_HI;
    } else {
        /* keep b + a finite and b/2 normal (exact power-of-two scaling) */
        float m = a > b ? a : b;
        if (m > 0x1p+126f) {
            a *= 0x1p-4f;
            b *= 0x1p-4f;
        } else if (m < 0x1p-100f) {
            a *= 0x1p+64f;
            b *= 0x1p+64f;
        }
        float hi, lo, e;
        if (a <= b) {
            hi = libm_atan_ratio(a, b, &lo);
            hi = libm_two_sum(hi, lo, &lo);
        } else {
            float h = libm_atan_ratio(b, a, &lo);
            hi = libm_two_sum(PIO2_HI, -h, &e);
            lo = (PIO2_LO - lo) + e;
        }
        if (xneg) {
            float h = libm_two_sum(PI_HI, -hi, &e);
            hi = h;
            lo = (PI_LO - lo) + e;
        }
        r = hi + lo;
    }
    return libm_asfloat(libm_asuint(r) | sy);
}

/* x + x^3 P(x^2) - x: the odd tail of asin on |x| <= 1/2 */
// TRLC-LINKS: REQ-TC-062
static inline float libm_asin_tail(float x)
{
    float z = x * x;
    return x * z * (0x1.5555c8p-3f + z * (0x1.3301e2p-4f + z * (0x1.747e7cp-5f
           + z * (0x1.8c2624p-6f + z * 0x1.596f14p-5f))));
}

/* sqrt z = sh + *d for 0 <= z <= 1/4: sh of 12 bits from an inverse square root (bit seed
 * and three Newton steps, Lomont 2003), *d = (z - sh^2)/(2 sh + d) by one correction step */
// TRLC-LINKS: REQ-TC-062
static float libm_sqrt_pair(float z, float *d)
{
    float h = 0.5f * z;
    float r = libm_asfloat(0x5f3759dfu - (libm_asuint(z) >> 1));
    r = r * (1.5f - h * r * r);
    r = r * (1.5f - h * r * r);
    r = r * (1.5f - h * r * r);
    float s = z * r;
    float sh = libm_asfloat(libm_asuint(s) & 0xfffff000u);
    float c = z - sh * sh; /* exact */
    float d0 = c * (0.5f * r);
    *d = d0 + d0 * d0 * (0.5f * r);
    return sh;
}

// TRLC-LINKS: REQ-TC-062
float asinf(float x)
{
    unsigned sx = libm_asuint(x) & 0x80000000u;
    float a = __builtin_fabsf(x);
    if (!(a <= 1.0f))
        return libm_asfloat(0x7fc00000u); /* |x| > 1 or NaN */
    if (a < 0x1p-12f)
        return x;
    float r;
    if (a <= 0.5f) {
        r = a + libm_asin_tail(a);
    } else {
        /* pi/2 - 2 asin s, s = sqrt((1 - a)/2) <= 1/2 */
        float z = (1.0f - a) * 0.5f, d, e;
        float sh = libm_sqrt_pair(z, &d);
        float s = sh + d;
        float h = libm_two_sum(PIO2_HI, -2.0f * sh, &e);
        r = h + (e + (PIO2_LO - 2.0f * (d + libm_asin_tail(s))));
    }
    return libm_asfloat(libm_asuint(r) | sx);
}

// TRLC-LINKS: REQ-TC-062
float acosf(float x)
{
    float a = __builtin_fabsf(x);
    if (!(a <= 1.0f))
        return libm_asfloat(0x7fc00000u);
    float e;
    if (a <= 0.5f) {
        /* pi/2 - asin x */
        float h = libm_two_sum(PIO2_HI, -x, &e);
        return h + (e + (PIO2_LO - libm_asin_tail(x)));
    }
    float z = (1.0f - a) * 0.5f, d;
    float sh = libm_sqrt_pair(z, &d);
    float s = sh + d;
    float t = d + libm_asin_tail(s); /* asin s = sh + t */
    if (x > 0.0f)
        return 2.0f * sh + 2.0f * t;
    float h = libm_two_sum(PI_HI, -2.0f * sh, &e);
    return h + (e + (PI_LO - 2.0f * t));
}
