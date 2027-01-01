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

#ifdef __SHARC__
#define LIBM_ATAN2F __sharc_libm_atan2f_c
#else
#define LIBM_ATAN2F atan2f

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
#endif

// TRLC-LINKS: REQ-TC-062
float LIBM_ATAN2F(float y, float x)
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

#ifndef __SHARC__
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
#endif

// TRLC-LINKS: REQ-TC-062
float acosf(float x)
{
    float a = __builtin_fabsf(x);
    if (!(a <= 1.0f))
        return libm_asfloat(0x7fc00000u);
    /* FastTwoSum: |x| <= 1/2 here and 2 sh <= 1 below. */
    if (a <= 0.5f) {
        /* pi/2 - asin x */
        float h = PIO2_HI - x;
        float e = (PIO2_HI - h) - x;
        return h + (e + (PIO2_LO - libm_asin_tail(x)));
    }
    float z = (1.0f - a) * 0.5f, d;
    float sh = libm_sqrt_pair(z, &d);
    float s = sh + d;
    float t = d + libm_asin_tail(s); /* asin s = sh + t */
    if (x > 0.0f)
        return 2.0f * sh + 2.0f * t;
    float h = PI_HI - 2.0f * sh;
    float e = (PI_HI - h) - 2.0f * sh;
    return h + (e + (PI_LO - 2.0f * t));
}

#ifdef __SHARC__
/* Polynomial shared by both entry points. F0 = t, I4 at the top coefficient.
 * Keep t^3 separate from Horner's chain to reproduce the C rounding. */
#define ATAN_POLY(last_load) \
"    F1 = F0 * F0, R2 = DM(I4, M6);\n" \
"    F2 = F1 * F2, R12 = DM(I4, M6);\n" \
"    F2 = F12 + F2, R12 = DM(I4, M6);\n" \
"    F2 = F1 * F2;\n" \
"    F2 = F12 + F2, R12 = DM(I4, M6);\n" \
"    F2 = F1 * F2;\n" \
"    F2 = F12 + F2, R12 = DM(I4, M6);\n" \
"    F2 = F1 * F2;\n" \
"    F2 = F12 + F2, R12 = DM(I4, M6);\n" \
"    F2 = F1 * F2;\n" \
"    F1 = F0 * F1;\n" \
"    F2 = F12 + F2;\n" \
"    F1 = F1 * F2, I12 = DM(M7, I6);\n" \
"    F0 = F0 + F1" last_load ";\n"

/* F2 = biased estimate of F6/F1, low by < 1/2 ulp in magnitude.
 * Truncating it therefore gives RN or RN-1. The binade is the true one
 * except when the significands A == B: then use one extra bit, as for
 * A < B. No tie: (2q+1) B cannot be divisible by 2^24. A zero numerator
 * gives q = 0 and a negative residual, so needs no branch. */
#define ATAN_ROUND \
"    R0 = MANT F6;\n" \
"    R12 = MANT F1;\n" \
"    R1 = MANT F2;\n" \
"    BIT SET MODE1 0x10000;\n" \
"    COMP(R0, R12);\n" \
"    IF LE R0 = R0 + R0;\n" \
"    R0 = LSHIFT R0 BY 16;\n" \
"    R12 = LSHIFT R12 BY -8;\n" \
"    R1 = LSHIFT R1 BY -7;\n" \
"    R1 = BSET R1 BY 0;\n" \
"    R1 = R1 * R12 (SSI);\n" \
"    I4 = ___sharc_libm_atan_k + 3;\n" \
"    R1 = R0 - R1, R0 = R2;\n" \
"    R1 = PASS R1;\n" \
"    IF GT R0 = R0 + 1;\n"

const unsigned __sharc_libm_atan_k[] = {
    0x3ee00000u, 0x3f800000u, 0x3f300000u, /* 7/16, 1, 11/16 */
    0x3d386934u, 0xbdab2b1au, 0x3de1c1b3u, 0xbe123adcu, 0x3e4ccc63u, 0xbeaaaaaau,
    0xb33bbd2eu, 0x3fc90fdbu,
};

/* For a > 16/7 the reduction is just 1/a. Use the compiler's biased
 * Goldschmidt estimate (isel/fdiv.rs), with numerator 1. The exact scaled
 * reciprocal is 2^47/B, B the 24-bit significand, so the low word of
 * 2^48 - (2q+1)B is simply -(2q+1)B. The estimate rounds to the right
 * integer or one below it, and the residual fits a signed word. */
asm(
"    .global _atanf;\n"
"    .type _atanf, @function;\n"
"_atanf:\n"
"    I4 = ___sharc_libm_atan_k;\n"
"    R0 = BCLR R4 BY 31, R1 = DM(I4, M6);\n"
"    COMP(R0, R1), R1 = DM(I4, M6);\n"
"    IF LT JUMP .L_atan_near (DB);\n"
"    R12 = 0x39800000;\n"
"    COMP(R0, R1), R2 = DM(I4, M6);\n"
"    IF GT JUMP .L_atan_large;\n"
/* 7/16 <= a <= 1: b = 1, and neither a swap nor a quadrant
 * correction follows the polynomial. */
"    I4 = ___sharc_libm_atan2_k + 4;\n"
"    COMP(R0, R2), DM(I7, M7) = R3;\n"
"    IF GE JUMP .L_atan_unit (DB);\n"
"    DM(I7, M7) = R5;\n"
"    DM(I7, M7) = R6;\n"
"    R12 = DM(I4, M6);\n"
"    F2 = F0 * F12, R3 = DM(I4, M6);\n"
"    F6 = F0 - F12, R5 = DM(I4, M6);\n"
"    JUMP .L_atan_unit_div (DB);\n"
"    F1 = F1 + F2;\n"
"    MODIFY(I4, 2);\n"
".L_atan_unit:\n"
"    MODIFY(I4, 3);\n"
"    F6 = F0 - F1, R3 = DM(I4, M6);\n"
"    F1 = F1 + F0, R5 = DM(I4, M6);\n"
".L_atan_unit_div:\n"
/* Both reductions leave I4 on the two bias constants. Load the first
 * while the extended-precision mode change takes effect. */
"    BIT CLR MODE1 0x10000;\n"
"    R8 = DM(I4, M6);\n"
"    F2 = RECIPS F1, R0 = DM(I4, M6);\n"
"    F12 = F2 * F1;\n"
"    F8 = F8 - F0;\n"
"    F0 = F2 * F6, F2 = F8 - F12;\n"
"    F12 = F2 * F12;\n"
"    F0 = F2 * F0;\n"
"    F12 = F8 - F12;\n"
"    F2 = F12 * F0;\n"
ATAN_ROUND
ATAN_POLY(", R6 = DM(-4, I6)")
"    F0 = F5 + F0, R5 = DM(-3, I6);\n"
"    F0 = F3 + F0, R3 = DM(-2, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    F0 = F0 COPYSIGN F4;\n"
"    RFRAME;\n"
".L_atan_large:\n"
"    R12 = 0x40124926;\n" /* first a with RN(7a/16) > 1 */
"    COMP(R0, R12), R12 = R0;\n"
"    IF LT JUMP .L_atan_mid (DB);\n"
"    I4 = ___sharc_libm_atan2_k + 9;\n"
"    R2 = 0x4d800000;\n"
"    COMP(R12, R2), R8 = DM(I4, M6);\n"
"    IF GE JUMP .L_atan_limit;\n"
"    BIT CLR MODE1 0x10000;\n"
"    R1 = FEXT R12 BY 23:8, R2 = DM(I4, M6);\n"
"    F8 = F8 - F2, R2 = DM(I4, M6);\n"
"    F0 = RECIPS F12, DM(I7, M7) = R3;\n"
"    F3 = F0 * F12;\n"
"    R1 = R1 - R2;\n"
"    F2 = F8 - F3;\n"
"    F3 = F2 * F3;\n"
"    F0 = F2 * F0;\n"
"    F2 = F8 - F3;\n"
"    F0 = F2 * F0;\n"
"    R2 = MANT F12;\n"
"    R0 = FIX F0 BY R1;\n"
"    BIT SET MODE1 0x10000;\n"
"    I4 = ___sharc_libm_atan_k + 3;\n"
"    R2 = LSHIFT R2 BY -8;\n"
"    R3 = R0 + R0;\n"
"    R3 = R3 + 1;\n"
"    R3 = R3 * R2 (SSI);\n"
"    R2 = PASS R3, R3 = DM(-2, I6);\n"
"    IF LT R0 = R0 + 1;\n"
"    R1 = -R1;\n"
"    F0 = FLOAT R0 BY R1;\n"
ATAN_POLY(", R2 = DM(I4, M6)")
"    F0 = F2 - F0, R1 = DM(I4, M6);\n"
"    F0 = F1 + F0;\n"
"    JUMP (M14, I12) (DB);\n"
"    F0 = F0 COPYSIGN F4;\n"
"    RFRAME;\n"
".L_atan_near:\n"
"    COMP(R0, R12), I12 = DM(M7, I6);\n"
"    IF LT JUMP .L_atan_tiny;\n"
ATAN_POLY("")
"    JUMP (M14, I12) (DB);\n"
"    F0 = F0 COPYSIGN F4;\n"
"    RFRAME;\n"
".L_atan_tiny:\n"
"    JUMP (M14, I12) (DB);\n"
"    R0 = R4;\n"
"    RFRAME;\n"
/* 1/|x| <= 2^-28 cannot cross the nearest rounding midpoint of pi/2.
 * Keep the C x+x behavior for NaNs. */
".L_atan_limit:\n"
"    R1 = 0x7f800000;\n"
"    R0 = 0x3fc90fdb;\n"
"    F0 = F0 COPYSIGN F4, I12 = DM(M7, I6);\n"
"    COMP(R12, R1);\n"
"    JUMP (M14, I12) (DB);\n"
"    IF GT F0 = F4 + F4;\n"
"    RFRAME;\n"
".L_atan_mid:\n"
"    R8 = 0x3f800000;\n"
"    COMP(R0, R8), R1 = R8;\n"
"    IF GT R0 = PASS R1, R1 = R0;\n"
"    I4 = ___sharc_libm_atan2_k + 3;\n"
"    JUMP .L_atan_reduce (DB);\n"
"    DM(I7, M7) = R3;\n"
"    DM(I7, M7) = R5;\n"
"    .size _atanf, . - _atanf;\n"
);

/* Bounds keep every nonzero reduced numerator, denominator and quotient
 * normal, including intermediate products. Leave zeros, specials and
 * scaling to C. R4/R8 hold the original arguments until reconstruction. */
const unsigned __sharc_libm_atan2_k[] = {
    0x2b800000u, 0x53800000u, 0x3ee00000u, 0x3f300000u, 0x3f000000u,
    0x3eed6338u, 0x31ac376au, 0x3f490fdbu, 0xb2bbbd2eu,
    0x40000000u, 0x32000000u, 103u, /* atanf reads the three too */
};
asm(
"    .global _atan2f;\n"
"    .type _atan2f, @function;\n"
"_atan2f:\n"
"    I4 = ___sharc_libm_atan2_k;\n"
"    R0 = BCLR R4 BY 31, R2 = DM(I4, M6);\n"
"    R1 = BCLR R8 BY 31, R12 = DM(I4, M6);\n"
"    COMP(R0, R1);\n"
"    IF GT R0 = PASS R1, R1 = R0;\n"
"    COMP(R0, R2);\n"
"    IF LT JUMP ___sharc_libm_atan2f_c;\n"
"    COMP(R1, R12), R2 = DM(I4, M6);\n"
"    IF GT JUMP ___sharc_libm_atan2f_c;\n"
"    F2 = F1 * F2, DM(I7, M7) = R3;\n"
"    COMP(F0, F2), DM(I7, M7) = R5;\n"
"    IF LT JUMP .L_atan_div (DB);\n"
"    R3 = 0;\n"
"    R5 = 0;\n"
".L_atan_reduce:\n"
"    R2 = DM(I4, M6);\n"
"    F2 = F1 * F2, R12 = DM(I4, M6);\n"
"    COMP(F0, F2), R3 = DM(I4, M6);\n"
"    IF GE JUMP .L_atan_one;\n"
"    F2 = F12 * F1, R5 = DM(I4, M6);\n"
"    F12 = F12 * F0;\n"
"    JUMP .L_atan_div (DB);\n"
"    F0 = F0 - F2;\n"
"    F1 = F1 + F12;\n"
".L_atan_one:\n"
"    MODIFY(I4, 1);\n"
"    F2 = F1 + F0, R3 = DM(I4, M6);\n"
"    F0 = F0 - F1, R5 = DM(I4, M6);\n"
"    R1 = R2;\n"
".L_atan_div:\n"
"    I4 = ___sharc_libm_atan2_k + 9;\n"
"    BIT CLR MODE1 0x10000;\n"
"    DM(I7, M7) = R6;\n"
"    F2 = RECIPS F1, R6 = R0;\n"
"    F12 = F2 * F1, DM(I7, M7) = R9;\n"
"    R9 = DM(I4, M6);\n"
"    R0 = DM(I4, M6);\n"
"    F9 = F9 - F0;\n"
"    F0 = F2 * F6, F2 = F9 - F12;\n"
"    F12 = F2 * F12;\n"
"    F0 = F2 * F0;\n"
"    F12 = F9 - F12, R9 = DM(-5, I6);\n"
"    F2 = F12 * F0;\n"
ATAN_ROUND
ATAN_POLY(", R2 = DM(I4, M6)")
"    F0 = F5 + F0, R5 = DM(-3, I6);\n"
"    F1 = ABS F4, R6 = DM(I4, M6);\n"
"    COMP(R1, R8);\n"
"    IF GT JUMP .L_atan_other;\n"
/* With x positive and |y| <= x, adding the error back to an already
 * nearest-even sum rounds to that same sum. */
"    F0 = F3 + F0, R3 = DM(-2, I6);\n"
"    R6 = DM(-4, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    F0 = F0 COPYSIGN F4;\n"
"    RFRAME;\n"
".L_atan_other:\n"
"    F12 = ABS F8;\n"
"    COMP(F1, F12);\n"
"    IF GT JUMP .L_atan_swap;\n"
"    F1 = F3 + F0;\n"
"    JUMP .L_atan_left (DB);\n"
"    F2 = F1 - F3;\n"
"    F0 = F0 - F2, R3 = DM(-2, I6);\n"
".L_atan_swap:\n"
"    F1 = F6 - F3;\n"
"    F6 = F6 - F1;\n"
"    F6 = F6 - F3;\n"
"    F0 = F2 - F0;\n"
"    F0 = F0 + F6;\n"
"    R8 = PASS R8, R3 = DM(-2, I6);\n"
"    IF GE JUMP .L_atan_finish;\n"
".L_atan_left:\n"
"    R2 = 0x40490fdb;\n"
"    R12 = 0xb3bbbd2e;\n"
"    F6 = F2 - F1;\n"
"    F2 = F2 - F6;\n"
"    F2 = F2 - F1;\n"
"    F0 = F12 - F0;\n"
"    F0 = F0 + F2, R1 = R6;\n"
".L_atan_finish:\n"
"    F0 = F1 + F0, R6 = DM(-4, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    F0 = F0 COPYSIGN F4;\n"
"    RFRAME;\n"
"    .size _atan2f, . - _atan2f;\n"
);

/* Keep the C bit seed, all three refinements and the split root. For the
 * subtraction pi/2 - 2 sh, FastTwoSum suffices since 2 sh <= 1. */
const unsigned __sharc_libm_asin_k[] = {
    0x3f800000u, 0x39800000u, 0x3f000000u, /* 1, 2^-12, 1/2 */
    0x5f3759dfu, 0x3fc00000u, 0xfffff000u, 0x3fc90fdbu,
    0x3d2cb78au, 0x3cc61312u, 0x3d3a3f3eu, 0x3d9980f1u, 0x3e2aaae4u,
    0xb33bbd2eu, 0x3f000000u,
};
asm(
"    .global _asinf;\n"
"    .type _asinf, @function;\n"
"_asinf:\n"
"    I4 = ___sharc_libm_asin_k;\n"
"    R0 = BCLR R4 BY 31, R1 = DM(I4, M6);\n"
"    COMP(R0, R1), R2 = DM(I4, M6);\n"
"    IF GT JUMP .L_asin_special;\n"
"    COMP(R0, R2), R8 = DM(I4, M6);\n"
"    IF LT JUMP .L_asin_special;\n"
"    COMP(R0, R8), R12 = DM(I4, M6);\n"
"    IF LE JUMP .L_asin_small;\n"
"    F1 = F1 - F0, DM(I7, M7) = R3;\n"
"    F1 = F1 * F8, DM(I7, M7) = R5;\n" /* z */
"    R0 = LSHIFT R1 BY -1, R5 = DM(I4, M6);\n"
"    R0 = R12 - R0, R12 = DM(I4, M6);\n"
"    F2 = F1 * F8;\n"
"    F3 = F2 * F0;\n"
"    F3 = F3 * F0;\n"
"    F3 = F5 - F3;\n"
"    F0 = F0 * F3;\n"
"    F3 = F2 * F0;\n"
"    F3 = F3 * F0;\n"
"    F3 = F5 - F3;\n"
"    F0 = F0 * F3;\n"
"    F3 = F2 * F0;\n"
"    F3 = F3 * F0;\n"
"    F3 = F5 - F3;\n"
"    F0 = F0 * F3;\n"
"    F3 = F1 * F0;\n"
"    R3 = R3 AND R12, R12 = DM(I4, M6);\n" /* sh */
"    F2 = F3 * F3;\n"
"    F0 = F0 * F8;\n"
"    F1 = F1 - F2;\n"
"    F1 = F1 * F0;\n"
"    F2 = F1 * F1;\n"
"    F2 = F2 * F0;\n"
"    F5 = F1 + F2;\n" /* d */
"    F0 = F3 + F5;\n"
"    F3 = F3 + F3;\n"
"    F8 = F12 - F3;\n" /* h */
"    JUMP .L_asin_tail (DB);\n"
"    F12 = F12 - F8;\n"
"    F3 = F12 - F3;\n" /* e */
".L_asin_small:\n"
"    MODIFY(I4, 3);\n"
"    R8 = R0;\n"
".L_asin_tail:\n"
"    F1 = F0 * F0, R2 = DM(I4, M6);\n"
"    F2 = F1 * F2, R12 = DM(I4, M6);\n"
"    F0 = F0 * F1;\n"
"    F2 = F12 + F2, R12 = DM(I4, M6);\n"
"    F2 = F1 * F2;\n"
"    F2 = F12 + F2, R12 = DM(I4, M6);\n"
"    F2 = F1 * F2;\n"
"    F2 = F12 + F2, R12 = DM(I4, M6);\n"
"    F2 = F1 * F2;\n"
"    F2 = F12 + F2, R12 = DM(I4, M6);\n"
"    F0 = F0 * F2, R1 = DM(I4, M6);\n"
"    COMP(R8, R1), I12 = DM(M7, I6);\n"
"    IF LE JUMP .L_asin_add;\n"
"    F0 = F5 + F0;\n"
"    F0 = F0 + F0, R5 = DM(-3, I6);\n"
"    F0 = F12 - F0;\n"
"    F0 = F3 + F0, R3 = DM(-2, I6);\n"
".L_asin_add:\n"
"    F0 = F8 + F0;\n"
"    JUMP (M14, I12) (DB);\n"
"    F0 = F0 COPYSIGN F4;\n"
"    RFRAME;\n"
".L_asin_special:\n"
"    COMP(R0, R1), I12 = DM(M7, I6);\n"
"    R0 = 0x7fc00000;\n"
"    JUMP (M14, I12) (DB);\n"
"    IF LT R0 = PASS R4;\n"
"    RFRAME;\n"
"    .size _asinf, . - _asinf;\n"
);
#endif
