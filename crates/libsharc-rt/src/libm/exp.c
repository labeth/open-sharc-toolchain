// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* expf, exp2f, exp10f (C11 7.12.6.1, 7.12.6.2; exp10f as in C23 7.12.6.?). Table-driven
 * after Tang, "Table-driven implementation of the exponential function in IEEE
 * floating-point arithmetic", ACM TOMS 15(2), 1989: x = (32 m + j) c/32 + r with c = ln 2
 * (exp2f: c = 1; exp10f: c = log10 2), |r| <= c/64, so
 *     b^x = 2^m * 2^(j/32) * e^(r ln b)  (b the function's base),
 * with 2^(j/32) as an unevaluated sum of two floats and e^s - 1 a degree-4 polynomial
 * (|s| <= ln2/64: truncation below 2^-40). The reduction of expf and exp10f subtracts k c/32
 * in two parts (Cody & Waite, "Software Manual for the Elementary Functions", 1980), the first
 * with few enough bits that k times it is exact. The result is T_HI + (T_HI p + T_LO), one
 * rounding of a sum whose second term is below 2^-6 of the first: at most 0.51 ulp before
 * scaling, and scaling by 2^m is two exact multiplications (or a flush below 2^-126 /
 * overflow to infinity). Measured bounds: docs/libm.md. */
#include "libm.h"

/* 2^(j/32) = T_HI[j] + T_LO[j] (scripts/libm/gen_tables.py exp) */
/* global (not static): the assembly expf reads them by name */
const float __sharc_libm_exp_t_hi[32] = {
    0x1p+0f,
    0x1.059b0ep+0f,
    0x1.0b5586p+0f,
    0x1.11301ep+0f,
    0x1.172b84p+0f,
    0x1.1d4874p+0f,
    0x1.2387a6p+0f,
    0x1.29e9ep+0f,
    0x1.306fep+0f,
    0x1.371a74p+0f,
    0x1.3dea64p+0f,
    0x1.44e086p+0f,
    0x1.4bfdaep+0f,
    0x1.5342b6p+0f,
    0x1.5ab07ep+0f,
    0x1.6247ecp+0f,
    0x1.6a09e6p+0f,
    0x1.71f75ep+0f,
    0x1.7a1148p+0f,
    0x1.82589ap+0f,
    0x1.8ace54p+0f,
    0x1.93737cp+0f,
    0x1.9c4918p+0f,
    0x1.a5503cp+0f,
    0x1.ae89fap+0f,
    0x1.b7f77p+0f,
    0x1.c199bep+0f,
    0x1.cb720ep+0f,
    0x1.d5818ep+0f,
    0x1.dfc974p+0f,
    0x1.ea4afap+0f,
    0x1.f50766p+0f,
};
const float __sharc_libm_exp_t_lo[32] = {
    0.0f,
    -0x1.9d4f52p-25f,
    0x1.9f3122p-25f,
    -0x1.fdb496p-25f,
    -0x1.c15742p-27f,
    -0x1.d2e8cap-25f,
    0x1.ceac48p-25f,
    -0x1.5c0424p-25f,
    0x1.4636e2p-25f,
    -0x1.18aac6p-25f,
    0x1.824684p-25f,
    0x1.8624b4p-30f,
    -0x1.593abcp-25f,
    -0x1.2c561p-25f,
    -0x1.5bd5ecp-27f,
    -0x1.f8b55p-25f,
    0x1.9fcef4p-26f,
    0x1.1d8beep-25f,
    -0x1.829fdp-25f,
    -0x1.accc7cp-26f,
    0x1.15506ep-27f,
    -0x1.e64744p-25f,
    0x1.51f848p-27f,
    -0x1.b83b54p-25f,
    -0x1.a94b14p-26f,
    -0x1.a09438p-25f,
    -0x1.3d56b2p-27f,
    -0x1.8837ccp-27f,
    -0x1.822dbcp-27f,
    -0x1.908c94p-25f,
    0x1.52486cp-27f,
    -0x1.246ebp-26f,
};

/* 2^(k/32) * (1 + p), k = 32 m + j */
// TRLC-LINKS: REQ-TC-062
static inline float libm_exp_finish(int k, float p)
{
    int j = k & 31;
    float th = __sharc_libm_exp_t_hi[j];
    return libm_scale(th + (th * p + __sharc_libm_exp_t_lo[j]), k >> 5);
}

/* e^s - 1 for s = sh + sl (|s| <= ln2/64): sh + (sl + sh^2 q(sh)). With sh = r c rounded and
 * sl its exact remainder (Dekker product) the sum grows with r, so exp2f and exp10f stay
 * monotone (a polynomial in r directly rounds its pieces in opposite directions). */
// TRLC-LINKS: REQ-TC-062
static inline float libm_expm1_pair(float r, float ch, float cl)
{
    float sh = r * ch;
    float rh = libm_asfloat(libm_asuint(r) & 0xfffff000u), rl = r - rh;
    float chh = libm_asfloat(libm_asuint(ch) & 0xfffff000u), chl = ch - chh;
    float sl = (((rh * chh - sh) + (rh * chl + rl * chh)) + rl * chl) + r * cl;
    return sh + (sl + sh * sh * (0x1p-1f + sh * (0x1.555556p-3f + sh * 0x1.555556p-5f)));
}

/* 1.5 * 2^23: adding and subtracting it rounds |z| < 2^22 to an integer */
#define LIBM_SHIFT 0x1.8p+23f

/* Results that are 0, infinity or NaN for |x| at or above the limit (all three functions
 * overflow below it and underflow above minus it). */
// TRLC-LINKS: REQ-TC-062
static inline float libm_exp_special(float x)
{
    if (x != x)
        return x + x;
    return x > 0.0f ? 0x1p+127f * 0x1p+127f : 0.0f;
}

/* e^x = y 2^*m with y in [0.98, 2.03), for |x| < 104 (sinhf, coshf, tanhf in hyp.c) */
// TRLC-LINKS: REQ-TC-062
float __sharc_libm_expk(float x, int *m)
{
    float kf = (x * 0x1.715476p+5f + LIBM_SHIFT) - LIBM_SHIFT;
    int k = (int)kf;
    float r = (x - kf * 0x1.63p-6f) - kf * -0x1.bd0106p-18f;
    float p = r + r * r * (0x1p-1f + r * (0x1.555556p-3f + r * 0x1.555556p-5f));
    int j = k & 31;
    float th = __sharc_libm_exp_t_hi[j];
    *m = k >> 5;
    return th + (th * p + __sharc_libm_exp_t_lo[j]);
}

/* 2^(yh + yl) for |yh| < 152, |yl| <= 2^-20 |yh| (powf in pow.c): exp2f's method with the
 * low part added to the reduced argument */
// TRLC-LINKS: REQ-TC-062
float __sharc_libm_exp2_pair(float yh, float yl)
{
    float kf = (yh * 32.0f + LIBM_SHIFT) - LIBM_SHIFT;
    int k = (int)kf;
    float r = (yh - kf * 0x1p-5f) + yl;
    float p = r * (0x1.62e430p-1f + r * (0x1.ebfbe0p-3f + r * (0x1.c6b08ep-5f + r * 0x1.3b2ab6p-7f)));
    return libm_exp_finish(k, p);
}

#ifdef __SHARC__
/* On the SHARC expf is the assembly below; this C is its cold path (|x| >= 104, NaN) and
 * the specification it reproduces bit for bit. */
#define LIBM_EXPF __sharc_libm_expf_c
#else
#define LIBM_EXPF expf
#endif

// TRLC-LINKS: REQ-TC-062
float LIBM_EXPF(float x)
{
    if (!(__builtin_fabsf(x) < 104.0f))
        return libm_exp_special(x);
    float kf = (x * 0x1.715476p+5f + LIBM_SHIFT) - LIBM_SHIFT; /* rint(x 32/ln2) */
    int k = (int)kf;
    float r = (x - kf * 0x1.63p-6f) - kf * -0x1.bd0106p-18f; /* x - k ln2/32 */
    float p = r + r * r * (0x1p-1f + r * (0x1.555556p-3f + r * 0x1.555556p-5f));
    return libm_exp_finish(k, p);
}

#ifdef __SHARC__
#define LIBM_EXP2F __sharc_libm_exp2f_c
#else
#define LIBM_EXP2F exp2f
#endif

// TRLC-LINKS: REQ-TC-062
float LIBM_EXP2F(float x)
{
    if (!(__builtin_fabsf(x) < 152.0f))
        return libm_exp_special(x);
    float kf = (x * 32.0f + LIBM_SHIFT) - LIBM_SHIFT;
    int k = (int)kf;
    float r = x - kf * 0x1p-5f; /* exact: |r| <= 1/64 and on x's grid */
    return libm_exp_finish(k, libm_expm1_pair(r, 0x1.62e43p-1f, -0x1.05c61p-29f));
}

// TRLC-LINKS: REQ-TC-062
float exp10f(float x)
{
    if (!(__builtin_fabsf(x) < 46.0f))
        return libm_exp_special(x);
    float kf = (x * 0x1.a934f0p+6f + LIBM_SHIFT) - LIBM_SHIFT; /* rint(x 32 log2(10)) */
    int k = (int)kf;
    float r = (x - kf * 0x1.344p-7f) - kf * 0x1.3509f8p-23f; /* x - k log10(2)/32 */
    return libm_exp_finish(k, libm_expm1_pair(r, 0x1.26bb1cp+1f, -0x1.12aabap-25f));
}

/* e^x = 2^*m (hi + *lo) with hi = 2^(j/32) (rounded) for |x| < 104 (expm1f) */
// TRLC-LINKS: REQ-TC-062
float __sharc_libm_exp_pair(float x, int *m, float *lo)
{
    float kf = (x * 0x1.715476p+5f + LIBM_SHIFT) - LIBM_SHIFT;
    int k = (int)kf;
    float r = (x - kf * 0x1.63p-6f) - kf * -0x1.bd0106p-18f;
    float p = r + r * r * (0x1p-1f + r * (0x1.555556p-3f + r * 0x1.555556p-5f));
    int j = k & 31;
    float th = __sharc_libm_exp_t_hi[j];
    *m = k >> 5;
    *lo = th * p + __sharc_libm_exp_t_lo[j];
    return th;
}

/* e^x - 1 = (H - 1) + L with H = 2^m hi, L = 2^m lo (exact scalings); H - 1 as a two-sum,
 * so near 0 (k = 0: H = 1) the result is the polynomial itself, relative accuracy kept. */
// TRLC-LINKS: REQ-TC-062
float expm1f(float x)
{
    float a = __builtin_fabsf(x);
    if (a < 0x1p-25f)
        return x; /* e^x - 1 = x (1 + x/2) rounds to x; keeps -0 and flushed inputs */
    if (!(x < 104.0f))
        return x != x ? x + x : libm_asfloat(0x7f800000u);
    if (x < -18.0f)
        return -1.0f; /* e^x < 2^-25 */
    if (a < 0.35f) {
        /* x + x^2 (1/2 + x/6 + ... + x^7/9!): Taylor to degree 9, truncation below 2^-32
         * relative on |x| < 0.35 */
        float q = 0x1.71de3ap-19f;
        q = 0x1.a01a02p-16f + x * q;
        q = 0x1.a01a02p-13f + x * q;
        q = 0x1.6c16c2p-10f + x * q;
        q = 0x1.111112p-7f + x * q;
        q = 0x1.555556p-5f + x * q;
        q = 0x1.555556p-3f + x * q;
        q = 0.5f + x * q;
        return x + x * x * q;
    }
    int m;
    float lo;
    float hi = __sharc_libm_exp_pair(x, &m, &lo);
    if (x > 20.0f)
        return libm_scale(hi + lo, m); /* the -1 is below 2^-28 of the result */
    float h = libm_scale(hi, m), l = libm_scale(lo, m);
    float s = h - 1.0f;
    float bb = s - h;
    float e = (h - (s - bb)) + (-1.0f - bb);
    return s + (e + l);
}

#ifdef __SHARC__
/* expf(x in R4) -> R0: the C expf above, operation for operation (the same bits), with the
 * constants read from __sharc_libm_expf_k in the move slots of the computations (type 1
 * instructions, compute with a memory move, PGR 9-12) and the table lookups overlapped with the
 * polynomial. |x| >= 104 and NaN go to the C version (a tail jump: the frame is
 * untouched). Registers: R0-R2, R4, R8, R12, I4, I12, M4 (caller-saved). */
const float __sharc_libm_expf_k[8] = {
    104.0f, 0x1.715476p+5f, 0x1.8p+23f, 0x1.63p-6f, -0x1.bd0106p-18f,
    0x1.555556p-5f, 0x1.555556p-3f, 0x1p-1f,
};
asm(
"    .global _expf;\n"
"    .type _expf, @function;\n"
"_expf:\n"
"    I4 = ___sharc_libm_expf_k;\n"
"    F0 = ABS F4, R1 = DM(I4, M6);\n"          /* 104 */
"    COMP(F0, F1), R2 = DM(I4, M6);\n"         /* 32/ln2 */
"    IF GE JUMP ___sharc_libm_expf_c;\n"
"    F0 = F4 * F2, R1 = DM(I4, M6);\n"         /* x 32/ln2; 1.5 2^23 */
"    F0 = F0 + F1;\n"
"    F0 = F0 - F1, R2 = DM(I4, M6);\n"         /* kf; ln2/32 hi */
"    F2 = F0 * F2, R8 = DM(I4, M6);\n"         /* kf hi; ln2/32 lo */
"    R1 = TRUNC F0;\n"                         /* k */
"    F2 = F4 - F2;\n"
"    F0 = F0 * F8, R8 = DM(I4, M6);\n"         /* kf lo; 1/24 */
"    F0 = F2 - F0, R12 = DM(I4, M6);\n"        /* r; 1/6 */
"    R2 = FEXT R1 BY 0:5;\n"                   /* j = k & 31 */
"    F2 = F0 * F8, M4 = R2;\n"
"    F2 = F12 + F2, R8 = DM(I4, M6);\n"        /* 1/2 */
"    I4 = ___sharc_libm_exp_t_hi;\n"
"    F2 = F0 * F2, R4 = DM(M4, I4);\n"         /* th */
"    I4 = ___sharc_libm_exp_t_lo;\n"
"    F2 = F8 + F2, R12 = DM(M4, I4);\n"        /* tlo */
"    F8 = F0 * F0;\n"
"    F2 = F8 * F2;\n"
"    F0 = F0 + F2;\n"                          /* p */
"    F8 = F4 * F0;\n"
"    F8 = F8 + F12;\n"
"    F0 = F4 + F8;\n"
"    R1 = ASHIFT R1 BY -5;\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    F0 = SCALB F0 BY R1;\n"
"    RFRAME;\n"
"    .size _expf, . - _expf;\n"
);
#endif

#ifdef __SHARC__
/* exp2f(x in R4) -> R0: exp2f above, operation for operation (the same bits), r ln2 as a
 * Dekker pair with ln2's 12-bit head and tail as constants (the C computes the same two
 * values). |x| >= 152 and NaN go to the C version. Registers: R0-R2, R4, R8, R12, I4, I12,
 * M4 (caller-saved) and R3, R5 (saved). */
const unsigned __sharc_libm_exp2f_k[12] = {
    0x43180000u, 0x42000000u, 0x4b400000u, 0x3d000000u, /* 152, 32, 1.5 2^23, 2^-5 */
    0xfffff000u, 0x3f317218u, 0x3f317000u, 0x38060000u, /* mask, ln2, its head, tail */
    0xb102e308u,                                         /* ln2 - (float)ln2 */
    0x3d2aaaabu, 0x3e2aaaabu, 0x3f000000u,               /* 1/24, 1/6, 1/2 */
};
asm(
"    .global _exp2f;\n"
"    .type _exp2f, @function;\n"
"_exp2f:\n"
"    I4 = ___sharc_libm_exp2f_k;\n"
"    F0 = ABS F4, R1 = DM(I4, M6);\n"        /* 152 */
"    COMP(F0, F1), R2 = DM(I4, M6);\n"       /* 32 */
"    IF GE JUMP ___sharc_libm_exp2f_c;\n"
"    F0 = F4 * F2, R1 = DM(I4, M6);\n"       /* 1.5 2^23 */
"    F0 = F0 + F1, DM(I7, M7) = R3;\n"
"    F0 = F0 - F1, R2 = DM(I4, M6);\n"       /* kf; 2^-5 */
"    F2 = F0 * F2, DM(I7, M7) = R5;\n"
"    R1 = TRUNC F0;\n"                       /* k */
"    F4 = F4 - F2, R2 = DM(I4, M6);\n"       /* r; mask */
"    R0 = R4 AND R2, R8 = DM(I4, M6);\n"     /* rh; ln2 */
"    F12 = F4 * F8, R2 = DM(I4, M6);\n"      /* sh; head */
"    F8 = F4 - F0;\n"                        /* rl */
"    F3 = F0 * F2;\n"
"    F3 = F3 - F12, R5 = DM(I4, M6);\n"      /* tail */
"    F2 = F8 * F2;\n"
"    F0 = F0 * F5;\n"
"    F5 = F8 * F5, R8 = DM(I4, M6);\n"       /* ln2 lo */
"    F0 = F0 + F2;\n"
"    F3 = F3 + F0;\n"
"    F3 = F3 + F5;\n"
"    F4 = F4 * F8, R2 = DM(I4, M6);\n"       /* 1/24 */
"    F3 = F3 + F4;\n"                        /* sl */
"    F2 = F12 * F2, R8 = DM(I4, M6);\n"      /* 1/6 */
"    F2 = F8 + F2, R8 = DM(I4, M6);\n"       /* 1/2 */
"    F2 = F12 * F2;\n"
"    F2 = F8 + F2;\n"
"    F8 = F12 * F12;\n"
"    F2 = F8 * F2;\n"
"    F3 = F3 + F2;\n"
"    F0 = F12 + F3;\n"                       /* p */
"    R2 = FEXT R1 BY 0:5;\n"
"    M4 = R2;\n"
"    I4 = ___sharc_libm_exp_t_hi;\n"
"    R4 = DM(M4, I4);\n"
"    I4 = ___sharc_libm_exp_t_lo;\n"
"    F8 = F4 * F0, R12 = DM(M4, I4);\n"
"    F8 = F8 + F12;\n"
"    F0 = F4 + F8, R3 = DM(-2, I6);\n"
"    R1 = ASHIFT R1 BY -5;\n"
"    R5 = DM(-3, I6);\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    F0 = SCALB F0 BY R1;\n"
"    RFRAME;\n"
"    .size _exp2f, . - _exp2f;\n"
);
#endif
