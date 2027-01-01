// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* powf, hypotf, cbrtf (C11 7.12.7.4, 7.12.7.3, 7.12.7.1).
 * powf: x^y = 2^(y log2 x) with log2 x as a float pair (log.c's core, multiplied by 1/ln2
 * with Dekker's exact products of 12-bit halves, "A floating-point technique for extending
 * the available precision", Numerische Mathematik 18, 1971), y log2 x as a float pair the same way,
 * and exp.c's 2^(hi + lo); the pair keeps about 2^-33 relative, so |y log2 x| up to 150 still
 * costs under 0.2 ulp before the final rounding. The special cases follow C11 F.10.4.4 with
 * subnormal arguments read as zero.
 * hypotf: a^2 + b^2 as a float pair (Dekker squares) after exact power-of-two scaling, its
 * square root from an inverse square root iteration plus one correction with the exact
 * residual.
 * cbrtf: |x| scaled by 2^(-3j) into [1, 8), an inverse cube root by a bit seed and Newton
 * steps r <- r + r (1 - a r^3)/3 (no division), y = a r^2, then one correction with the
 * residual a - y^3 formed with exact products. Measured bounds: docs/libm.md. */
#include "libm.h"

float __sharc_libm_log_pair(float x, float *lo);
float __sharc_libm_exp2_pair(float yh, float yl);

// TRLC-LINKS: REQ-TC-062
static inline float libm_two_sum(float a, float b, float *e)
{
    float s = a + b;
    float bb = s - a;
    *e = (a - (s - bb)) + (b - bb);
    return s;
}

/* the upper 12 significant bits of x (x - result is exact and has at most 12 bits) */
// TRLC-LINKS: REQ-TC-062
static inline float libm_head12(float x)
{
    return libm_asfloat(libm_asuint(x) & 0xfffff000u);
}

/* a b = hi + *lo exactly (Dekker) */
// TRLC-LINKS: REQ-TC-062
static inline float libm_two_prod(float a, float b, float *lo)
{
    float p = a * b;
    float ah = libm_head12(a), al = a - ah;
    float bh = libm_head12(b), bl = b - bh;
    *lo = ((ah * bh - p) + (ah * bl + al * bh)) + al * bl;
    return p;
}

/* 0: y is not an integer, 1: odd integer, 2: even integer */
// TRLC-LINKS: REQ-TC-062
static int libm_int_kind(unsigned uy)
{
    int e = (int)((uy >> 23) & 0xff) - 127;
    if (e < 0)
        return (uy & 0x7fffffffu) == 0 ? 2 : 0;
    if (e > 23)
        return 2;
    unsigned m = (uy & 0x007fffffu) | 0x00800000u;
    if (m & ((1u << (23 - e)) - 1u))
        return 0;
    return ((m >> (23 - e)) & 1u) ? 1 : 2;
}

#ifdef __SHARC__
#define LIBM_POWF __sharc_libm_powf_c
#else
#define LIBM_POWF powf
#endif

// TRLC-LINKS: REQ-TC-062
float LIBM_POWF(float x, float y)
{
    unsigned ux = libm_asuint(x), uy = libm_asuint(y);
    unsigned ax = ux & 0x7fffffffu, ay = uy & 0x7fffffffu;
    /* Identity for normal bases; let the usual rules below handle
     * subnormal flushing, signed zero, infinity and NaN. */
    if (uy == 0x3f800000u && ax - 0x00800000u < 0x7f000000u)
        return x;
    if (ax < 0x00800000u)
        ax = 0;
    if (ay < 0x00800000u)
        ay = 0;
    if (ay == 0 || ux == 0x3f800000u)
        return 1.0f;
    if (ax > 0x7f800000u || ay > 0x7f800000u)
        return libm_asfloat(0x7fc00000u);
    int yint = libm_int_kind(uy);
    int ypos = (uy >> 31) == 0;
    unsigned sign = ((ux >> 31) && yint == 1) ? 0x80000000u : 0u;
    if (ay == 0x7f800000u) {
        if (ax == 0x3f800000u)
            return 1.0f; /* (-1)^+-inf */
        return ((ax > 0x3f800000u) == ypos) ? libm_asfloat(0x7f800000u) : 0.0f;
    }
    if (ax == 0 || ax == 0x7f800000u) {
        /* +-0 and +-inf: 0^y = 0 or inf by the sign of y, inf the reverse */
        unsigned big = (ax == 0) != ypos;
        return libm_asfloat(sign | (big ? 0x7f800000u : 0u));
    }
    if ((ux >> 31) && yint == 0)
        return libm_asfloat(0x7fc00000u); /* negative base, non-integer power */
    float lo;
    float hi = __sharc_libm_log_pair(libm_asfloat(ax), &lo);
    /* log2 = (hi + lo) / ln2, 1/ln2 = C0 + C1 with C0 of 12 bits */
    float hh = libm_head12(hi), hl = hi - hh;
    float l1 = hh * 0x1.716p+0f, e;
    float l2 = hl * 0x1.716p+0f + (hi * -0x1.7135a8p-13f + lo * 0x1.715476p+0f);
    l1 = libm_two_sum(l1, l2, &e);
    l2 = e;
    /* y log2 x; far outside the range the result is decided by the rounded product (the
     * exact products below would overflow) */
    float p0 = y * l1;
    if (p0 > 200.0f)
        return libm_asfloat(0x7f800000u | sign);
    if (p0 < -200.0f)
        return libm_asfloat(sign);
    float pl;
    float ph = libm_two_prod(y, l1, &pl);
    pl += y * l2;
    ph = libm_two_sum(ph, pl, &pl);
    float r;
    if (ph >= 129.0f)
        r = libm_asfloat(0x7f800000u);
    else if (ph <= -152.0f)
        r = 0.0f;
    else
        r = __sharc_libm_exp2_pair(ph, pl);
    return libm_asfloat(libm_asuint(r) | sign);
}

#ifdef __SHARC__
/* Positive normal x and normal y. The private log.c helper shares this
 * frame (-2: y, -3: R3); it returns the split products in F0 and F1,
 * their sum in F2, and the first subtraction of two-sum in F4. */
const unsigned __sharc_libm_powf_k[] = {
    0xfffff000u, 0x43020000u, /* head mask, 130 */
    0x42000000u, 0x4b400000u, 0x3d000000u, /* 32, shift, 1/32 */
    0x3c1d955bu, 0x3d635847u, 0x3e75fdf0u, 0x3f317218u, /* exp2_pair */
};
asm(
"    .global _powf;\n"
"    .type _powf, @function;\n"
"_powf:\n"
"    I4 = ___sharc_libm_log_k;\n"
"    R0 = DM(I4, M6);\n"
"    R2 = R4 - R0, R1 = DM(I4, M6);\n"
"    COMPU(R2, R1);\n"
"    IF GE JUMP ___sharc_libm_powf_c (DB);\n"
"    R2 = FEXT R8 BY 0:31;\n"            /* |y| bits (PGR 11-74) */
"    R12 = 0x3f800000;\n"
/* The base is positive and normal. Compare the signed exponent bits so
 * powf(x, -1) still takes the logarithm path. */
"    COMP(R8, R12);\n"
"    IF EQ JUMP .L_pow_one (DB);\n"
"    R2 = R2 - R0, R0 = DM(I4, M6);\n"
"    COMPU(R2, R1);\n"
"    IF GE JUMP ___sharc_libm_powf_c;\n"
"    DM(I7, M7) = R8;\n"
"    CALL ___sharc_libm_powlog (DB);\n"
"    R1 = R4 - R0, R2 = DM(I4, M6);\n"
"    R8 = FEXT R1 BY 17:6, R12 = DM(I4, M6);\n"
"    I4 = ___sharc_libm_powf_k;\n"
"    F12 = F2 - F4, R3 = DM(I4, M6);\n"
"    F0 = F0 - F12, R12 = DM(I4, M6);\n"
"    F1 = F1 - F4;\n"
"    F1 = F0 + F1;\n"                    /* l2 */
"    F0 = F8 * F2;\n"                    /* p0 */
"    F4 = ABS F0;\n"
"    COMP(F4, F12);\n"
/* At |p0| >= 130 even the corrected exponent overflows or flushes.
 * Below that, SCALB also handles the edges of the normal range. */
"    IF GE JUMP .L_pow_limit (DB);\n"
"    R4 = R8 AND R3;\n"
"    R12 = R2 AND R3;\n"
"    F1 = F8 * F1;\n"                    /* y * l2 */
"    F8 = F8 - F4;\n"                    /* al */
"    F2 = F2 - F12;\n"                   /* bl */
"    F3 = F4 * F12;\n"
"    F3 = F3 - F0;\n"
"    F4 = F4 * F2;\n"
"    F12 = F8 * F12;\n"
"    F2 = F8 * F2;\n"
"    F4 = F4 + F12;\n"
"    F3 = F3 + F4;\n"
"    F3 = F3 + F2;\n"
"    F1 = F3 + F1, R4 = DM(I4, M6);\n"  /* pl */
"    F2 = F0 + F1, R12 = DM(I4, M6);\n" /* ph */
"    F8 = F2 - F0;\n"
"    F3 = F2 - F8;\n"
"    F0 = F0 - F3;\n"
"    F1 = F1 - F8;\n"
"    F1 = F0 + F1;\n"                    /* renormalized pl */
"    F0 = F2 * F4, R4 = DM(I4, M6);\n"
"    F0 = F0 + F12;\n"
"    F0 = F0 - F12;\n"
"    F4 = F0 * F4;\n"
"    R0 = TRUNC F0;\n"                   /* k */
"    F2 = F2 - F4, R4 = DM(I4, M6);\n"
"    F2 = F2 + F1;\n"                    /* r */
"    R1 = FEXT R0 BY 0:5;\n"
"    M4 = R1;\n"
"    F4 = F2 * F4, R8 = DM(I4, M6);\n"
"    F4 = F8 + F4, R8 = DM(I4, M6);\n"
"    F4 = F2 * F4;\n"
"    F4 = F8 + F4, R8 = DM(I4, M6);\n"
"    F4 = F2 * F4;\n"
"    F4 = F8 + F4;\n"
"    I4 = ___sharc_libm_exp_t_hi;\n"
"    F4 = F2 * F4, R8 = DM(M4, I4);\n"
"    I4 = ___sharc_libm_exp_t_lo;\n"
"    F4 = F8 * F4, R12 = DM(M4, I4);\n"
"    R1 = ASHIFT R0 BY -5;\n"
"    F4 = F4 + F12, R3 = DM(-3, I6);\n"
"    F0 = F8 + F4;\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    F0 = SCALB F0 BY R1;\n"
"    RFRAME;\n"
".L_pow_limit:\n"
"    R1 = 0x7f800000;\n"
"    R0 = PASS R0, R3 = DM(-3, I6);\n"
"    IF LT R1 = R1 XOR R1;\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    R0 = R1;\n"
"    RFRAME;\n"
".L_pow_one:\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    R0 = R4;\n"
"    RFRAME;\n"
"    .size _powf, . - _powf;\n"
);
#endif

/* sqrt(sh + sl) for a normal sh, |sl| <= 2^-23 sh */
// TRLC-LINKS: REQ-TC-062
static float libm_sqrt_pair(float sh, float sl)
{
    float h = 0.5f * sh;
    float r = libm_asfloat(0x5f3759dfu - (libm_asuint(sh) >> 1));
    r = r * (1.5f - h * r * r);
    r = r * (1.5f - h * r * r);
    r = r * (1.5f - h * r * r);
    float s = sh * r;
    float qh, ql;
    qh = libm_two_prod(s, s, &ql);
    return s + (((sh - qh) - ql) + sl) * (0.5f * r);
}

// TRLC-LINKS: REQ-TC-062
float hypotf(float x, float y)
{
    unsigned ux = libm_asuint(x) & 0x7fffffffu, uy = libm_asuint(y) & 0x7fffffffu;
    if (ux == 0x7f800000u || uy == 0x7f800000u)
        return libm_asfloat(0x7f800000u);
    if (ux > 0x7f800000u || uy > 0x7f800000u)
        return libm_asfloat(0x7fc00000u);
    if (ux < 0x00800000u)
        ux = 0;
    if (uy < 0x00800000u)
        uy = 0;
    if (ux < uy) {
        unsigned t = ux;
        ux = uy;
        uy = t;
    }
    float a = libm_asfloat(ux), b = libm_asfloat(uy);
    if (uy == 0 || ux - uy >= (26u << 23))
        return a + b; /* b below 2^-26 a: the sum rounds to the result */
    float sc = 1.0f;
    if (ux >= 0x5c800000u) { /* a >= 2^58: squares would overflow */
        a *= 0x1p-70f;
        b *= 0x1p-70f;
        sc = 0x1p+70f;
    } else if (ux < 0x30800000u) { /* a < 2^-30: the products of the low halves would flush */
        a *= 0x1p+90f;
        b *= 0x1p+90f;
        sc = 0x1p-90f;
    }
    float la, lb, e;
    float pa = libm_two_prod(a, a, &la);
    float pb = libm_two_prod(b, b, &lb);
    float sh = libm_two_sum(pa, pb, &e);
    float sl = e + (la + lb);
    sh = libm_two_sum(sh, sl, &sl);
    return libm_sqrt_pair(sh, sl) * sc;
}

// TRLC-LINKS: REQ-TC-062
float cbrtf(float x)
{
    unsigned ux = libm_asuint(x);
    unsigned sx = ux & 0x80000000u, ax = ux & 0x7fffffffu;
    if (ax < 0x00800000u)
        return libm_asfloat(sx); /* zero, or a flushed subnormal */
    if (ax >= 0x7f800000u)
        return x + x; /* infinity or NaN */
    int e = (int)(ax >> 23) - 127;
    int j = (e + 129) / 3 - 43; /* floor(e / 3) for -126 <= e <= 127 */
    float a = libm_asfloat(ax - ((unsigned)(3 * j) << 23)); /* [1, 8) */
    /* a^(-1/3): seed from the encoding, four Newton steps (quadratic) */
    float r = libm_asfloat(0x54a2fa8cu - libm_asuint(a) / 3u);
    r = r + r * (1.0f - a * r * r * r) * 0x1.555556p-2f;
    r = r + r * (1.0f - a * r * r * r) * 0x1.555556p-2f;
    r = r + r * (1.0f - a * r * r * r) * 0x1.555556p-2f;
    r = r + r * (1.0f - a * r * r * r) * 0x1.555556p-2f;
    float y = a * r * r;
    /* residual a - y^3 with exact products */
    float y2l, y3l;
    float y2h = libm_two_prod(y, y, &y2l);
    float y3h = libm_two_prod(y, y2h, &y3l);
    float res = ((a - y3h) - y3l) - y * y2l;
    y = y + res * (r * r * 0x1.555556p-2f);
    return libm_asfloat((libm_asuint(y) + ((unsigned)j << 23)) | sx);
}
