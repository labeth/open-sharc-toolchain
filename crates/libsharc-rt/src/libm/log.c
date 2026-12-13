// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* logf, log2f, log10f (C11 7.12.6.7, 7.12.6.10, 7.12.6.8). Table-driven after Tang,
 * "Table-driven implementation of the logarithm function in IEEE floating-point arithmetic",
 * ACM TOMS 16(4), 1990: x = 2^k z with z in [0.703125, 1.40625), z in one of 64 bins whose
 * centre c has a 9-bit reciprocal 1/c, and
 *     log x = k ln2 - log(1/c) + log1p(u),  u = z/c - 1, |u| < 2^-6.
 * u is formed without rounding error worth counting: z = zh + zl with zh of 15 bits, so
 * zh/c - 1 is exact (24-bit product, then Sterbenz) and only zl/c (< 2^-14) rounds; a two-sum
 * keeps u as u + ul. k ln2_hi - log(1/c)_hi is exact on a 2^-16 grid and at least |u| when
 * not zero, so a fast two-sum (Dekker 1971) adds u exactly; the rest (the polynomial
 * log1p(u) - u, the low parts) is below 2^-6 of the result. The core returns log x as
 * hi + lo with relative error near 2^-33; logf rounds the sum, log2f and log10f multiply it by
 * the constant split into a 12-bit head (exact product with the 12-bit head of hi) and tail.
 * Measured bounds: docs/libm.md. */
#include "libm.h"

/* log bins (scripts/libm/gen_tables.py log, interleaved): bin i holds z in [0.703125,
 * 1.40625) with (bits(z) - 0x3f340000) >> 17 == i. Per bin, three words: 1/c for the bin's
 * centre c rounded to 9 bits (exactly 1 for the two bins next to 1), then -log(1/c) as hi
 * (on the 2^-16 grid) + lo; one pointer walks a bin (the assembly logf). */
const float __sharc_libm_log_t[3 * 64] = {
    0x1.6ap+0f, -0x1.62c8p-2f, -0x1.795ce4p-21f,
    0x1.66p+0f, -0x1.5768p-2f, 0x1.1d1754p-19f,
    0x1.62p+0f, -0x1.4be4p-2f, -0x1.f95778p-18f,
    0x1.5ep+0f, -0x1.4044p-2f, 0x1.ef2f2cp-19f,
    0x1.5bp+0f, -0x1.3774p-2f, 0x1.99d402p-18f,
    0x1.57p+0f, -0x1.2b94p-2f, 0x1.f8a8ecp-19f,
    0x1.54p+0f, -0x1.2294p-2f, -0x1.fbcf7ap-22f,
    0x1.5p+0f, -0x1.1674p-2f, -0x1.cababap-18f,
    0x1.4dp+0f, -0x1.0d48p-2f, 0x1.4a8654p-18f,
    0x1.49p+0f, -0x1.00e8p-2f, 0x1.3ba52ap-18f,
    0x1.46p+0f, -0x1.ef08p-3f, -0x1.6e5ee2p-18f,
    0x1.43p+0f, -0x1.dc18p-3f, -0x1.e5056p-18f,
    0x1.4p+0f, -0x1.c9p-3f, 0x1.070cacp-20f,
    0x1.3dp+0f, -0x1.b5b8p-3f, 0x1.730b82p-18f,
    0x1.3ap+0f, -0x1.a238p-3f, -0x1.e0ff16p-18f,
    0x1.37p+0f, -0x1.8e9p-3f, -0x1.46f444p-18f,
    0x1.34p+0f, -0x1.7ab8p-3f, -0x1.20421cp-20f,
    0x1.31p+0f, -0x1.66bp-3f, 0x1.95ec6ap-18f,
    0x1.2ep+0f, -0x1.527p-3f, 0x1.a1c5e4p-19f,
    0x1.2bp+0f, -0x1.3ep-3f, 0x1.ea789ap-18f,
    0x1.29p+0f, -0x1.304p-3f, 0x1.4738dcp-18f,
    0x1.26p+0f, -0x1.1b7p-3f, -0x1.56a97cp-18f,
    0x1.23p+0f, -0x1.067p-3f, -0x1.512ca6p-19f,
    0x1.21p+0f, -0x1.f0ap-4f, -0x1.86008cp-19f,
    0x1.1ep+0f, -0x1.c5ep-4f, -0x1.523d7p-18f,
    0x1.1cp+0f, -0x1.a92p-4f, -0x1.b4e92cp-18f,
    0x1.19p+0f, -0x1.7dap-4f, -0x1.d9b5ecp-18f,
    0x1.17p+0f, -0x1.606p-4f, -0x1.62a4dep-18f,
    0x1.15p+0f, -0x1.42fp-4f, 0x1.1a0acep-19f,
    0x1.12p+0f, -0x1.165p-4f, -0x1.b7751cp-19f,
    0x1.1p+0f, -0x1.f0ap-5f, -0x1.86008cp-20f,
    0x1.0ep+0f, -0x1.b42p-5f, -0x1.bae232p-18f,
    0x1.0bp+0f, -0x1.58ap-5f, -0x1.6ebf24p-19f,
    0x1.09p+0f, -0x1.1bp-5f, -0x1.b31248p-18f,
    0x1.07p+0f, -0x1.bap-6f, 0x1.fec284p-21f,
    0x1.05p+0f, -0x1.3dp-6f, 0x1.5bbcbap-18f,
    0x1.03p+0f, -0x1.7ep-7f, 0x1.dc504p-18f,
    0x1p+0f, 0.0f, 0.0f,
    0x1p+0f, 0.0f, 0.0f,
    0x1.f4p-1f, 0x1.848p-6f, 0x1.2528c8p-18f,
    0x1.edp-1f, 0x1.35cp-5f, 0x1.17f542p-18f,
    0x1.e5p-1f, 0x1.bbcp-5f, 0x1.d7f8d2p-18f,
    0x1.dep-1f, 0x1.197p-4f, 0x1.de8a32p-19f,
    0x1.d7p-1f, 0x1.55ep-4f, 0x1.0050ep-20f,
    0x1.d1p-1f, 0x1.8a6p-4f, 0x1.1dea48p-18f,
    0x1.cap-1f, 0x1.c88p-4f, 0x1.6006f2p-18f,
    0x1.c4p-1f, 0x1.fe9p-4f, -0x1.bb189p-18f,
    0x1.bep-1f, 0x1.1aap-3f, 0x1.5bf12p-18f,
    0x1.b8p-1f, 0x1.366p-3f, -0x1.a7f538p-22f,
    0x1.b2p-1f, 0x1.528p-3f, -0x1.a1b5e4p-19f,
    0x1.acp-1f, 0x1.6fp-3f, 0x1.28b756p-19f,
    0x1.a7p-1f, 0x1.871p-3f, 0x1.09ba88p-18f,
    0x1.a1p-1f, 0x1.a458p-3f, -0x1.fbe8cap-18f,
    0x1.9cp-1f, 0x1.bd08p-3f, 0x1.ce0ef6p-21f,
    0x1.97p-1f, 0x1.d608p-3f, 0x1.0bfc82p-18f,
    0x1.92p-1f, 0x1.ef58p-3f, 0x1.6f26e8p-18f,
    0x1.8dp-1f, 0x1.048p-2f, -0x1.9f3218p-18f,
    0x1.88p-1f, 0x1.1178p-2f, 0x1.d044fcp-19f,
    0x1.84p-1f, 0x1.1bf8p-2f, 0x1.9635a6p-18f,
    0x1.7fp-1f, 0x1.294p-2f, 0x1.afb186p-18f,
    0x1.7bp-1f, 0x1.34p-2f, 0x1.e12aecp-18f,
    0x1.76p-1f, 0x1.419cp-2f, -0x1.7b8542p-19f,
    0x1.72p-1f, 0x1.4cap-2f, -0x1.f61e8ep-18f,
    0x1.6ep-1f, 0x1.57cp-2f, -0x1.1586e6p-19f,
};

/* log x as hi + *lo for a positive normal finite x */
// TRLC-LINKS: REQ-TC-062
static inline float libm_log_core(float x, float *lo)
{
    unsigned ix = libm_asuint(x);
    unsigned tmp = ix - 0x3f340000u;
    int i = (int)((tmp >> 17) & 63u);
    int k = (int)tmp >> 23;
    float z = libm_asfloat(ix - (tmp & 0xff800000u));
    const float *bin = __sharc_libm_log_t + 3 * i;
    float invc = bin[0];
    float zh = libm_asfloat(libm_asuint(z) & 0xfffffe00u);
    float a = zh * invc - 1.0f; /* exact */
    float b = (z - zh) * invc;
    float u = a + b; /* two-sum: u + ul = a + b exactly */
    float bb = u - a;
    float ul = (a - (u - bb)) + (b - bb);
    float kf = (float)k;
    float t = kf * 0x1.62e4p-1f + bin[1]; /* exact */
    float hi = t + u;
    float e1 = (t - hi) + u; /* exact: |t| >= |u| or t = 0 */
    float p = u * u * (-0.5f + u * (0x1.555556p-2f + u * (-0.25f + u * 0x1.99999ap-3f)));
    *lo = e1 + (ul + (p + (bin[2] + kf * 0x1.7f7d1cp-20f)));
    return hi;
}

/* log of zero, a negative number, infinity or NaN; 0 when x is an ordinary argument */
// TRLC-LINKS: REQ-TC-062
static inline int libm_log_special(float x, float *r)
{
    unsigned ix = libm_asuint(x);
    if (ix - 0x00800000u < 0x7f000000u)
        return 0;
    if ((ix & 0x7fffffffu) < 0x00800000u)
        *r = libm_asfloat(0xff800000u); /* -infinity (zero, or a flushed subnormal) */
    else if (ix == 0x7f800000u)
        *r = x;
    else
        *r = libm_asfloat(0x7fc00000u); /* NaN: negative or NaN argument */
    return 1;
}

/* (hi + lo) * (ch + cl), ch with 12 significant bits */
// TRLC-LINKS: REQ-TC-062
static inline float libm_mul_split(float hi, float lo, float ch, float cl)
{
    float hh = libm_asfloat(libm_asuint(hi) & 0xfffff000u);
    float hl = hi - hh;
    return hh * ch + (hl * ch + (hi * cl + lo * (ch + cl)));
}

/* log x = hi + *lo for a positive normal finite x (powf in pow.c) */
// TRLC-LINKS: REQ-TC-062
float __sharc_libm_log_pair(float x, float *lo)
{
    return libm_log_core(x, lo);
}

#ifdef __SHARC__
#define LIBM_LOGF __sharc_libm_logf_c
#else
#define LIBM_LOGF logf
#endif

// TRLC-LINKS: REQ-TC-062
float LIBM_LOGF(float x)
{
    float r, lo;
    if (libm_log_special(x, &r))
        return r;
    float hi = libm_log_core(x, &lo);
    return hi + lo;
}

#ifdef __SHARC__
#define LIBM_LOG2F __sharc_libm_log2f_c
#else
#define LIBM_LOG2F log2f
#endif

// TRLC-LINKS: REQ-TC-062
float LIBM_LOG2F(float x)
{
    float r, lo;
    if (libm_log_special(x, &r))
        return r;
    float hi = libm_log_core(x, &lo);
    return libm_mul_split(hi, lo, 0x1.716p+0f, -0x1.7135a8p-13f);
}

#ifdef __SHARC__
#define LIBM_LOG10F __sharc_libm_log10f_c
#else
#define LIBM_LOG10F log10f
#endif

// TRLC-LINKS: REQ-TC-062
float LIBM_LOG10F(float x)
{
    float r, lo;
    if (libm_log_special(x, &r))
        return r;
    float hi = libm_log_core(x, &lo);
    return libm_mul_split(hi, lo, 0x1.bccp-2f, -0x1.09d5b2p-15f);
}

/* log(1 + x): |x| < 2^-6 by its series; otherwise u = 1 + x rounded, c = 1 + x - u exactly
 * (two-sum) and log1p x = log u + c/u, where c/u is below 2^-18 of the result, so an
 * approximate 1/u (bit seed, two Newton steps, relative error near 2^-17) is enough. */
// TRLC-LINKS: REQ-TC-062
float log1pf(float x)
{
    float a = __builtin_fabsf(x);
    if (a < 0x1p-24f)
        return x; /* log1p x = x (1 - x/2) rounds to x; keeps -0 and flushed inputs */
    if (!(x > -1.0f)) {
        if (x == -1.0f)
            return libm_asfloat(0xff800000u);
        return libm_asfloat(0x7fc00000u); /* x < -1 or NaN */
    }
    if (x > 0x1p+24f) {
        /* 1 + x rounds to x within 2^-24 relative: below 2^-28 of log x */
        if (x == libm_asfloat(0x7f800000u))
            return x;
        float lo;
        float hi = libm_log_core(x, &lo);
        return hi + lo;
    }
    if (a < 0x1p-6f) /* the series: truncation below 2^-37 relative */
        return x + x * x * (-0.5f + x * (0x1.555556p-2f + x * (-0.25f + x * 0x1.99999ap-3f)));
    float u = 1.0f + x;
    float bb = u - 1.0f;
    float c = (1.0f - (u - bb)) + (x - bb);
    float r = libm_asfloat(0x7ef311c3u - libm_asuint(u));
    r = r * (2.0f - u * r);
    r = r * (2.0f - u * r);
    float lo;
    float hi = libm_log_core(u, &lo);
    return hi + (lo + c * r);
}

#ifdef __SHARC__
/* logf(x in R4) -> R0: logf above, operation for operation (the same bits). Constants come
 * from __sharc_libm_logf_k through DM in the move slots of the computations, the bin's
 * three table words through PM (the other bus; PGR 9-4 type 1a, 9-12 type 3a) with I13
 * walking the bin. Zero, negative, infinite and NaN arguments go to the C version (a tail
 * jump, frame untouched). Registers: R0-R2, R4, R8, R12, I4, I13, M12 (caller-saved) and
 * R3, saved on the stack. */
const unsigned __sharc_libm_logf_k[12] = {
    0x00800000u, 0x7f000000u, 0x3f340000u, 0xff800000u, 0xfffffe00u,
    0x3f800000u,  /* 1 */
    0x3f317200u,  /* ln2 hi, 0x1.62e4p-1 */
    0x3e4ccccdu,  /* 0.2, 0x1.99999ap-3 */
    0xbe800000u,  /* -0.25 */
    0x3eaaaaabu,  /* 1/3, 0x1.555556p-2 */
    0xbf000000u,  /* -0.5 */
    0x35bfbe8eu,  /* ln2 lo, 0x1.7f7d1cp-20 */
};
asm(
"    .global _logf;\n"
"    .type _logf, @function;\n"
"_logf:\n"
"    I4 = ___sharc_libm_logf_k;\n"
"    R0 = DM(I4, M6);\n"
"    R0 = R4 - R0, R1 = DM(I4, M6);\n"
"    COMPU(R0, R1), R0 = DM(I4, M6);\n"
"    IF GE JUMP ___sharc_libm_logf_c;\n"   /* not a positive normal finite number */
"    R1 = R4 - R0, R2 = DM(I4, M6);\n"     /* tmp = ix - 0x3f340000 */
"    R0 = R1 AND R2, R2 = DM(I4, M6);\n"
"    R12 = FEXT R1 BY 17:6;\n"             /* i */
"    R0 = R4 - R0, DM(I7, M7) = R3;\n"     /* z */
"    R8 = R12 + R12;\n"
"    R12 = R8 + R12;\n"                    /* 3 i */
"    M12 = R12;\n"
"    I13 = ___sharc_libm_log_t;\n"
"    MODIFY(I13, M12);\n"
"    R4 = ASHIFT R1 BY -23;\n"             /* k */
"    R2 = R0 AND R2, R8 = PM(I13, M14);\n" /* zh; 1/c */
"    F1 = F0 - F2;\n"                      /* z - zh */
"    F2 = F2 * F8;\n"
"    F1 = F1 * F8, R8 = DM(I4, M6);\n"     /* b; 1 */
"    F2 = F2 - F8;\n"                      /* a */
"    F0 = F2 + F1;\n"                      /* u */
"    F8 = F0 - F2;\n"                      /* bb */
"    F12 = F0 - F8;\n"
"    F12 = F2 - F12;\n"
"    F1 = F1 - F8;\n"
"    F12 = F12 + F1;\n"                    /* ul */
"    F4 = FLOAT R4, R1 = DM(I4, M6);\n"    /* kf; ln2 hi */
"    F1 = F4 * F1, R2 = PM(I13, M14);\n"   /* log hi */
"    F1 = F1 + F2;\n"                      /* t */
"    F8 = F1 + F0;\n"                      /* hi */
"    F1 = F1 - F8;\n"
"    F1 = F1 + F0, R2 = DM(I4, M6);\n"     /* e1; 0.2 */
"    F2 = F0 * F2, R3 = DM(I4, M6);\n"     /* -0.25 */
"    F2 = F3 + F2, R3 = DM(I4, M6);\n"     /* 1/3 */
"    F2 = F0 * F2;\n"
"    F2 = F3 + F2, R3 = DM(I4, M6);\n"     /* -0.5 */
"    F2 = F0 * F2;\n"
"    F2 = F3 + F2;\n"
"    F3 = F0 * F0;\n"
"    F2 = F3 * F2, R3 = DM(I4, M6);\n"     /* p; ln2 lo */
"    F4 = F4 * F3, R3 = PM(I13, M14);\n"   /* log lo */
"    F4 = F3 + F4;\n"
"    F4 = F2 + F4;\n"
"    F4 = F12 + F4;\n"
"    F4 = F1 + F4;\n"
"    F0 = F8 + F4, R3 = DM(-2, I6);\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    NOP;\n"
"    RFRAME;\n"
"    .size _logf, . - _logf;\n"
);
#endif

#ifdef __SHARC__
/* log2f, log10f (x in R4) -> R0: logf's assembly up to log x = hi + lo, then the C's
 * (hi + lo) (c_head + c_tail) with hi's 12-bit head (libm_mul_split), the same bits.
 * Their tables are logf's constants followed by the mask and c's head, tail and their
 * rounded sum. */
const unsigned __sharc_libm_log2f_k[16] = {
    0x00800000u, 0x7f000000u, 0x3f340000u, 0xff800000u, 0xfffffe00u,
    0x3f800000u,  /* 1 */
    0x3f317200u,  /* ln2 hi, 0x1.62e4p-1 */
    0x3e4ccccdu,  /* 0.2, 0x1.99999ap-3 */
    0xbe800000u,  /* -0.25 */
    0x3eaaaaabu,  /* 1/3, 0x1.555556p-2 */
    0xbf000000u,  /* -0.5 */
    0x35bfbe8eu,  /* ln2 lo, 0x1.7f7d1cp-20 */
    0xfffff000u, 0x3fb8b000u, 0xb9389ad4u, 0x3fb8aa3bu, /* mask, 1/ln b head, tail, sum */
};
asm(
"    .global _log2f;\n"
"    .type _log2f, @function;\n"
"_log2f:\n"
"    I4 = ___sharc_libm_log2f_k;\n"
"    R0 = DM(I4, M6);\n"
"    R0 = R4 - R0, R1 = DM(I4, M6);\n"
"    COMPU(R0, R1), R0 = DM(I4, M6);\n"
"    IF GE JUMP ___sharc_libm_log2f_c;\n"   /* not a positive normal finite number */
"    R1 = R4 - R0, R2 = DM(I4, M6);\n"     /* tmp = ix - 0x3f340000 */
"    R0 = R1 AND R2, R2 = DM(I4, M6);\n"
"    R12 = FEXT R1 BY 17:6;\n"             /* i */
"    R0 = R4 - R0, DM(I7, M7) = R3;\n"     /* z */
"    R8 = R12 + R12;\n"
"    R12 = R8 + R12;\n"                    /* 3 i */
"    M12 = R12;\n"
"    I13 = ___sharc_libm_log_t;\n"
"    MODIFY(I13, M12);\n"
"    R4 = ASHIFT R1 BY -23;\n"             /* k */
"    R2 = R0 AND R2, R8 = PM(I13, M14);\n" /* zh; 1/c */
"    F1 = F0 - F2;\n"                      /* z - zh */
"    F2 = F2 * F8;\n"
"    F1 = F1 * F8, R8 = DM(I4, M6);\n"     /* b; 1 */
"    F2 = F2 - F8;\n"                      /* a */
"    F0 = F2 + F1;\n"                      /* u */
"    F8 = F0 - F2;\n"                      /* bb */
"    F12 = F0 - F8;\n"
"    F12 = F2 - F12;\n"
"    F1 = F1 - F8;\n"
"    F12 = F12 + F1;\n"                    /* ul */
"    F4 = FLOAT R4, R1 = DM(I4, M6);\n"    /* kf; ln2 hi */
"    F1 = F4 * F1, R2 = PM(I13, M14);\n"   /* log hi */
"    F1 = F1 + F2;\n"                      /* t */
"    F8 = F1 + F0;\n"                      /* hi */
"    F1 = F1 - F8;\n"
"    F1 = F1 + F0, R2 = DM(I4, M6);\n"     /* e1; 0.2 */
"    F2 = F0 * F2, R3 = DM(I4, M6);\n"     /* -0.25 */
"    F2 = F3 + F2, R3 = DM(I4, M6);\n"     /* 1/3 */
"    F2 = F0 * F2;\n"
"    F2 = F3 + F2, R3 = DM(I4, M6);\n"     /* -0.5 */
"    F2 = F0 * F2;\n"
"    F2 = F3 + F2;\n"
"    F3 = F0 * F0;\n"
"    F2 = F3 * F2, R3 = DM(I4, M6);\n"     /* p; ln2 lo */
"    F4 = F4 * F3, R3 = PM(I13, M14);\n"   /* log lo */
"    F4 = F3 + F4;\n"
"    F4 = F2 + F4;\n"
"    F4 = F12 + F4;\n"
"    F4 = F1 + F4;\n"
"    R0 = DM(I4, M6);\n"                    /* mask */
"    R1 = R8 AND R0, R2 = DM(I4, M6);\n"    /* hh; c head */
"    F12 = F8 - F1;\n"                      /* hl */
"    F0 = F1 * F2;\n"
"    F12 = F12 * F2, R3 = DM(I4, M6);\n"    /* c tail */
"    F3 = F8 * F3, R2 = DM(I4, M6);\n"      /* head + tail */
"    F4 = F4 * F2;\n"
"    F3 = F3 + F4;\n"
"    F12 = F12 + F3;\n"
"    F0 = F0 + F12, R3 = DM(-2, I6);\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    NOP;\n"
"    RFRAME;\n"
"    .size _log2f, . - _log2f;\n"
);

const unsigned __sharc_libm_log10f_k[16] = {
    0x00800000u, 0x7f000000u, 0x3f340000u, 0xff800000u, 0xfffffe00u,
    0x3f800000u,  /* 1 */
    0x3f317200u,  /* ln2 hi, 0x1.62e4p-1 */
    0x3e4ccccdu,  /* 0.2, 0x1.99999ap-3 */
    0xbe800000u,  /* -0.25 */
    0x3eaaaaabu,  /* 1/3, 0x1.555556p-2 */
    0xbf000000u,  /* -0.5 */
    0x35bfbe8eu,  /* ln2 lo, 0x1.7f7d1cp-20 */
    /* mask, 1/ln10 head (0x1.bccp-2), tail, rounded sum (decimal: spell checker) */
    0xfffff000u, 1054760960u, 0xb804ead9u, 1054759897u,
};
asm(
"    .global _log10f;\n"
"    .type _log10f, @function;\n"
"_log10f:\n"
"    I4 = ___sharc_libm_log10f_k;\n"
"    R0 = DM(I4, M6);\n"
"    R0 = R4 - R0, R1 = DM(I4, M6);\n"
"    COMPU(R0, R1), R0 = DM(I4, M6);\n"
"    IF GE JUMP ___sharc_libm_log10f_c;\n"   /* not a positive normal finite number */
"    R1 = R4 - R0, R2 = DM(I4, M6);\n"     /* tmp = ix - 0x3f340000 */
"    R0 = R1 AND R2, R2 = DM(I4, M6);\n"
"    R12 = FEXT R1 BY 17:6;\n"             /* i */
"    R0 = R4 - R0, DM(I7, M7) = R3;\n"     /* z */
"    R8 = R12 + R12;\n"
"    R12 = R8 + R12;\n"                    /* 3 i */
"    M12 = R12;\n"
"    I13 = ___sharc_libm_log_t;\n"
"    MODIFY(I13, M12);\n"
"    R4 = ASHIFT R1 BY -23;\n"             /* k */
"    R2 = R0 AND R2, R8 = PM(I13, M14);\n" /* zh; 1/c */
"    F1 = F0 - F2;\n"                      /* z - zh */
"    F2 = F2 * F8;\n"
"    F1 = F1 * F8, R8 = DM(I4, M6);\n"     /* b; 1 */
"    F2 = F2 - F8;\n"                      /* a */
"    F0 = F2 + F1;\n"                      /* u */
"    F8 = F0 - F2;\n"                      /* bb */
"    F12 = F0 - F8;\n"
"    F12 = F2 - F12;\n"
"    F1 = F1 - F8;\n"
"    F12 = F12 + F1;\n"                    /* ul */
"    F4 = FLOAT R4, R1 = DM(I4, M6);\n"    /* kf; ln2 hi */
"    F1 = F4 * F1, R2 = PM(I13, M14);\n"   /* log hi */
"    F1 = F1 + F2;\n"                      /* t */
"    F8 = F1 + F0;\n"                      /* hi */
"    F1 = F1 - F8;\n"
"    F1 = F1 + F0, R2 = DM(I4, M6);\n"     /* e1; 0.2 */
"    F2 = F0 * F2, R3 = DM(I4, M6);\n"     /* -0.25 */
"    F2 = F3 + F2, R3 = DM(I4, M6);\n"     /* 1/3 */
"    F2 = F0 * F2;\n"
"    F2 = F3 + F2, R3 = DM(I4, M6);\n"     /* -0.5 */
"    F2 = F0 * F2;\n"
"    F2 = F3 + F2;\n"
"    F3 = F0 * F0;\n"
"    F2 = F3 * F2, R3 = DM(I4, M6);\n"     /* p; ln2 lo */
"    F4 = F4 * F3, R3 = PM(I13, M14);\n"   /* log lo */
"    F4 = F3 + F4;\n"
"    F4 = F2 + F4;\n"
"    F4 = F12 + F4;\n"
"    F4 = F1 + F4;\n"
"    R0 = DM(I4, M6);\n"                    /* mask */
"    R1 = R8 AND R0, R2 = DM(I4, M6);\n"    /* hh; c head */
"    F12 = F8 - F1;\n"                      /* hl */
"    F0 = F1 * F2;\n"
"    F12 = F12 * F2, R3 = DM(I4, M6);\n"    /* c tail */
"    F3 = F8 * F3, R2 = DM(I4, M6);\n"      /* head + tail */
"    F4 = F4 * F2;\n"
"    F3 = F3 + F4;\n"
"    F12 = F12 + F3;\n"
"    F0 = F0 + F12, R3 = DM(-2, I6);\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    NOP;\n"
"    RFRAME;\n"
"    .size _log10f, . - _log10f;\n"
);

#endif
