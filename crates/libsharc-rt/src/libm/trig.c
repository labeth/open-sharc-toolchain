// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* sinf, cosf, tanf, sincosf (C11 7.12.4.6, 7.12.4.5, 7.12.4.7). x = k pi/2 + r, |r| <= pi/4,
 * then the quadrant k mod 4 picks +-sin r or +-cos r. The reduction keeps r as hi + lo:
 *  - |x| < 256 (k < 2^8): Cody & Waite ("Software Manual for the Elementary Functions",
 *    1980) with pi/2 in four parts, the first three of at most 16 bits so k times each is
 *    exact; x - k P0 is exact (Sterbenz) and two-sums (Knuth, TAOCP vol. 2, 4.2.2) carry the
 *    rounding errors, so r is good to about 2^-70 absolutely.
 *  - larger |x|: Payne & Hanek ("Radian reduction for trigonometric functions", SIGNUM
 *    Newsletter 18(1), 1983) in integers: x = m 2^e, and x 2/pi mod 4 is the low 96 bits of
 *    m times a 96-bit window of the bits of 2/pi chosen by e (bits more than 2 above the
 *    binary point are multiples of 4; those below the window add less than 2^-70). The
 *    fraction is converted to hi + lo and multiplied by pi/2 with Dekker's exact products.
 * The kernels are the Taylor series (degree 9 for sin, 10 for cos; truncation below 2^-28
 * relative on |r| <= pi/4) with the low part of r entering through the first derivative, and
 * cos r = w + ((1 - w) - r^2/2 + ...), w = 1 - r^2/2 rounded, so the leading subtraction is
 * exact. tanf divides the unrounded kernel sums once and corrects the quotient with its
 * exact residual. Every path works on |x| and applies the sign last, so sinf and tanf are
 * odd and cosf even exactly. Measured bounds: docs/libm.md. */
#include "libm.h"

/* 2/pi = sum TWO_OVER_PI[i] * 2^(-32 (i + 1)) (scripts/libm/gen_tables.py twoopi) */
static const unsigned TWO_OVER_PI[8] = {
    0xa2f9836eu,
    0x4e441529u,
    0xfc2757d1u,
    0xf534ddc0u,
    0xdb629599u,
    0x3c439041u,
    0xfe5163abu,
    0xdebbc625u,
};

#define LIBM_SHIFT 0x1.8p+23f

/* a + b = s + *e exactly (two-sum, any magnitudes) */
// TRLC-LINKS: REQ-TC-062
static inline float libm_two_sum(float a, float b, float *e)
{
    float s = a + b;
    float bb = s - a;
    *e = (a - (s - bb)) + (b - bb);
    return s;
}

/* the 32 bits of 2/pi from bit position pos (0 = the first bit after the binary point);
 * zeros before it */
// TRLC-LINKS: REQ-TC-062
static unsigned libm_twoopi_bits(int pos)
{
    int w = pos >> 5, sh = pos & 31;
    unsigned a = w >= 0 ? TWO_OVER_PI[w] : 0u;
    if (sh == 0)
        return a;
    unsigned b = w + 1 >= 0 ? TWO_OVER_PI[w + 1] : 0u;
    return (a << sh) | (b >> (32 - sh));
}

/* Payne-Hanek for a finite ax = |x| >= 256: returns the quadrant, r = *rh + *rl */
// TRLC-LINKS: REQ-TC-062
static int libm_rem_pio2_large(unsigned ax, float *rh, float *rl)
{
    int e = (int)(ax >> 23) - 150; /* ax = m 2^e */
    unsigned long long m = (ax & 0x007fffffu) | 0x00800000u;
    int s = e - 2; /* window: bits s .. s+95 of 2/pi */
    unsigned long long p0 = m * libm_twoopi_bits(s);
    unsigned long long p1 = m * libm_twoopi_bits(s + 32);
    unsigned long long p2 = m * libm_twoopi_bits(s + 64);
    /* the low 96 bits of m * window = 2^94 (x 2/pi mod 4) */
    unsigned r0 = (unsigned)p2;
    unsigned long long t = (p2 >> 32) + (unsigned)p1;
    unsigned r1 = (unsigned)t;
    unsigned r2 = (unsigned)((t >> 32) + (p1 >> 32) + (unsigned)p0);
    int q = (int)(r2 >> 30);
    unsigned fh = (r2 << 2) | (r1 >> 30); /* fraction: fh:fl / 2^64 */
    unsigned fl = (r1 << 2) | (r0 >> 30);
    int neg = 0;
    if (fh & 0x80000000u) { /* fraction >= 1/2: next quadrant, negative remainder */
        q++;
        neg = 1;
        fl = ~fl + 1u;
        fh = ~fh + (fl == 0u ? 1u : 0u);
    }
    int lz = 0;
    if (fh == 0) {
        fh = fl;
        fl = 0;
        lz = 32;
    }
    if (fh == 0) {
        *rh = 0.0f;
        *rl = 0.0f;
        return q & 3;
    }
    for (int b = 16; b > 0; b >>= 1) {
        if ((fh >> (32 - b)) == 0) {
            fh = (fh << b) | (fl >> (32 - b));
            fl <<= b;
            lz += b;
        }
    }
    /* fraction = (fh:fl) 2^-(64 + lz), fh normalised */
    float h = (float)(int)(fh >> 8) * libm_asfloat((unsigned)(127 - 24 - lz) << 23);
    float l = (float)(int)(((fh & 0xffu) << 16) | (fl >> 16)) *
              libm_asfloat((unsigned)(127 - 48 - lz) << 23);
    /* (h + l) pi/2: h split 12 + 12 bits, pi/2 = C0 + C1 + C2 with C0, C1 of 12 bits */
    float h1 = libm_asfloat(libm_asuint(h) & 0xfffff000u);
    float h2 = h - h1;
    float hi = h1 * 0x1.922p+0f;
    float lo = (h1 * -0x1.2aep-18f + h2 * 0x1.922p+0f) +
               (h2 * -0x1.2aep-18f + (h * -0x1.de973ep-31f + l * 0x1.921fb6p+0f));
    float e1;
    hi = libm_two_sum(hi, lo, &e1);
    *rh = neg ? -hi : hi;
    *rl = neg ? -e1 : e1;
    return q & 3;
}

/* the quadrant of a finite ax = |x| (positive), r = *rh + *rl, |r| <= pi/4 (a little more) */
// TRLC-LINKS: REQ-TC-062
static int libm_rem_pio2(float ax, float *rh, float *rl)
{
    if (!(ax < 256.0f))
        return libm_rem_pio2_large(libm_asuint(ax), rh, rl);
    float kf = (ax * 0x1.45f306p-1f + LIBM_SHIFT) - LIBM_SHIFT; /* rint(x 2/pi) */
    float a = ax - kf * 0x1.922p+0f; /* exact */
    float e, e2;
    float s = libm_two_sum(a, -(kf * -0x1.2aeep-18f), &e);
    float lo = (e - kf * -0x1.e974p-35f) - kf * 0x1.1a6264p-54f;
    *rh = libm_two_sum(s, lo, &e2);
    *rl = e2;
    return (int)kf & 3;
}

/* sin(rh + rl) as *hi + *lo (the hi part is rh itself) */
// TRLC-LINKS: REQ-TC-062
static inline void libm_sin_k(float rh, float rl, float *hi, float *lo)
{
    float z = rh * rh;
    float p = z * (-0x1.555556p-3f + z * (0x1.111112p-7f + z * (-0x1.a01a02p-13f + z * 0x1.71de3ap-19f)));
    *hi = rh;
    *lo = rl * (1.0f - 0.5f * z) + rh * p;
}

/* cos(rh + rl) as *hi + *lo */
// TRLC-LINKS: REQ-TC-062
static inline void libm_cos_k(float rh, float rl, float *hi, float *lo)
{
    float z = rh * rh;
    float hz = 0.5f * z;
    float w = 1.0f - hz;
    float c = z * z * (0x1.555556p-5f + z * (-0x1.6c16c2p-10f + z * (0x1.a01a02p-16f + z * -0x1.27e4fcp-22f)));
    *hi = w;
    *lo = ((1.0f - w) - hz) + (c - rh * rl);
}

// TRLC-LINKS: REQ-TC-062
static inline int libm_trig_special(float x, float *r)
{
    unsigned a = libm_asuint(x) & 0x7fffffffu;
    if (a >= 0x7f800000u) {
        *r = libm_asfloat(0x7fc00000u); /* infinity or NaN */
        return 1;
    }
    return 0;
}

#ifdef __SHARC__
/* On the SHARC sinf is the assembly at the end of this file; this C is its cold path
 * (|x| >= 256, infinity, NaN) and the specification it reproduces bit for bit. */
#define LIBM_SINF __sharc_libm_sinf_c
#else
#define LIBM_SINF sinf
#endif

// TRLC-LINKS: REQ-TC-062
float LIBM_SINF(float x)
{
    float r;
    if (libm_trig_special(x, &r))
        return r;
    unsigned sx = libm_asuint(x) & 0x80000000u;
    float ax = __builtin_fabsf(x);
    if (ax < 0x1p-12f)
        return x; /* sin x = x (1 - x^2/6) rounds to x; keeps -0 and flushed inputs */
    float rh, rl, h, l;
    int q = libm_rem_pio2(ax, &rh, &rl);
    if (q & 1)
        libm_cos_k(rh, rl, &h, &l);
    else
        libm_sin_k(rh, rl, &h, &l);
    float y = h + l;
    return libm_asfloat(libm_asuint(y) ^ ((q & 2) ? 0x80000000u : 0u) ^ sx);
}

#ifdef __SHARC__
#define LIBM_COSF __sharc_libm_cosf_c
#else
#define LIBM_COSF cosf
#endif

// TRLC-LINKS: REQ-TC-062
float LIBM_COSF(float x)
{
    float r;
    if (libm_trig_special(x, &r))
        return r;
    float ax = __builtin_fabsf(x);
    if (ax < 0x1p-12f)
        return 1.0f;
    float rh, rl, h, l;
    int q = libm_rem_pio2(ax, &rh, &rl);
    if (q & 1)
        libm_sin_k(rh, rl, &h, &l);
    else
        libm_cos_k(rh, rl, &h, &l);
    float y = h + l;
    return libm_asfloat(libm_asuint(y) ^ (((q + 1) & 2) ? 0x80000000u : 0u));
}

#ifdef __SHARC__
#define LIBM_SINCOSF __sharc_libm_sincosf_c
#else
#define LIBM_SINCOSF sincosf
#endif

// TRLC-LINKS: REQ-TC-062
void LIBM_SINCOSF(float x, float *sp, float *cp)
{
    float r;
    if (libm_trig_special(x, &r)) {
        *sp = r;
        *cp = r;
        return;
    }
    unsigned sx = libm_asuint(x) & 0x80000000u;
    float ax = __builtin_fabsf(x);
    if (ax < 0x1p-12f) {
        *sp = x;
        *cp = 1.0f;
        return;
    }
    float rh, rl, sh, sl, ch, cl;
    int q = libm_rem_pio2(ax, &rh, &rl);
    libm_sin_k(rh, rl, &sh, &sl);
    libm_cos_k(rh, rl, &ch, &cl);
    float s = sh + sl, c = ch + cl;
    if (q & 1) {
        float t = s;
        s = c;
        c = t;
    }
    *sp = libm_asfloat(libm_asuint(s) ^ ((q & 2) ? 0x80000000u : 0u) ^ sx);
    *cp = libm_asfloat(libm_asuint(c) ^ (((q + 1) & 2) ? 0x80000000u : 0u));
}

/* (nh + nl) / (dh + dl): one correctly rounded division for 1/d, the quotient refined with
 * its residual computed exactly (Dekker products of 12-bit halves) */
// TRLC-LINKS: REQ-TC-062
static inline float libm_div_k(float nh, float nl, float dh, float dl)
{
    float en, ed;
    float n = libm_two_sum(nh, nl, &en);
    float d = libm_two_sum(dh, dl, &ed);
    float rd = 1.0f / d;
    float q = n * rd;
    float qh = libm_asfloat(libm_asuint(q) & 0xfffff000u), ql = q - qh;
    float dh2 = libm_asfloat(libm_asuint(d) & 0xfffff000u), dl2 = d - dh2;
    float res = ((n - qh * dh2) - (qh * dl2 + ql * dh2)) - ql * dl2;
    return q + ((res + en) - q * ed) * rd;
}

// TRLC-LINKS: REQ-TC-062
float tanf(float x)
{
    float r;
    if (libm_trig_special(x, &r))
        return r;
    unsigned sx = libm_asuint(x) & 0x80000000u;
    float ax = __builtin_fabsf(x);
    if (ax < 0x1p-12f)
        return x; /* tan x = x (1 + x^2/3) rounds to x */
    float rh, rl, sh, sl, ch, cl;
    int q = libm_rem_pio2(ax, &rh, &rl);
    libm_sin_k(rh, rl, &sh, &sl);
    libm_cos_k(rh, rl, &ch, &cl);
    float y;
    if (q & 1)
        y = -libm_div_k(ch, cl, sh, sl); /* tan(r + pi/2) = -cos r / sin r */
    else
        y = libm_div_k(sh, sl, ch, cl);
    return libm_asfloat(libm_asuint(y) ^ sx);
}

/* sinpif, cospif (C23 7.12.4.13, 7.12.4.12): x = n/2 + r with n = rint(2x) and r exact
 * (|r| <= 1/4), pi r as a float pair (Dekker product), then the sin/cos kernels and the
 * quadrant n mod 4. Integers give +-0 (sinpi, the sign of x) and +-1 (cospi); n + 1/2 gives
 * +0 for cospi. */
// TRLC-LINKS: REQ-TC-062
static int libm_rem_half(float ax, float *rh, float *rl)
{
    int n;
    float r;
    if (ax < 0x1p+21f) {
        float nf = (2.0f * ax + LIBM_SHIFT) - LIBM_SHIFT; /* 2 ax < 2^22 */
        n = (int)nf;
        r = ax - 0.5f * nf; /* exact */
    } else if (ax < 0x1p+23f) {
        /* 4x is an integer below 2^25: n = round(2x) (either way at a tie), r = x - n/2 */
        int t = (int)(4.0f * ax);
        n = (t + 1) >> 1;
        r = (float)(t - 2 * n) * 0.25f;
    } else {
        /* an integer; odd only below 2^24 (the last mantissa bit) */
        n = ax < 0x1p+24f ? (int)((libm_asuint(ax) & 1u) << 1) : 0;
        r = 0.0f;
    }
    /* pi r = rh + rl: the head times pi's 12-bit head is exact */
    float rhd = libm_asfloat(libm_asuint(r) & 0xfffff000u), rtl = r - rhd;
    float p = r * 0x1.921fb6p+1f;
    float e = ((rhd * 0x1.922p+1f - p) + (rhd * (0x1.921fb6p+1f - 0x1.922p+1f) + rtl * 0x1.921fb6p+1f))
              + r * -0x1.777a5cp-24f;
    *rh = libm_two_sum(p, e, rl);
    return n & 3;
}

// TRLC-LINKS: REQ-TC-062
float sinpif(float x)
{
    unsigned sx = libm_asuint(x) & 0x80000000u;
    float ax = __builtin_fabsf(x);
    if (ax != ax || ax > 0x1.fffffep+127f)
        return libm_asfloat(0x7fc00000u);
    if (ax < 0x1p-126f)
        return libm_asfloat(sx);
    if (ax < 0x1p-14f) {
        /* sin(pi x) = pi x (1 - (pi x)^2/6) rounds as pi x; scaled by 2^64 so the low
         * parts of the product do not flush */
        float xs = ax * 0x1p+64f;
        float xh = libm_asfloat(libm_asuint(xs) & 0xfffff000u), xt = xs - xh;
        float p = xs * 0x1.921fb6p+1f;
        float e = ((xh * 0x1.922p+1f - p) + (xh * (0x1.921fb6p+1f - 0x1.922p+1f) + xt * 0x1.921fb6p+1f))
                  + xs * -0x1.777a5cp-24f;
        return libm_asfloat(libm_asuint((p + e) * 0x1p-64f) | sx);
    }
    float rh, rl, h, l;
    int q = libm_rem_half(ax, &rh, &rl);
    if (q & 1)
        libm_cos_k(rh, rl, &h, &l);
    else
        libm_sin_k(rh, rl, &h, &l);
    float y = h + l;
    if (y == 0.0f)
        return libm_asfloat(sx);
    return libm_asfloat(libm_asuint(y) ^ ((q & 2) ? 0x80000000u : 0u) ^ sx);
}

// TRLC-LINKS: REQ-TC-062
float cospif(float x)
{
    float ax = __builtin_fabsf(x);
    if (ax != ax || ax > 0x1.fffffep+127f)
        return libm_asfloat(0x7fc00000u);
    float rh, rl, h, l;
    int q = libm_rem_half(ax, &rh, &rl);
    if (q & 1)
        libm_sin_k(rh, rl, &h, &l);
    else
        libm_cos_k(rh, rl, &h, &l);
    float y = h + l;
    if (y == 0.0f)
        return 0.0f;
    return libm_asfloat(libm_asuint(y) ^ (((q + 1) & 2) ? 0x80000000u : 0u));
}

#ifdef __SHARC__
/* sinf(x in R4) -> R0 for |x| < 256: sinf above, operation for operation (the same bits):
 * Cody-Waite reduction with its two-sums, then the sin or cos kernel by the quadrant's low
 * bit. The constants come from __sharc_libm_sinf_k in the move slots of the computations
 * (type 3a, PGR 9-12). Negating a product of a negated constant is exact, so k (-c) is
 * subtracted as k c added, and the result's sign (quadrant bit 1 xor the sign of x) is a
 * final negation. |x| >= 256, infinity and NaN go to the C version (tail jump), |x| < 2^-12
 * returns x. Registers: R0-R2, R4, R8, R12, I4 (caller-saved) and R3, R5 (saved). */
const unsigned __sharc_libm_sinf_k[20] = {
    0x43800000u, 0x39800000u, 0x3f22f983u, 0x4b400000u, /* 256, 2^-12, 2/pi, 1.5 2^23 */
    0x3fc91000u, 0x36957700u, 0x2e74ba00u, 0x248d3132u, /* pi/2 in four parts (+-) */
    0x3638ef1du, 0xb9500d01u, 0x3c088889u, 0xbe2aaaabu, /* sin kernel, z^4 .. z */
    0x3f000000u, 0x3f800000u,                           /* 1/2, 1 */
    0x3f000000u, 0x3f800000u,                           /* cos kernel: 1/2, 1 */
    0xb493f27eu, 0x37d00d01u, 0xbab60b61u, 0x3d2aaaabu, /* z^4 .. z */
};
asm(
"    .global _sinf;\n"
"    .type _sinf, @function;\n"
"_sinf:\n"
"    I4 = ___sharc_libm_sinf_k;\n"
"    F0 = ABS F4, R1 = DM(I4, M6);\n"        /* 256 */
"    COMP(F0, F1), R2 = DM(I4, M6);\n"       /* 2^-12 */
"    IF GE JUMP ___sharc_libm_sinf_c;\n"
"    COMP(F0, F2), R1 = DM(I4, M6);\n"       /* 2/pi */
"    IF LT JUMP .L_sinf_tiny;\n"
"    F1 = F0 * F1, R2 = DM(I4, M6);\n"       /* 1.5 2^23 */
"    F1 = F1 + F2, DM(I7, M7) = R3;\n"
"    F1 = F1 - F2, R2 = DM(I4, M6);\n"       /* kf; P0 */
"    F2 = F1 * F2, R8 = DM(I4, M6);\n"       /* kf P0; P1 */
"    R12 = TRUNC F1, DM(I7, M7) = R5;\n"     /* k */
"    F2 = F0 - F2;\n"                        /* a */
"    F8 = F1 * F8, R3 = R4;\n"               /* b = -(k (-P1)); x */
"    F0 = F2 + F8;\n"                        /* s */
"    F4 = F0 - F2;\n"                        /* bb */
"    F5 = F0 - F4;\n"
"    F5 = F2 - F5;\n"
"    F8 = F8 - F4;\n"
"    F5 = F5 + F8, R2 = DM(I4, M6);\n"       /* e; P2 */
"    F2 = F1 * F2, R8 = DM(I4, M6);\n"       /* P3 */
"    F5 = F5 + F2;\n"                        /* e - k (-P2) */
"    F1 = F1 * F8;\n"
"    F5 = F5 - F1;\n"                        /* lo */
"    F1 = F0 + F5;\n"                        /* rh */
"    F2 = F1 - F0;\n"
"    F4 = F1 - F2;\n"
"    F4 = F0 - F4;\n"
"    F2 = F5 - F2;\n"
"    F4 = F4 + F2;\n"                        /* rl */
"    R8 = FEXT R12 BY 0:1;\n"
"    R12 = LSHIFT R12 BY 30;\n"
"    R3 = R3 XOR R12;\n"                     /* sign: x's xor quadrant bit 1 */
"    R8 = PASS R8;\n"
"    IF NE JUMP .L_sinf_cos;\n"
"    F2 = F1 * F1, R8 = DM(I4, M6);\n"       /* z */
"    F8 = F2 * F8, R0 = DM(I4, M6);\n"
"    F8 = F0 + F8, R0 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F0 + F8, R0 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F0 + F8, R0 = DM(I4, M6);\n"       /* 1/2 */
"    F8 = F2 * F8;\n"                        /* p */
"    F2 = F0 * F2, R0 = DM(I4, M6);\n"       /* z/2; 1 */
"    F2 = F0 - F2;\n"
"    F2 = F4 * F2;\n"
"    F8 = F1 * F8;\n"
"    F2 = F2 + F8;\n"                        /* lo */
"    JUMP .L_sinf_sign (DB);\n"
"    F0 = F1 + F2;\n"
"    NOP;\n"
".L_sinf_cos:\n"
"    MODIFY(I4, 6);\n"
"    F2 = F1 * F1, R0 = DM(I4, M6);\n"       /* z; 1/2 */
"    F12 = F0 * F2, R0 = DM(I4, M6);\n"      /* hz; 1 */
"    F5 = F0 - F12;\n"                       /* w */
"    F0 = F0 - F5, R8 = DM(I4, M6);\n"
"    F0 = F0 - F12, R12 = DM(I4, M6);\n"     /* (1 - w) - hz */
"    F8 = F2 * F8;\n"
"    F8 = F12 + F8, R12 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F12 + F8, R12 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F12 + F8;\n"
"    F2 = F2 * F2;\n"
"    F8 = F2 * F8;\n"                        /* c */
"    F12 = F1 * F4;\n"
"    F8 = F8 - F12;\n"
"    F0 = F0 + F8;\n"
"    F0 = F5 + F0;\n"
".L_sinf_sign:\n"
"    R3 = PASS R3;\n"
"    IF LT F0 = -F0;\n"
"    R3 = DM(-2, I6);\n"
"    R5 = DM(-3, I6);\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    NOP;\n"
"    RFRAME;\n"
".L_sinf_tiny:\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    R0 = R4;\n"
"    RFRAME;\n"
"    .size _sinf, . - _sinf;\n"
);
#endif

#ifdef __SHARC__
/* cosf(x in R4) -> R0: sinf's assembly with cosf's kernel choice (cos for an even quadrant)
 * and sign (bit 1 of the quadrant + 1), 1 for |x| < 2^-12; same table, same registers. */
asm(
"    .global _cosf;\n"
"    .type _cosf, @function;\n"
"_cosf:\n"
"    I4 = ___sharc_libm_sinf_k;\n"
"    F0 = ABS F4, R1 = DM(I4, M6);\n"        /* 256 */
"    COMP(F0, F1), R2 = DM(I4, M6);\n"       /* 2^-12 */
"    IF GE JUMP ___sharc_libm_cosf_c;\n"
"    COMP(F0, F2), R1 = DM(I4, M6);\n"       /* 2/pi */
"    IF LT JUMP .L_cosf_tiny;\n"
"    F1 = F0 * F1, R2 = DM(I4, M6);\n"       /* 1.5 2^23 */
"    F1 = F1 + F2, DM(I7, M7) = R3;\n"
"    F1 = F1 - F2, R2 = DM(I4, M6);\n"       /* kf; P0 */
"    F2 = F1 * F2, R8 = DM(I4, M6);\n"       /* kf P0; P1 */
"    R12 = TRUNC F1, DM(I7, M7) = R5;\n"     /* k */
"    F2 = F0 - F2;\n"                        /* a */
"    F8 = F1 * F8;\n"                        /* b = -(k (-P1)) */
"    F0 = F2 + F8;\n"                        /* s */
"    F4 = F0 - F2;\n"                        /* bb */
"    F5 = F0 - F4;\n"
"    F5 = F2 - F5;\n"
"    F8 = F8 - F4;\n"
"    F5 = F5 + F8, R2 = DM(I4, M6);\n"       /* e; P2 */
"    F2 = F1 * F2, R8 = DM(I4, M6);\n"       /* P3 */
"    F5 = F5 + F2;\n"                        /* e - k (-P2) */
"    F1 = F1 * F8;\n"
"    F5 = F5 - F1;\n"                        /* lo */
"    F1 = F0 + F5;\n"                        /* rh */
"    F2 = F1 - F0;\n"
"    F4 = F1 - F2;\n"
"    F4 = F0 - F4;\n"
"    F2 = F5 - F2;\n"
"    F4 = F4 + F2;\n"                        /* rl */
"    R8 = FEXT R12 BY 0:1;\n"
"    R12 = R12 + 1;\n"
"    R3 = LSHIFT R12 BY 30;\n"               /* sign: bit 1 of the quadrant + 1 */
"    R8 = PASS R8;\n"
"    IF EQ JUMP .L_cosf_cosk;\n"
"    F2 = F1 * F1, R8 = DM(I4, M6);\n"       /* z */
"    F8 = F2 * F8, R0 = DM(I4, M6);\n"
"    F8 = F0 + F8, R0 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F0 + F8, R0 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F0 + F8, R0 = DM(I4, M6);\n"       /* 1/2 */
"    F8 = F2 * F8;\n"                        /* p */
"    F2 = F0 * F2, R0 = DM(I4, M6);\n"       /* z/2; 1 */
"    F2 = F0 - F2;\n"
"    F2 = F4 * F2;\n"
"    F8 = F1 * F8;\n"
"    F2 = F2 + F8;\n"                        /* lo */
"    JUMP .L_cosf_sign (DB);\n"
"    F0 = F1 + F2;\n"
"    NOP;\n"
".L_cosf_cosk:\n"
"    MODIFY(I4, 6);\n"
"    F2 = F1 * F1, R0 = DM(I4, M6);\n"       /* z; 1/2 */
"    F12 = F0 * F2, R0 = DM(I4, M6);\n"      /* hz; 1 */
"    F5 = F0 - F12;\n"                       /* w */
"    F0 = F0 - F5, R8 = DM(I4, M6);\n"
"    F0 = F0 - F12, R12 = DM(I4, M6);\n"     /* (1 - w) - hz */
"    F8 = F2 * F8;\n"
"    F8 = F12 + F8, R12 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F12 + F8, R12 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F12 + F8;\n"
"    F2 = F2 * F2;\n"
"    F8 = F2 * F8;\n"                        /* c */
"    F12 = F1 * F4;\n"
"    F8 = F8 - F12;\n"
"    F0 = F0 + F8;\n"
"    F0 = F5 + F0;\n"
".L_cosf_sign:\n"
"    R3 = PASS R3;\n"
"    IF LT F0 = -F0;\n"
"    R3 = DM(-2, I6);\n"
"    R5 = DM(-3, I6);\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    NOP;\n"
"    RFRAME;\n"
".L_cosf_tiny:\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    R0 = 0x3F800000;\n"
"    RFRAME;\n"
"    .size _cosf, . - _cosf;\n"
);

#endif

#ifdef __SHARC__
/* sincosf(x in R4, sp in R8, cp in R12): sinf's reduction once, then both kernels (the
 * table holds the sin then the cos constants, read in order), the quadrant's swap and signs
 * as in the C. Cold path and tiny arguments as sinf. Registers: R0-R2, R4, R8, R12, I4
 * (caller-saved) and R3, R5-R7 (saved); sp and cp wait on the stack. */
asm(
"    .global _sincosf;\n"
"    .type _sincosf, @function;\n"
"_sincosf:\n"
"    I4 = ___sharc_libm_sinf_k;\n"
"    F0 = ABS F4, R1 = DM(I4, M6);\n"        /* 256 */
"    COMP(F0, F1), R2 = DM(I4, M6);\n"       /* 2^-12 */
"    IF GE JUMP ___sharc_libm_sincosf_c;\n"
"    COMP(F0, F2), R1 = DM(I4, M6);\n"       /* 2/pi */
"    IF LT JUMP .L_sincosf_tiny;\n"
"    DM(I7, M7) = R8;\n"                     /* -2: sp */
"    DM(I7, M7) = R12;\n"                    /* -3: cp */
"    F1 = F0 * F1, R2 = DM(I4, M6);\n"       /* 1.5 2^23 */
"    F1 = F1 + F2, DM(I7, M7) = R3;\n"       /* -4 */
"    F1 = F1 - F2, R2 = DM(I4, M6);\n"       /* kf; P0 */
"    F2 = F1 * F2, R8 = DM(I4, M6);\n"       /* kf P0; P1 */
"    R12 = TRUNC F1, DM(I7, M7) = R5;\n"     /* k; -5 */
"    F2 = F0 - F2, DM(I7, M7) = R6;\n"       /* a; -6 */
"    F8 = F1 * F8, DM(I7, M7) = R7;\n"       /* b; -7 */
"    F0 = F2 + F8, R7 = R4;\n"               /* s; x */
"    F4 = F0 - F2, R6 = R12;\n"              /* bb; k */
"    F5 = F0 - F4;\n"
"    F5 = F2 - F5;\n"
"    F8 = F8 - F4;\n"
"    F5 = F5 + F8, R2 = DM(I4, M6);\n"       /* e; P2 */
"    F2 = F1 * F2, R8 = DM(I4, M6);\n"       /* P3 */
"    F5 = F5 + F2;\n"
"    F1 = F1 * F8;\n"
"    F5 = F5 - F1;\n"                        /* lo */
"    F1 = F0 + F5;\n"                        /* rh */
"    F2 = F1 - F0;\n"
"    F4 = F1 - F2;\n"
"    F4 = F0 - F4;\n"
"    F2 = F5 - F2;\n"
"    F4 = F4 + F2;\n"                        /* rl */
/* sin kernel */
"    F2 = F1 * F1, R8 = DM(I4, M6);\n"
"    F8 = F2 * F8, R0 = DM(I4, M6);\n"
"    F8 = F0 + F8, R0 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F0 + F8, R0 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F0 + F8, R0 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F2 = F0 * F2, R0 = DM(I4, M6);\n"
"    F2 = F0 - F2;\n"
"    F2 = F4 * F2;\n"
"    F8 = F1 * F8;\n"
"    F2 = F2 + F8;\n"
"    F3 = F1 + F2;\n"                        /* s */
/* cos kernel */
"    F2 = F1 * F1, R0 = DM(I4, M6);\n"
"    F12 = F0 * F2, R0 = DM(I4, M6);\n"
"    F5 = F0 - F12;\n"
"    F0 = F0 - F5, R8 = DM(I4, M6);\n"
"    F0 = F0 - F12, R12 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F12 + F8, R12 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F12 + F8, R12 = DM(I4, M6);\n"
"    F8 = F2 * F8;\n"
"    F8 = F12 + F8;\n"
"    F2 = F2 * F2;\n"
"    F8 = F2 * F8;\n"
"    F12 = F1 * F4;\n"
"    F8 = F8 - F12;\n"
"    F0 = F0 + F8;\n"
"    F0 = F5 + F0;\n"                        /* c */
/* odd quadrant: swap; signs: s by bit 1 of k xor x's, c by bit 1 of k + 1 */
"    R8 = FEXT R6 BY 0:1;\n"
"    R8 = PASS R8;\n"
"    IF NE R2 = R3;\n"
"    IF NE R3 = R0;\n"
"    IF NE R0 = R2;\n"
"    R12 = LSHIFT R6 BY 30;\n"
"    R12 = R12 XOR R7;\n"
"    R12 = PASS R12;\n"
"    IF LT F3 = -F3;\n"
"    R6 = R6 + 1;\n"
"    R6 = LSHIFT R6 BY 30;\n"
"    R6 = PASS R6;\n"
"    IF LT F0 = -F0;\n"
"    R2 = DM(-2, I6);\n"                     /* sp: no I4 load through I6 (PGR 9-13) */
"    R8 = DM(-3, I6);\n"                     /* cp */
"    I4 = R2;\n"
"    DM(I4, M5) = R3;\n"
"    I4 = R8;\n"
"    DM(I4, M5) = R0;\n"
"    R3 = DM(-4, I6);\n"
"    R5 = DM(-5, I6);\n"
"    R6 = DM(-6, I6);\n"
"    R7 = DM(-7, I6);\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    NOP;\n"
"    RFRAME;\n"
".L_sincosf_tiny:\n"
"    I4 = R8;\n"
"    DM(I4, M5) = R4;\n"
"    I4 = R12;\n"
"    R0 = 0x3F800000;\n"
"    DM(I4, M5) = R0;\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    NOP;\n"
"    RFRAME;\n"
"    .size _sincosf, . - _sincosf;\n"
);
#endif
