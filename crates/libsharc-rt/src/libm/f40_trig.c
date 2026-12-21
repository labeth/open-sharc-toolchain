// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* sin, cos, tan and sincos in the 40-bit format (__sharc_sin40, __sharc_cos40,
 * __sharc_tan40, __sharc_sincos40).
 *
 * Reduction: |x| = n pi/2 + r, |r| <= pi/4, with r as a pair rh + rl.
 * - |x| < 1600 (n < 2^10): W. J. Cody and W. Waite, "Software Manual for the Elementary
 *   Functions", 1980: pi/2 in three parts of 22 bits and a fourth of 32 (98 bits), n times
 *   each of the first three is exact, and the subtractions are exact or carried as TwoSum
 *   errors. A 40-bit number in this range comes no closer than 2^-35.56 to a multiple of
 *   pi/2, so r keeps more than 50 bits.
 * - larger |x|: M. Payne and R. Hanek, "Radian reduction for trigonometric functions",
 *   ACM SIGNUM Newsletter 18(1), 1983, in integers: the 32-bit significand times a 128-bit
 *   window of 2/pi, chosen by the exponent so that the product's top two bits are n mod 4
 *   and the 126 below it the fraction of a quarter turn. Over all exponents the closest
 *   a 40-bit number comes to a multiple of pi/2 is 2^-39.63 of a quarter turn (continued
 *   fractions, scripts/libm/gen_f40.py trigworst), so 64 bits taken after the leading one
 *   of a fraction good to 2^-94 are enough.
 * Kernels on |r| <= pi/4 (minimax polynomials): sin r = r + r^3 S(r^2), and cos r =
 * 1 - z/2 + z^2 C(z) with z = r^2 exact (Dekker) and 1 - z/2 as an exact sum; each returns
 * a pair. tan is sin/cos or -cos/sin from the pairs, one division and its exact residual
 * (Dekker) times a float reciprocal.
 *
 * sinpi, cospi (C23 7.12.4.13, 7.12.4.12; __sharc_sinpi40, __sharc_cospi40): |x| = n/2 + r
 * with n = rint(2|x|) and r exact (|r| <= 1/4), pi r as a pair (Dekker's product), then the
 * same kernels and the quadrant n mod 4. Integers give +-0 (sinpi, the sign of x) and +-1
 * (cospi), n + 1/2 gives +0 for cospi. Measured errors: docs/libm.md. */
#include "f40_core.h"

/* scripts/libm/gen_f40.py trig */
/* SP: weighted error 2^-41.21 (unrounded minimax 2^-47.41), 5 coefficients on [1e-30, 0.629249] */
#define SP0 -0x1.55555556p-3w
#define SP1 0x1.111111b4p-7w
#define SP2 -0x1.a01ac1d2p-13w
#define SP3 0x1.72362404p-19w
#define SP4 -0x1.c83857f2p-26w
/* CP: weighted error 2^-46.28 (unrounded minimax 2^-53.32), 5 coefficients on [1e-30, 0.629249] */
#define CP0 0x1.55555556p-5w
#define CP1 -0x1.6c16c26p-10w
#define CP2 0x1.a01aefe8p-16w
#define CP3 -0x1.2844ecd8p-22w
#define CP4 0x1.39512a28p-29w
#define PIO4 0x1.921fb544p-1w /* pi/4 rounded down */
#define INVPIO2 0x1.45f306dcp-1w /* 2/pi */
#define PIO2_1 0x1.921fb8p+0w
#define PIO2_2 -0x1.5dde98p-23w
#define PIO2_3 0x1.846988p-48w
#define PIO2_4 0x1.8cc51702p-72w
/* pi/2 - (PIO2_1 + ... + PIO2_4) = 2^-105.8 */
/* for n < 2^10 the reduced argument is at least 2^-35.56 (n = 15) */
#define PIO2_HI 0x1.921fb544p+0w /* pi/2 */
#define PIO2_LO 0x1.0b4611a6p-34w
#define PI_HI 0x1.921fb544p+1w /* pi (sinpi, cospi) */
#define PI_LO 0x1.0b4611a6p-33w
static const unsigned TWO_OVER_PI[10] = {
    0x00000000u, 0x00000000u, 0xa2f9836eu, 0x4e441529u, 0xfc2757d1u,
    0xf534ddc0u, 0xdb629599u, 0x3c439041u, 0xfe5163abu, 0xdebbc561u,
};

/* 1.5 2^31: adding and subtracting it rounds |z| < 2^30 to an integer */
#define LM40_SHIFT 0x1.8p+31w

/* sin(x + xl) = result + *lo for |x| <= pi/4 (and a little more), |xl| <= 2^-32 |x| */
// TRLC-LINKS: REQ-TC-1483
static inline __f40 sin_k(__f40 x, __f40 xl, __f40 *lo)
{
    __f40 z = x * x, hi;
    __f40 s = SP0 + z * (SP1 + z * (SP2 + z * (SP3 + z * SP4)));
    lm40_fast2sum(x, x * z * s + xl * (1.0w - 0.5w * z), &hi, lo);
    return hi;
}

/* cos(x + xl) = result + *lo, likewise */
// TRLC-LINKS: REQ-TC-1483
static inline __f40 cos_k(__f40 x, __f40 xl, __f40 *lo)
{
    __f40 z, zl, w, e, hi;
    lm40_two_prod(x, x, &z, &zl);
    lm40_fast2sum(1.0w, -0.5w * z, &w, &e); /* 1 - z/2 = w + e exactly */
    __f40 c = CP0 + z * (CP1 + z * (CP2 + z * (CP3 + z * CP4)));
    lm40_fast2sum(w, (z * z * c - (0.5w * zl + x * xl)) + e, &hi, lo);
    return hi;
}

/* The integer v 2^-126 in [0, 2^-1] of a quarter turn (v in m[0..3], most significant
 * word first, below 2^125) times pi/2, as a pair. */
// TRLC-LINKS: REQ-TC-1483
static void frac_times_pio2(unsigned *m, __f40 *rh, __f40 *rl)
{
    int lz = 0, k;
    for (k = 0; k < 2 && m[0] == 0u; k++) {
        m[0] = m[1];
        m[1] = m[2];
        m[2] = m[3];
        m[3] = 0u;
        lz += 32;
    }
    if (m[0] == 0u) {
        *rh = 0.0w;
        *rl = 0.0w;
        return;
    }
    for (k = 16; k > 0; k >>= 1) {
        if ((m[0] >> (32 - k)) == 0u) {
            m[0] = (m[0] << k) | (m[1] >> (32 - k));
            m[1] = (m[1] << k) | (m[2] >> (32 - k));
            m[2] = m[2] << k;
            lz += k;
        }
    }
    /* the fraction is m[0] 2^(-30 - lz) + m[1] 2^(-62 - lz) + ..., bit 31 of m[0] set */
    __f40 fh = lm40_make(((unsigned)(128 - lz) << 23) | ((m[0] & 0x7FFFFFFFu) >> 8), m[0]);
    __f40 fl = (__f40)(int)(m[1] >> 1) * lm40_pow2(-61 - lz);
    __f40 p, pl;
    lm40_two_prod(fh, PIO2_HI, &p, &pl);
    lm40_fast2sum(p, pl + (fh * PIO2_LO + fl * PIO2_HI), rh, rl);
}

/* x = n pi/2 + (*rh + *rl) for finite x > pi/4, |*rh + *rl| <= pi/4; returns n mod 4. */
// TRLC-LINKS: REQ-TC-1483
static int rem_pio2(__f40 x, __f40 *rh, __f40 *rl)
{
    if (x < 1600.0w) {
        __f40 kf = (x * INVPIO2 + LM40_SHIFT) - LM40_SHIFT; /* rint(x 2/pi) */
        __f40 a = x - kf * PIO2_1; /* exact */
        __f40 r1, e1, r2, e2;
        lm40_two_sum(a, -(kf * PIO2_2), &r1, &e1);
        lm40_two_sum(r1, -(kf * PIO2_3), &r2, &e2);
        lm40_fast2sum(r2, (e1 + e2) - kf * PIO2_4, rh, rl);
        return (int)kf & 3;
    }
    unsigned hi = lm40_hi(x);
    unsigned sig = 0x80000000u | ((hi & 0x007FFFFFu) << 8) | lm40_lo(x);
    int s = (int)((hi >> 23) & 0xFFu) - 127 + 31; /* the window's first bit in the table */
    int i = s >> 5, sh = s & 31, k;
    unsigned w[4], m[4];
    for (k = 0; k < 4; k++) {
        w[k] = TWO_OVER_PI[i + k] << sh;
        if (sh)
            w[k] |= TWO_OVER_PI[i + k + 1] >> (32 - sh);
    }
    /* sig times the window, modulo 2^128: m[0] the top word */
    unsigned long long p0 = (unsigned long long)sig * w[3];
    unsigned long long p1 = (unsigned long long)sig * w[2];
    unsigned long long p2 = (unsigned long long)sig * w[1];
    unsigned long long t;
    m[3] = (unsigned)p0;
    t = (p0 >> 32) + (unsigned)p1;
    m[2] = (unsigned)t;
    t = (t >> 32) + (p1 >> 32) + (unsigned)p2;
    m[1] = (unsigned)t;
    m[0] = (unsigned)(t >> 32) + (unsigned)(p2 >> 32) + sig * w[0];
    /* the top two bits are n mod 4; the rest the fraction of a quarter turn, rounded to
     * the nearest multiple: above one half, n + 1 and the fraction minus one */
    int n = (int)(m[0] >> 30);
    int neg = (int)((m[0] >> 29) & 1u);
    m[0] &= 0x3FFFFFFFu;
    if (neg) {
        /* 2^126 - v */
        unsigned c = 1u;
        for (k = 3; k >= 0; k--) {
            m[k] = ~m[k] + c;
            c = c && m[k] == 0u;
        }
        m[0] &= 0x3FFFFFFFu;
        n = n + 1;
    }
    frac_times_pio2(m, rh, rl);
    if (neg) {
        *rh = -*rh;
        *rl = -*rl;
    }
    return n & 3;
}

/* sin and cos of |x| for finite |x| > pi/4: (-1)^(q >> 1) times the kernel q & 1 picks */
// TRLC-LINKS: REQ-TC-1483
static __f40 sincos_q(__f40 rh, __f40 rl, int q)
{
    __f40 lo, h = (q & 1) ? cos_k(rh, rl, &lo) : sin_k(rh, rl, &lo);
    h = h + lo;
    return (q & 2) ? -h : h;
}

// TRLC-LINKS: REQ-TC-1483
__f40 __sharc_sin40(__f40 x)
{
    __f40 ax = __builtin_fabsf40(x), rh, rl;
    if (!(ax < LM40_INF))
        return x - x; /* infinity and NaN: NaN */
    if (ax < 0x1p-17w)
        return x; /* x^3/6 is below 2^-36 ulp; keeps -0 */
    if (ax <= PIO4) {
        rh = sin_k(x, 0.0w, &rl);
        return rh + rl;
    }
    int n = rem_pio2(ax, &rh, &rl);
    rh = sincos_q(rh, rl, n);
    return x < 0.0w ? -rh : rh;
}

// TRLC-LINKS: REQ-TC-1483
__f40 __sharc_cos40(__f40 x)
{
    __f40 ax = __builtin_fabsf40(x), rh, rl;
    if (!(ax < LM40_INF))
        return x - x;
    if (ax < 0x1p-17w)
        return 1.0w; /* x^2/2 is below 2^-35 */
    if (ax <= PIO4) {
        rh = cos_k(ax, 0.0w, &rl);
        return rh + rl;
    }
    int n = rem_pio2(ax, &rh, &rl);
    return sincos_q(rh, rl, n + 1);
}

// TRLC-LINKS: REQ-TC-1483
void __sharc_sincos40(__f40 x, __f40 *s, __f40 *c)
{
    __f40 ax = __builtin_fabsf40(x), rh = ax, rl = 0.0w, v;
    int n = 0;
    if (!(ax < LM40_INF)) {
        *s = x - x;
        *c = x - x;
        return;
    }
    if (ax < 0x1p-17w) {
        *s = x;
        *c = 1.0w;
        return;
    }
    if (!(ax <= PIO4))
        n = rem_pio2(ax, &rh, &rl);
    v = sincos_q(rh, rl, n);
    *s = x < 0.0w ? -v : v;
    *c = sincos_q(rh, rl, n + 1);
}

// TRLC-LINKS: REQ-TC-1483
__f40 __sharc_tan40(__f40 x)
{
    __f40 ax = __builtin_fabsf40(x), rh = ax, rl = 0.0w;
    __f40 sh, sl, ch, cl, nh, nl, dh, dl, q, p, pl;
    int n = 0;
    if (!(ax < LM40_INF))
        return x - x;
    if (ax < 0x1p-17w)
        return x; /* x^3/3 is below 2^-35 ulp; keeps -0 */
    if (!(ax <= PIO4))
        n = rem_pio2(ax, &rh, &rl);
    sh = sin_k(rh, rl, &sl);
    ch = cos_k(rh, rl, &cl);
    if (n & 1) { /* -cos/sin */
        nh = -ch, nl = -cl, dh = sh, dl = sl;
    } else {
        nh = sh, nl = sl, dh = ch, dl = cl;
    }
    /* (nh + nl) / (dh + dl) = q + ((nh - q dh) + nl - q dl) / dh, the residual exact */
    q = nh / dh;
    lm40_two_prod(q, dh, &p, &pl);
    q = q + (((nh - p) - pl) + (nl - q * dl)) * (__f40)(1.0f / (float)dh);
    return x < 0.0w ? -q : q;
}

/* |x| = n/2 + r for finite ax = |x|, n = rint(2 ax) (either way at a tie), r exact;
 * pi r = *rh + *rl; returns n mod 4. */
// TRLC-LINKS: REQ-TC-1512
static int rem_half(__f40 ax, __f40 *rh, __f40 *rl)
{
    int n;
    __f40 r, p, pl;
    if (ax < 0x1p+29w) {
        __f40 nf = (2.0w * ax + LM40_SHIFT) - LM40_SHIFT; /* 2 ax < 2^30 */
        n = (int)nf;
        r = ax - 0.5w * nf; /* exact */
    } else {
        /* a multiple of 1/4: t = 4 ax mod 8 from the significand, n = (t + 1) >> 1 */
        unsigned hi = lm40_hi(ax);
        unsigned sig = 0x80000000u | ((hi & 0x007FFFFFu) << 8) | lm40_lo(ax);
        int sh = (int)((hi >> 23) & 0xFFu) - 127 - 29;
        int t = sh >= 3 ? 0 : (int)((sig << sh) & 7u);
        n = (t + 1) >> 1;
        r = (__f40)(t - 2 * n) * 0.25w;
    }
    lm40_two_prod(r, PI_HI, &p, &pl);
    lm40_fast2sum(p, pl + r * PI_LO, rh, rl);
    return n & 3;
}

// TRLC-LINKS: REQ-TC-1512
__f40 __sharc_sinpi40(__f40 x)
{
    __f40 ax = __builtin_fabsf40(x), rh, rl;
    if (!(ax < LM40_INF))
        return x - x; /* infinity and NaN: NaN */
    if (ax == 0.0w)
        return x; /* keeps -0 */
    if (ax < 0x1p-60w) {
        /* sin(pi x) rounds as pi x; scaled by 2^64 so the low parts of the product do
         * not flush */
        __f40 xs = x * 0x1p+64w;
        lm40_two_prod(xs, PI_HI, &rh, &rl);
        return (rh + (rl + xs * PI_LO)) * 0x1p-64w;
    }
    int n = rem_half(ax, &rh, &rl);
    rh = sincos_q(rh, rl, n);
    if (rh == 0.0w)
        return x * 0.0w; /* an integer: a zero with the sign of x */
    return x < 0.0w ? -rh : rh;
}

// TRLC-LINKS: REQ-TC-1512
__f40 __sharc_cospi40(__f40 x)
{
    __f40 ax = __builtin_fabsf40(x), rh, rl;
    if (!(ax < LM40_INF))
        return x - x;
    int n = rem_half(ax, &rh, &rl);
    rh = sincos_q(rh, rl, n + 1);
    if (rh == 0.0w)
        return 0.0w; /* n + 1/2: +0 */
    return rh;
}
