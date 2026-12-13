// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* libsharc-rt soft double: IEEE 754 binary64 helpers called by sharc-cc for `-fdouble64`
 * (docs/abi.md "Run-time helper routines").
 *
 * Semantics are those of the sir interpreter (sir::interp, sir::arith::f64_canon):
 * arithmetic is IEEE 754 binary64 with round to nearest, ties to even, and gradual
 * underflow (subnormals); every NaN result is the canonical 0x7FF8000000000000.
 * Conversions follow sir::interp::convert: binary64 to float rounds to the SHARC float
 * format (tiny results flush to zero, NaN gives all ones), float to binary64 is exact
 * (denormal floats are zero), binary64 to integers truncate toward zero and saturate with
 * NaN giving 0, and the fractional conversions go through the 40-bit float format exactly
 * as the interpreter defines.
 *
 * Algorithms are the textbook ones (shift-and-round addition, schoolbook multiplication,
 * digit-recurrence division and square root with exact remainders). A binary64 value is
 * handled as two 32-bit words, least significant first (docs/abi.md); the C type `double`
 * is never used because it is 32 bits wide in the default model, and this file is built
 * with the default model.
 *
 * Most work uses 32-bit operations. 64-bit add, subtract and logic are inline in sharc-cc;
 * 64-bit multiply, divide, shift and compare would be calls to rt.c, so they are avoided.
 * Division and square root take quotient digits from single-precision float estimates
 * (hardware multiply and add) and then correct each digit against an exact integer
 * remainder, so the result never depends on the estimates' accuracy, only the time does.
 */

typedef unsigned int u32;
typedef int i32;
typedef unsigned long long u64;
typedef long long i64;

/* A 64-bit value and its two words, least significant first. */
typedef union {
    u64 v;
    u32 w[2];
} w64;

typedef union {
    float f;
    u32 u;
} fbits;

/* High word of the unsigned 32 x 32 -> 64 product: the 0.32 fractional multiply returns
 * bits 63..32 of the exact product (`MRF = Rx * Ry (UUF)`, PGR 11-49). */
typedef union {
    unsigned _Fract q;
    u32 u;
} uqbits;
#define MULHI(r, a, b)                                                                     \
    do {                                                                                   \
        uqbits mh_x, mh_y;                                                                 \
        mh_x.u = (a);                                                                      \
        mh_y.u = (b);                                                                      \
        mh_x.q = mh_x.q * mh_y.q;                                                          \
        (r) = mh_x.u;                                                                      \
    } while (0)

#define SIGN 0x80000000u
#define EXPM 0x7FF00000u
#define FRACH 0x000FFFFFu
#define HIDDEN 0x00100000u
#define NAN_HI 0x7FF80000u

/* (h, l) >>= n for n >= 0, ORing every bit shifted out into bit 0 ("sticky"). */
#define SHR_JAM(h, l, n)                                                                   \
    do {                                                                                   \
        int sj_n = (n);                                                                    \
        u32 sj_s;                                                                          \
        if (sj_n >= 64) {                                                                  \
            (l) = ((h) | (l)) != 0;                                                        \
            (h) = 0;                                                                       \
        } else if (sj_n >= 32) {                                                           \
            if (sj_n == 32) {                                                              \
                sj_s = (l);                                                                \
                (l) = (h);                                                                 \
            } else {                                                                       \
                sj_s = ((h) << (64 - sj_n)) | (l);                                         \
                (l) = (h) >> (sj_n - 32);                                                  \
            }                                                                              \
            (l) = (l) | (sj_s != 0);                                                       \
            (h) = 0;                                                                       \
        } else if (sj_n > 0) {                                                             \
            sj_s = (l) << (32 - sj_n);                                                     \
            (l) = ((l) >> sj_n) | ((h) << (32 - sj_n)) | (sj_s != 0);                      \
            (h) = (h) >> sj_n;                                                             \
        }                                                                                  \
    } while (0)

/* (h, l) <<= n for 0 < n < 64. */
#define SHL64(h, l, n)                                                                     \
    do {                                                                                   \
        int sl_n = (n);                                                                    \
        if (sl_n >= 32) {                                                                  \
            (h) = (l) << (sl_n - 32);                                                      \
            (l) = 0;                                                                       \
        } else {                                                                           \
            (h) = ((h) << sl_n) | ((l) >> (32 - sl_n));                                    \
            (l) = (l) << sl_n;                                                             \
        }                                                                                  \
    } while (0)

// TRLC-LINKS: REQ-TC-217
static int clz32(u32 x)
{
    int n = 0;
    if (x == 0)
        return 32;
    if ((x & 0xFFFF0000u) == 0) {
        n = 16;
        x = x << 16;
    }
    if ((x & 0xFF000000u) == 0) {
        n = n + 8;
        x = x << 8;
    }
    if ((x & 0xF0000000u) == 0) {
        n = n + 4;
        x = x << 4;
    }
    if ((x & 0xC0000000u) == 0) {
        n = n + 2;
        x = x << 2;
    }
    if ((x & 0x80000000u) == 0)
        n = n + 1;
    return n;
}

#define CLZ64(h, l) ((h) ? clz32(h) : 32 + clz32(l))

/* Returns the binary64 with high word h and low word l through the function's `w64 x`
 * (one stack slot per function keeps the frames small). */
#define RET64(h, l)                                                                        \
    do {                                                                                   \
        x.w[0] = (l);                                                                      \
        x.w[1] = (h);                                                                      \
        return x.v;                                                                        \
    } while (0)

/* Rounds and packs sign * m * 2^(e - 1023 - 62).
 *
 * m < 2^63 has its leading one at bit 62 when e >= 1 (a normal result), or is smaller with
 * e == 1 (a subnormal result); bit 0 may be a sticky bit. The ten bits below the binary64
 * significand are the rounding bits. e >= 0x7FF overflows to infinity; e < 1 shifts the
 * significand right first (gradual underflow, IEEE 754 subclause 7.5). A rounding carry
 * out of the significand increments the exponent field through the addition below, which
 * also turns the largest finite exponent into infinity. */
// TRLC-LINKS: REQ-TC-217
static u64 roundpack(u32 sign, int e, u32 mh, u32 ml)
{
    w64 x;
    u32 rb, qh, ql;
    if (e >= 0x7FF)
        RET64(sign | EXPM, 0);
    if (e < 1) {
        SHR_JAM(mh, ml, 1 - e);
        e = 1;
    }
    rb = ml & 0x3FFu;
    ml = ml + 0x200u;
    if (ml < 0x200u)
        mh = mh + 1;
    ql = (ml >> 10) | (mh << 22);
    qh = mh >> 10;
    if (rb == 0x200u)
        ql = ql & ~1u; /* tie: to even */
    RET64(sign + ((u32)(e - 1) << 20) + qh, ql);
}

/* NaN test on the high and low words. */
#define ISNAN(h, l) (((h) & 0x7FFFFFFFu) > EXPM || (((h) & 0x7FFFFFFFu) == EXPM && (l) != 0))

/* ------------------------------------------------------------------ add, subtract */

#ifndef __SHARC_PLUS__ /* native on SHARC+: sharcplus/dp.s */
// TRLC-LINKS: REQ-TC-217
u64 _sharc_dadd(u64 a, u64 b)
{
    w64 x, y;
    u32 ah, al, bh, bl, sa, sb, mh, ml, t;
    int ea, eb, n;
    x.v = a;
    y.v = b;
    ah = x.w[1];
    al = x.w[0];
    bh = y.w[1];
    bl = y.w[0];
    /* Order the operands so that |a| >= |b|: the magnitude bits order like integers. */
    {
        u32 ma = ah & 0x7FFFFFFFu, mb = bh & 0x7FFFFFFFu;
        if (ma < mb || (ma == mb && al < bl)) {
            t = ah;
            ah = bh;
            bh = t;
            t = al;
            al = bl;
            bl = t;
        }
    }
    sa = ah & SIGN;
    sb = bh & SIGN;
    ea = (int)((ah >> 20) & 0x7FFu);
    eb = (int)((bh >> 20) & 0x7FFu);
    if (ea == 0x7FF) {
        /* a is the larger magnitude: a NaN b makes a NaN too. */
        if ((ah & FRACH) | al)
            RET64(NAN_HI, 0);
        if (eb == 0x7FF && sa != sb)
            RET64(NAN_HI, 0); /* inf - inf */
        RET64(ah, al);
    }
    if (((bh & 0x7FFFFFFFu) | bl) == 0) {
        /* b is zero: exact. Both zero: -0 only when both are -0. */
        if (((ah & 0x7FFFFFFFu) | al) == 0)
            RET64(sa & sb, 0);
        RET64(ah, al);
    }
    /* Significands with the hidden bit at bit 62 (ten rounding bits below the 53). */
    ah = ah & FRACH;
    if (ea)
        ah = ah | HIDDEN;
    else
        ea = 1;
    bh = bh & FRACH;
    if (eb)
        bh = bh | HIDDEN;
    else
        eb = 1;
    ah = (ah << 10) | (al >> 22);
    al = al << 10;
    bh = (bh << 10) | (bl >> 22);
    bl = bl << 10;
    SHR_JAM(bh, bl, ea - eb);
    if (sa == sb) {
        ml = al + bl;
        mh = ah + bh + (ml < al);
        if (mh & 0x80000000u) {
            ml = (ml >> 1) | (mh << 31) | (ml & 1u);
            mh = mh >> 1;
            ea = ea + 1;
        }
    } else {
        ml = al - bl;
        mh = ah - bh - (al < bl);
        if ((mh | ml) == 0)
            return 0; /* exact cancellation: +0 when rounding to nearest */
        n = CLZ64(mh, ml) - 1;
        if (n > ea - 1)
            n = ea - 1; /* subnormal: stop at the minimum exponent */
        if (n > 0) {
            SHL64(mh, ml, n);
            ea = ea - n;
        }
    }
    return roundpack(sa, ea, mh, ml);
}
#else
u64 _sharc_dadd(u64 a, u64 b);
#endif


#ifndef __SHARC_PLUS__ /* native on SHARC+: sharcplus/dp.s */
// TRLC-LINKS: REQ-TC-217
u64 _sharc_dsub(u64 a, u64 b)
{
    return _sharc_dadd(a, b ^ 0x8000000000000000ull);
}
#else
u64 _sharc_dsub(u64 a, u64 b);
#endif


/* ------------------------------------------------------------------ multiply */

/* Unpacks a finite nonzero value to a 53-bit significand (h, l) with its leading one at
 * bit 52 and returns the biased exponent it has with that significand (below 1 for
 * subnormals). */
#define UNPACK_NORM(h, l, e)                                                               \
    do {                                                                                   \
        (e) = (int)(((h) >> 20) & 0x7FFu);                                                 \
        (h) = (h) & FRACH;                                                                 \
        if (e) {                                                                           \
            (h) = (h) | HIDDEN;                                                            \
        } else {                                                                           \
            int un_n = CLZ64((h), (l)) - 11;                                               \
            SHL64((h), (l), un_n);                                                         \
            (e) = 1 - un_n;                                                                \
        }                                                                                  \
    } while (0)

#ifndef __SHARC_PLUS__ /* native on SHARC+: sharcplus/dp.s */
// TRLC-LINKS: REQ-TC-217
u64 _sharc_dmul(u64 a, u64 b)
{
    w64 x, y;
    u32 ah, al, bh, bl, sign;
    u32 h00, l00, h01, l01, h10, l10, h11, l11, p1, p2, p3, c, c2;
    int ea, eb, e;
    x.v = a;
    y.v = b;
    ah = x.w[1];
    al = x.w[0];
    bh = y.w[1];
    bl = y.w[0];
    sign = (ah ^ bh) & SIGN;
    if ((ah & EXPM) == EXPM || (bh & EXPM) == EXPM) {
        if (ISNAN(ah, al) || ISNAN(bh, bl))
            RET64(NAN_HI, 0);
        if ((((ah & 0x7FFFFFFFu) | al) == 0) || (((bh & 0x7FFFFFFFu) | bl) == 0))
            RET64(NAN_HI, 0); /* inf * 0 */
        RET64(sign | EXPM, 0);
    }
    if ((((ah & 0x7FFFFFFFu) | al) == 0) || (((bh & 0x7FFFFFFFu) | bl) == 0))
        RET64(sign, 0);
    UNPACK_NORM(ah, al, ea);
    UNPACK_NORM(bh, bl, eb);
    /* Leading ones at bit 63; the 128-bit product then lies in [2^126, 2^128). */
    ah = (ah << 11) | (al >> 21);
    al = al << 11;
    bh = (bh << 11) | (bl >> 21);
    bl = bl << 11;
    l00 = al * bl;
    MULHI(h00, al, bl);
    l01 = al * bh;
    MULHI(h01, al, bh);
    l10 = ah * bl;
    MULHI(h10, ah, bl);
    l11 = ah * bh;
    MULHI(h11, ah, bh);
    p1 = h00 + l01;
    c = p1 < l01;
    p1 = p1 + l10;
    c = c + (p1 < l10);
    p2 = h01 + c;
    c2 = p2 < c;
    p2 = p2 + h10;
    c2 = c2 + (p2 < h10);
    p2 = p2 + l11;
    c2 = c2 + (p2 < l11);
    p3 = h11 + c2;
    p2 = p2 | ((p1 | l00) != 0); /* sticky */
    e = ea + eb - 1023;
    if (p3 & 0x80000000u) {
        p2 = (p2 >> 1) | (p3 << 31) | (p2 & 1u);
        p3 = p3 >> 1;
        e = e + 1;
    }
    return roundpack(sign, e, p3, p2);
}
#else
u64 _sharc_dmul(u64 a, u64 b);
#endif


/* ------------------------------------------------------------------ divide */

/* One radix-2^k digit of the division R / B (R < B < 2^53, both as word pairs):
 * q = floor(R * 2^k / B), R = R * 2^k - q * B, Q = Q * 2^k + q. The estimate comes from
 * the float reciprocal `rk` (about 2^(k-52) * 2^52 / B); the exact remainder corrects it.
 * The 64-bit arithmetic wraps: the true remainder stays far inside the signed range. */
#define DIV_DIGIT(k, rk)                                                                   \
    do {                                                                                   \
        int dd_q;                                                                          \
        u32 dd_lo, dd_hi, dd_t;                                                            \
        dd_q = (int)(((float)(i32)rh * 4294967296.0f + (float)rl) * (rk));                 \
        if (dd_q < 0)                                                                      \
            dd_q = 0;                                                                      \
        if (dd_q > (1 << (k)) - 1)                                                         \
            dd_q = (1 << (k)) - 1;                                                         \
        rh = (rh << (k)) | (rl >> (32 - (k)));                                             \
        rl = rl << (k);                                                                    \
        dd_lo = (u32)dd_q * bl;                                                            \
        MULHI(dd_hi, (u32)dd_q, bl);                                                       \
        dd_hi = dd_hi + (u32)dd_q * bh;                                                    \
        dd_t = rl;                                                                         \
        rl = rl - dd_lo;                                                                   \
        rh = rh - dd_hi - (dd_t < dd_lo);                                                  \
        while ((i32)rh < 0) {                                                              \
            dd_q = dd_q - 1;                                                               \
            rl = rl + bl;                                                                  \
            rh = rh + bh + (rl < bl);                                                      \
        }                                                                                  \
        while (rh > bh || (rh == bh && rl >= bl)) {                                        \
            dd_q = dd_q + 1;                                                               \
            rh = rh - bh - (rl < bl);                                                      \
            rl = rl - bl;                                                                  \
        }                                                                                  \
        qh = (qh << (k)) | (ql >> (32 - (k)));                                             \
        ql = (ql << (k)) | (u32)dd_q;                                                      \
    } while (0)

// TRLC-LINKS: REQ-TC-217
u64 _sharc_ddiv(u64 a, u64 b)
{
    w64 x, y;
    u32 ah, al, bh, bl, sign, rh, rl, qh, ql;
    int ea, eb, e, i;
    float d, r;
    x.v = a;
    y.v = b;
    ah = x.w[1];
    al = x.w[0];
    bh = y.w[1];
    bl = y.w[0];
    sign = (ah ^ bh) & SIGN;
    if (ISNAN(ah, al) || ISNAN(bh, bl))
        RET64(NAN_HI, 0);
    if ((ah & EXPM) == EXPM) {
        if ((bh & EXPM) == EXPM)
            RET64(NAN_HI, 0); /* inf / inf */
        RET64(sign | EXPM, 0);
    }
    if ((bh & EXPM) == EXPM)
        RET64(sign, 0);
    if (((bh & 0x7FFFFFFFu) | bl) == 0) {
        if (((ah & 0x7FFFFFFFu) | al) == 0)
            RET64(NAN_HI, 0); /* 0 / 0 */
        RET64(sign | EXPM, 0);
    }
    if (((ah & 0x7FFFFFFFu) | al) == 0)
        RET64(sign, 0);
    UNPACK_NORM(ah, al, ea);
    UNPACK_NORM(bh, bl, eb);
    e = ea - eb + 1023;
    /* A / B in [1, 2): the quotient's leading one is the first digit. */
    if (ah < bh || (ah == bh && al < bl)) {
        ah = (ah << 1) | (al >> 31);
        al = al << 1;
        e = e - 1;
    }
    rl = al - bl;
    rh = ah - bh - (al < bl);
    /* Reciprocal estimate of D = B / 2^52 in [1, 2): linear start (relative error at most
     * 1/17), three Newton-Raphson steps r = r (2 - D r). */
    d = (float)((bh << 11) | (bl >> 21)) * 4.656612873077392578125e-10f; /* 2^-31 */
    r = 1.41176470588235294f - 0.470588235294117647f * d;
    for (i = 0; i < 3; i++)
        r = r * (2.0f - d * r);
    /* Q = floor(A * 2^55 / B): 1 then digits of 19, 18 and 18 bits. */
    qh = 0;
    ql = 1;
    {
        float r19 = r * 1.16415321826934814453125e-10f; /* 2^-33 */
        float r18 = r * 5.820766091346740722656250e-11f; /* 2^-34 */
        DIV_DIGIT(19, r19);
        DIV_DIGIT(18, r18);
        DIV_DIGIT(18, r18);
    }
    /* Q in [2^55, 2^56): leading one to bit 62, the remainder as sticky bit. */
    return roundpack(sign, e, (qh << 7) | (ql >> 25), (ql << 7) | ((rh | rl) != 0));
}

/* ------------------------------------------------------------------ square root */

/* One radix-2^16 digit of the square root of N, consuming the next 32 radicand bits `c`:
 * with T = 2^16 S, the new root is S' = T + q and the remainder
 * X - S'^2 = R * 2^32 + c - q (2T + q). The estimate q = R * 2^15 / S uses `rk` (about
 * 2^15 / S); the exact remainder corrects it: R must end in [0, 2 S']. Arithmetic wraps
 * modulo 2^64; the true remainder stays far inside the signed range.
 * Steps: 2T + q is formed as S * 2^17 + q; R becomes R * 2^32 + c (modulo 2^64) minus
 * q (2T + q); while R < 0: R += 2 S' - 1, S' -= 1; while R > 2 S': R -= 2 S' + 1, S' += 1.
 * (No comments inside the macro body: the trace scanner's C grammar misreads them.) */
#define SQRT_DIGIT(c, rk)                                                                  \
    do {                                                                                   \
        int sd_q;                                                                          \
        u32 sd_th, sd_tl, sd_lo, sd_hi, sd_t;                                              \
        sd_q = (int)(((float)(i32)rh * 4294967296.0f + (float)rl) * (rk));                 \
        if (sd_q < 0)                                                                      \
            sd_q = 0;                                                                      \
        if (sd_q > 0xFFFF)                                                                 \
            sd_q = 0xFFFF;                                                                 \
        sd_th = (sh << 17) | (sl >> 15);                                                   \
        sd_tl = (sl << 17) | (u32)sd_q;                                                    \
        sd_lo = (u32)sd_q * sd_tl;                                                         \
        MULHI(sd_hi, (u32)sd_q, sd_tl);                                                    \
        sd_hi = sd_hi + (u32)sd_q * sd_th;                                                 \
        rh = rl;                                                                           \
        rl = (c);                                                                          \
        sd_t = rl;                                                                         \
        rl = rl - sd_lo;                                                                   \
        rh = rh - sd_hi - (sd_t < sd_lo);                                                  \
        sh = (sh << 16) | (sl >> 16);                                                      \
        sl = (sl << 16) | (u32)sd_q;                                                       \
        while ((i32)rh < 0) {                                                              \
            sd_th = (sh << 1) | (sl >> 31);                                                \
            sd_tl = sl << 1;                                                               \
            sd_t = sd_tl - 1;                                                              \
            sd_th = sd_th - (sd_tl == 0);                                                  \
            rl = rl + sd_t;                                                                \
            rh = rh + sd_th + (rl < sd_t);                                                 \
            sh = sh - (sl == 0);                                                           \
            sl = sl - 1;                                                                   \
        }                                                                                  \
        for (;;) {                                                                         \
            sd_th = (sh << 1) | (sl >> 31);                                                \
            sd_tl = sl << 1;                                                               \
            if (rh < sd_th || (rh == sd_th && rl <= sd_tl))                                \
                break;                                                                     \
            sd_tl = sd_tl + 1;                                                             \
            sd_th = sd_th + (sd_tl == 0);                                                  \
            sd_t = rl;                                                                     \
            rl = rl - sd_tl;                                                               \
            rh = rh - sd_th - (sd_t < sd_tl);                                              \
            sl = sl + 1;                                                                   \
            sh = sh + (sl == 0);                                                           \
        }                                                                                  \
    } while (0)

// TRLC-LINKS: REQ-TC-217
u64 _sharc_dsqrt(u64 a)
{
    w64 x;
    u32 ah, al, rh, rl, sh, sl, s0, sqh, sql, c1;
    int e, i;
    float f, y, rs;
    x.v = a;
    ah = x.w[1];
    al = x.w[0];
    if (ISNAN(ah, al))
        RET64(NAN_HI, 0);
    if (((ah & 0x7FFFFFFFu) | al) == 0)
        return a; /* sqrt(+-0) = +-0 */
    if (ah & SIGN)
        RET64(NAN_HI, 0);
    if ((ah & EXPM) == EXPM)
        return a; /* +inf */
    UNPACK_NORM(ah, al, e);
    /* value = A * 2^(E - 52) with E = e - 1023; make E even. */
    e = e - 1023;
    if (e & 1) {
        ah = (ah << 1) | (al >> 31);
        al = al << 1;
        e = e - 1;
    }
    /* S = floor(sqrt(N)), N = A * 2^58 in [2^110, 2^112), so S in [2^55, 2^56). The top
     * 24 root bits come from N0 = N / 2^64 = A / 2^6 (48 bits). */
    rh = ah >> 6;
    rl = (ah << 26) | (al >> 6);
    c1 = (al & 63u) << 26; /* the next 32 radicand bits; the last 32 are zero */
    /* x = N0 / 2^46 in [1, 4): reciprocal square root, linear start (relative error at
     * most 0.09) and three Newton-Raphson steps y = y (1.5 - 0.5 x y^2). */
    f = ((float)(i32)rh * 4294967296.0f + (float)rl) * 1.42108547152020037174224853515625e-14f;
    y = 1.06f - 0.15f * f;
    for (i = 0; i < 3; i++)
        y = y * (1.5f - 0.5f * f * y * y);
    s0 = (u32)(int)(f * y * 8388608.0f); /* sqrt(x) * 2^23 */
    /* Exact first remainder R0 = N0 - S0^2 and correction of S0. */
    sql = s0 * s0;
    MULHI(sqh, s0, s0);
    {
        u32 t = rl;
        rl = rl - sql;
        rh = rh - sqh - (t < sql);
    }
    sh = 0;
    sl = s0;
    while ((i32)rh < 0) {
        u32 t = (sl << 1) - 1; /* R += 2 S - 1, S -= 1 (S < 2^25 here) */
        rl = rl + t;
        rh = rh + (rl < t);
        sl = sl - 1;
    }
    while (rh != 0 || rl > (sl << 1)) {
        u32 t = (sl << 1) + 1;
        rh = rh - (rl < t);
        rl = rl - t;
        sl = sl + 1;
    }
    rs = y * 1.1920928955078125e-07f * 32768.0f; /* 2^15 / S0 = y * 2^-23 * 2^15 */
    SQRT_DIGIT(c1, rs);
    rs = rs * 1.52587890625e-05f; /* 2^15 / S1, S1 ~ S0 * 2^16 */
    SQRT_DIGIT(0u, rs);
    return roundpack(0, (e >> 1) + 1023, (sh << 7) | (sl >> 25), (sl << 7) | ((rh | rl) != 0));
}

/* ------------------------------------------------------------------ compare, min, max */

// TRLC-LINKS: REQ-TC-217
int _sharc_dcmp(u64 a, u64 b)
{
    w64 x, y;
    u32 ah, al, bh, bl, ma, mb;
    int lt;
    x.v = a;
    y.v = b;
    ah = x.w[1];
    al = x.w[0];
    bh = y.w[1];
    bl = y.w[0];
    ma = ah & 0x7FFFFFFFu;
    mb = bh & 0x7FFFFFFFu;
    if (ma > EXPM || (ma == EXPM && al) || mb > EXPM || (mb == EXPM && bl))
        return 2;
    if ((ma | al | mb | bl) == 0)
        return 0; /* +0 == -0 */
    if ((ah ^ bh) & SIGN)
        return (ah & SIGN) ? -1 : 1;
    if (ah == bh && al == bl)
        return 0;
    lt = ma < mb || (ma == mb && al < bl); /* |a| < |b| */
    if (ah & SIGN)
        lt = !lt;
    return lt ? -1 : 1;
}

/* NaN operands give NaN; otherwise the smaller (larger) value, and b when they compare
 * equal (so min(+0, -0) is -0), as sir::interp defines. */
// TRLC-LINKS: REQ-TC-217
u64 _sharc_dmin(u64 a, u64 b)
{
    w64 x;
    int c = _sharc_dcmp(a, b);
    if (c == 2)
        RET64(NAN_HI, 0);
    return c < 0 ? a : b;
}

// TRLC-LINKS: REQ-TC-217
u64 _sharc_dmax(u64 a, u64 b)
{
    w64 x;
    int c = _sharc_dcmp(a, b);
    if (c == 2)
        RET64(NAN_HI, 0);
    return c == 1 ? a : b;
}

/* ------------------------------------------------------------------ float conversions */

/* binary64 to the SHARC float format (sir::interp f64_to_f40 with the 32-bit boundary):
 * round the 53-bit significand to 24 bits with an unbounded exponent, then overflow gives
 * infinity and a result below the smallest normal gives signed zero (PGR 11-24). */
#ifndef __SHARC_PLUS__ /* native on SHARC+: sharcplus/dp.s */
// TRLC-LINKS: REQ-TC-217
float _sharc_d2f(u64 a)
{
    w64 x;
    fbits r;
    u32 h, l, sign, keep, rem;
    int e;
    x.v = a;
    h = x.w[1];
    l = x.w[0];
    sign = h & SIGN;
    e = (int)((h >> 20) & 0x7FFu);
    if (e == 0x7FF) {
        r.u = ((h & FRACH) | l) ? 0xFFFFFFFFu : (sign | 0x7F800000u);
        return r.f;
    }
    if (e == 0) {
        r.u = sign; /* zero or subnormal: far below the float range */
        return r.f;
    }
    keep = ((h & FRACH) | HIDDEN) << 3 | (l >> 29);
    rem = l & 0x1FFFFFFFu;
    e = e - 1023;
    if (rem > 0x10000000u || (rem == 0x10000000u && (keep & 1u))) {
        keep = keep + 1;
        if (keep >> 24) {
            keep = keep >> 1;
            e = e + 1;
        }
    }
    if (e > 127)
        r.u = sign | 0x7F800000u;
    else if (e < -126)
        r.u = sign;
    else
        r.u = sign | ((u32)(e + 127) << 23) | (keep & 0x7FFFFFu);
    return r.f;
}
#else
float _sharc_d2f(u64 a);
#endif


/* SHARC float to binary64: exact; denormal floats are zero, NaN is canonical. */
#ifndef __SHARC_PLUS__ /* native on SHARC+: sharcplus/dp.s */
// TRLC-LINKS: REQ-TC-217
u64 _sharc_f2d(float f)
{
    w64 x;
    fbits fx;
    u32 sign, e, m;
    fx.f = f;
    sign = fx.u & SIGN;
    e = (fx.u >> 23) & 0xFFu;
    m = fx.u & 0x7FFFFFu;
    if (e == 0)
        RET64(sign, 0);
    if (e == 255)
        RET64(m ? NAN_HI : (sign | EXPM), 0);
    RET64(sign | ((e + 896u) << 20) | (m >> 3), m << 29);
}
#else
u64 _sharc_f2d(float f);
#endif


/* ------------------------------------------------------------------ integer conversions */

/* Truncated magnitude of a finite value with biased exponent e (1023 <= e < 1023 + 64),
 * i.e. floor(|x|), from its words. */
// TRLC-LINKS: REQ-TC-217
static u64 d_intmag(u32 h, u32 l, int e)
{
    w64 x;
    u32 mh = (h & FRACH) | HIDDEN, ml = l;
    int s = 1075 - e; /* right shift of the 53-bit significand */
    if (s > 0) {
        if (s >= 32) {
            ml = mh >> (s - 32);
            mh = 0;
        } else {
            ml = (ml >> s) | (mh << (32 - s));
            mh = mh >> s;
        }
    } else if (s < 0) {
        SHL64(mh, ml, -s);
    }
    RET64(mh, ml);
}

#ifndef __SHARC_PLUS__ /* native on SHARC+: sharcplus/dp.s */
// TRLC-LINKS: REQ-TC-217
int _sharc_d2i(u64 a)
{
    w64 x;
    u32 h, l, m;
    int e;
    x.v = a;
    h = x.w[1];
    l = x.w[0];
    if (ISNAN(h, l))
        return 0;
    e = (int)((h >> 20) & 0x7FFu);
    if (e < 1023)
        return 0;
    if (e >= 1023 + 31)
        return (h & SIGN) ? (i32)0x80000000u : 0x7FFFFFFF;
    /* shift 1075 - e in [22, 52] */
    if (e <= 1043)
        m = ((h & FRACH) | HIDDEN) >> (1043 - e);
    else
        m = (((h & FRACH) | HIDDEN) << (e - 1043)) | (l >> (1075 - e));
    return (h & SIGN) ? (i32)(0u - m) : (i32)m;
}
#else
int _sharc_d2i(u64 a);
#endif


// TRLC-LINKS: REQ-TC-217
unsigned _sharc_d2u(u64 a)
{
    w64 x;
    u32 h, l;
    int e;
    x.v = a;
    h = x.w[1];
    l = x.w[0];
    if (ISNAN(h, l) || (h & SIGN))
        return 0;
    e = (int)((h >> 20) & 0x7FFu);
    if (e < 1023)
        return 0;
    if (e >= 1023 + 32)
        return 0xFFFFFFFFu;
    /* shift 1075 - e in [21, 52] */
    if (e <= 1043)
        return ((h & FRACH) | HIDDEN) >> (1043 - e);
    return (((h & FRACH) | HIDDEN) << (e - 1043)) | (l >> (1075 - e));
}

// TRLC-LINKS: REQ-TC-217
i64 _sharc_d2l(u64 a)
{
    w64 x;
    u32 h, l;
    int e;
    u64 m;
    x.v = a;
    h = x.w[1];
    l = x.w[0];
    if (ISNAN(h, l))
        return 0;
    e = (int)((h >> 20) & 0x7FFu);
    if (e < 1023)
        return 0;
    if (e >= 1023 + 63)
        return (i64)((h & SIGN) ? 0x8000000000000000ull : 0x7FFFFFFFFFFFFFFFull);
    m = d_intmag(h, l, e);
    return (i64)((h & SIGN) ? 0 - m : m);
}

// TRLC-LINKS: REQ-TC-217
u64 _sharc_d2ul(u64 a)
{
    w64 x;
    u32 h, l;
    int e;
    x.v = a;
    h = x.w[1];
    l = x.w[0];
    if (ISNAN(h, l) || (h & SIGN))
        return 0;
    e = (int)((h >> 20) & 0x7FFu);
    if (e < 1023)
        return 0;
    if (e >= 1023 + 64)
        return 0xFFFFFFFFFFFFFFFFull;
    return d_intmag(h, l, e);
}

/* Exact: |v| < 2^32 fits the 53-bit significand. */
// TRLC-LINKS: REQ-TC-217
static u64 u32_to_d(u32 sign, u32 m)
{
    w64 x;
    int n;
    if (m == 0)
        RET64(sign, 0);
    n = clz32(m);
    m = m << n; /* leading one at bit 31, dropped below */
    RET64(sign | ((u32)(1054 - n) << 20) | ((m >> 11) & FRACH), m << 21);
}

#ifndef __SHARC_PLUS__ /* native on SHARC+: sharcplus/dp.s */
// TRLC-LINKS: REQ-TC-217
u64 _sharc_i2d(int v)
{
    if (v < 0)
        return u32_to_d(SIGN, 0u - (u32)v);
    return u32_to_d(0, (u32)v);
}
#else
u64 _sharc_i2d(int v);
#endif


// TRLC-LINKS: REQ-TC-217
u64 _sharc_u2d(unsigned v)
{
    return u32_to_d(0, v);
}

/* 64-bit magnitude to binary64, rounded to nearest even. */
// TRLC-LINKS: REQ-TC-217
static u64 u64_to_d(u32 sign, u32 h, u32 l)
{
    int n;
    if (h == 0)
        return u32_to_d(sign, l);
    n = clz32(h);
    if (n == 0) {
        l = (l >> 1) | (h << 31) | (l & 1u);
        h = h >> 1;
        return roundpack(sign, 1086, h, l);
    }
    if (n > 1)
        SHL64(h, l, n - 1);
    return roundpack(sign, 1086 - n, h, l);
}

// TRLC-LINKS: REQ-TC-217
u64 _sharc_l2d(i64 v)
{
    w64 x;
    x.v = (u64)v;
    if (x.w[1] & SIGN) {
        x.v = 0 - x.v;
        return u64_to_d(SIGN, x.w[1], x.w[0]);
    }
    return u64_to_d(0, x.w[1], x.w[0]);
}

// TRLC-LINKS: REQ-TC-217
u64 _sharc_ul2d(u64 v)
{
    w64 x;
    x.v = v;
    return u64_to_d(0, x.w[1], x.w[0]);
}

/* ------------------------------------------------------------------ fract conversions */

/* Scales a nonzero binary64 by 2^k without leaving the normal range (k small). */
// TRLC-LINKS: REQ-TC-217
static u64 d_scale(u64 v, int k)
{
    w64 x;
    x.v = v;
    if (x.w[1] & 0x7FFFFFFFu)
        x.w[1] = x.w[1] + ((u32)k << 20);
    return x.v;
}

/* 1.31 fract to binary64: exact (FLOAT Rx BY -31 is exact at the 40-bit boundary). */
// TRLC-LINKS: REQ-TC-217
u64 _sharc_q2d(_Fract q)
{
    union {
        _Fract q;
        i32 i;
    } b;
    b.q = q;
    return d_scale(_sharc_i2d(b.i), -31);
}

/* 0.32 fract to binary64 as sir::interp::convert defines it: the value goes through the
 * interpreter's integer-to-40-bit-float step, which keeps the top 30 bits of a 32-bit
 * value and a sticky bit (exact below 2^31), then scales by 2^-32. */
// TRLC-LINKS: REQ-TC-217
u64 _sharc_uq2d(unsigned _Fract q)
{
    union {
        unsigned _Fract q;
        u32 u;
    } b;
    u32 w;
    b.q = q;
    w = b.u;
    return d_scale(_sharc_u2d(w), -32);
}

/* binary64 to the 40-bit float format (sir::interp f64_to_f40, 40-bit boundary): the
 * significand rounded to 32 bits (leading one at bit 31) and the unbiased exponent.
 * Returns 0 for zero (including flushed results), 1 for a number, 2 for infinity, 3 for
 * NaN. */
// TRLC-LINKS: REQ-TC-217
static int d_to_f40(u32 h, u32 l, u32 *keep, int *ub)
{
    u32 k, rem;
    int e = (int)((h >> 20) & 0x7FFu);
    if (e == 0x7FF)
        return ((h & FRACH) | l) ? 3 : 2;
    if (e == 0)
        return 0;
    k = (((h & FRACH) | HIDDEN) << 11) | (l >> 21);
    rem = l & 0x1FFFFFu;
    e = e - 1023;
    if (rem > 0x100000u || (rem == 0x100000u && (k & 1u))) {
        k = k + 1;
        if (k == 0) {
            k = 0x80000000u;
            e = e + 1;
        }
    }
    if (e > 127)
        return 2;
    if (e < -126)
        return 0;
    *keep = k;
    *ub = e;
    return 1;
}

/* binary64 to 1.31 fract: to the 40-bit float format, then FIX BY 31 with round to
 * nearest and ALUSAT set (PGR 11-36): |x| >= 1 saturates, NaN gives all ones. */
// TRLC-LINKS: REQ-TC-217
_Fract _sharc_d2q(u64 a)
{
    w64 x;
    union {
        _Fract q;
        u32 u;
    } b;
    u32 h, keep = 0, mag, sign;
    int ub = 0, kind, sh;
    x.v = a;
    h = x.w[1];
    sign = h & SIGN;
    kind = d_to_f40(h, x.w[0], &keep, &ub);
    if (kind == 3) {
        b.u = 0xFFFFFFFFu;
        return b.q;
    }
    if (kind == 2 || (kind == 1 && ub >= 0)) {
        b.u = sign ? 0x80000000u : 0x7FFFFFFFu;
        return b.q;
    }
    mag = 0;
    if (kind == 1) {
        sh = -ub; /* 1 .. 126 */
        if (sh < 32) {
            u32 ip = keep >> sh;
            u32 rem = keep & ((1u << sh) - 1u);
            u32 half = 1u << (sh - 1);
            mag = ip + (rem > half || (rem == half && (ip & 1u)));
        } else if (sh == 32) {
            mag = keep > 0x80000000u;
        }
    }
    if (sign)
        b.u = 0u - mag;
    else
        b.u = mag > 0x7FFFFFFFu ? 0x7FFFFFFFu : mag;
    return b.q;
}

/* binary64 to 0.32 fract: to the 40-bit float format, clamp to [0, 1 - 2^-24], scale by
 * 2^32 and truncate (sir::interp::convert); NaN gives all ones. */
// TRLC-LINKS: REQ-TC-217
unsigned _Fract _sharc_d2uq(u64 a)
{
    w64 x;
    union {
        unsigned _Fract q;
        u32 u;
    } b;
    u32 h, keep = 0;
    int ub = 0, kind, sh;
    x.v = a;
    h = x.w[1];
    kind = d_to_f40(h, x.w[0], &keep, &ub);
    if (kind == 3)
        b.u = 0xFFFFFFFFu;
    else if (kind == 0 || (h & SIGN))
        b.u = 0;
    else if (kind == 2 || ub >= 0 || (ub == -1 && keep >= 0xFFFFFF00u))
        b.u = 0xFFFFFF00u; /* (1 - 2^-24) * 2^32 */
    else {
        sh = -ub - 1; /* keep * 2^(ub + 1) */
        b.u = sh >= 32 ? 0 : keep >> sh;
    }
    return b.q;
}
