// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The 40-bit (-fdouble=40) fmod, remainder and remquo (C11 7.12.10), as __sharc_<name>40.
 * Exact. The 32-bit significands are divided by shift and subtract (binary long division, one
 * quotient bit per step, the partial remainder kept below 2^32 with its 33rd bit as a flag);
 * remainder and remquo then round the quotient to nearest, ties to even, from the remainder
 * and the quotient's last bit. A result below 2^-126 is flushed to a zero of its sign. */
#include "f40_core.h"

/* x - n y for n the quotient x/y rounded toward zero (near 0) or to nearest, ties to even
 * (near 1); *q gets the low 31 bits of |n| with the sign of x/y */
// TRLC-LINKS: REQ-TC-1501
static __f40 libm40_rem(__f40 x, __f40 y, int near, int *q)
{
    lm40_bits v;
    v.f = x;
    unsigned hx = v.w[LM40_HI], lx = v.w[LM40_LO] >> 24;
    v.f = y;
    unsigned hy = v.w[LM40_HI], ly = v.w[LM40_LO] >> 24;
    unsigned sx = hx & 0x80000000u;
    int neg = (int)((hx ^ hy) >> 31);
    int ex = (int)((hx >> 23) & 0xffu), ey = (int)((hy >> 23) & 0xffu);
    *q = 0;
    if (ex == 0xff || ey == 0 || (ey == 0xff && ((hy & 0x007fffffu) | ly) != 0))
        return LM40_NAN; /* x infinite or NaN, y zero or NaN: NaN */
    if (ex == 0)
        return lm40_make(sx, 0); /* x zero (or flushed) */
    if (ey == 0xff)
        return x; /* y infinite */
    unsigned mx = ((hx & 0x007fffffu) << 8 | lx) | 0x80000000u;
    unsigned my = ((hy & 0x007fffffu) << 8 | ly) | 0x80000000u;
    if (ex < ey) {
        if (!near || ex < ey - 1 || mx <= my)
            return x; /* |x| < |y|/2, or (near 0) |x| < |y|; |x| = |y|/2 has the even quotient 0 */
        /* |y|/2 < |x| < |y|: quotient 1, remainder -(|y| - |x|) for x > 0 (exact, Sterbenz) */
        *q = neg ? -1 : 1;
        __f40 d = __builtin_fabsf40(y) - __builtin_fabsf40(x);
        return sx ? d : -d;
    }
    unsigned n = 0, bit, carry = 0;
    int k = ex - ey;
    for (;;) {
        bit = carry | (mx >= my);
        if (bit)
            mx -= my; /* with the carry set the true value 2^32 + mx exceeds my: same bits */
        n = (n << 1) | bit;
        if (k == 0)
            break;
        k--;
        carry = mx >> 31;
        mx <<= 1;
    }
    unsigned sr = sx;
    if (near && (mx > my - mx || (mx == my - mx && (n & 1u) != 0))) {
        mx = my - mx;
        n++;
        sr ^= 0x80000000u;
    }
    n &= 0x7fffffffu;
    *q = neg ? -(int)n : (int)n;
    if (mx == 0)
        return lm40_make(sx, 0);
    int e = ey;
    while ((mx & 0x80000000u) == 0) {
        mx <<= 1;
        e--;
    }
    if (e <= 0)
        return lm40_make(sr, 0); /* below 2^-126: flushed */
    return lm40_make(sr | ((unsigned)e << 23) | ((mx >> 8) & 0x007fffffu), mx);
}

// TRLC-LINKS: REQ-TC-1501
__f40 __sharc_fmod40(__f40 x, __f40 y)
{
    int q;
    return libm40_rem(x, y, 0, &q);
}

// TRLC-LINKS: REQ-TC-1501
__f40 __sharc_remainder40(__f40 x, __f40 y)
{
    int q;
    return libm40_rem(x, y, 1, &q);
}

// TRLC-LINKS: REQ-TC-1501
__f40 __sharc_remquo40(__f40 x, __f40 y, int *quo)
{
    return libm40_rem(x, y, 1, quo);
}
