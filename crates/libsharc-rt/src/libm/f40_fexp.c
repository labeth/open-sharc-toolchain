// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The 40-bit (-fdouble=40) frexp, ldexp, scalbn, scalbln, logb and ilogb (C11 7.12.6), as
 * __sharc_<name>40. Exact. Without subnormals (PGR 11-6) every nonzero finite value is
 * m 2^e with a 32-bit significand m; a result below 2^-126 is flushed to a zero of its sign
 * and one above the largest finite value is an infinity. */
#include "f40_core.h"

// TRLC-LINKS: REQ-TC-1500
__f40 __sharc_frexp40(__f40 x, int *e)
{
    lm40_bits v;
    v.f = x;
    unsigned be = (v.w[LM40_HI] >> 23) & 0xffu;
    if (be == 0) {
        *e = 0;
        return lm40_make(v.w[LM40_HI] & 0x80000000u, 0);
    }
    if (be == 0xffu) {
        *e = 0;
        return x;
    }
    *e = (int)be - 126;
    v.w[LM40_HI] = (v.w[LM40_HI] & 0x807fffffu) | 0x3f000000u;
    return v.f;
}

/* x 2^n by at most three multiplications by powers of two. Each is exact while the result is
 * normal (the significand does not change), and an intermediate leaves the normal range only
 * when the result does, in the same direction: so the result is exact, or flushed to zero, or
 * infinite. */
// TRLC-LINKS: REQ-TC-1500
__f40 __sharc_scalbn40(__f40 x, int n)
{
    __f40 y = x;
    if (n > 127) {
        y = y * 0x1p127w;
        n -= 127;
        if (n > 127) {
            y = y * 0x1p127w;
            n -= 127;
            if (n > 127)
                n = 127;
        }
    } else if (n < -126) {
        y = y * 0x1p-102w;
        n += 102;
        if (n < -126) {
            y = y * 0x1p-102w;
            n += 102;
            if (n < -126)
                n = -126;
        }
    }
    return y * lm40_pow2(n);
}

// TRLC-LINKS: REQ-TC-1500
__f40 __sharc_scalbln40(__f40 x, long n)
{
    return __sharc_scalbn40(x, (int)n); /* long is int on the target */
}

// TRLC-LINKS: REQ-TC-1500
__f40 __sharc_ldexp40(__f40 x, int n)
{
    return __sharc_scalbn40(x, n);
}

// TRLC-LINKS: REQ-TC-1500
__f40 __sharc_logb40(__f40 x)
{
    unsigned h = lm40_hi(x);
    unsigned be = (h >> 23) & 0xffu;
    if (be == 0)
        return lm40_make(0xff800000u, 0); /* zero (or a flushed subnormal): -infinity */
    if (be == 0xffu)
        return __builtin_fabsf40(x); /* +infinity, or NaN */
    return (__f40)((int)be - 127);
}

// TRLC-LINKS: REQ-TC-1500
int __sharc_ilogb40(__f40 x)
{
    unsigned h = lm40_hi(x);
    unsigned be = (h >> 23) & 0xffu;
    if (be == 0 || x != x)
        return -2147483647 - 1; /* FP_ILOGB0, FP_ILOGBNAN */
    if (be == 0xffu)
        return 2147483647;
    return (int)be - 127;
}
