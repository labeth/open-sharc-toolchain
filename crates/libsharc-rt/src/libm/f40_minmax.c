// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The 40-bit (-fdouble=40) fabs, copysign, fmin, fmax, fdim and nextafter (C11 7.12.7.2,
 * 7.12.11, 7.12.12), as __sharc_<name>40. Exact except fdim, whose one subtraction rounds
 * correctly. As the float functions: a NaN argument of fmin and fmax is missing data (the other
 * argument is returned), -0 is below +0, and nextafter steps over the values of a
 * flush-to-zero format (the neighbours of zero are +-2^-126). */
#include "f40_core.h"

/* <math.h> makes fabs inline (the same ABS instruction); this is its address */
// TRLC-LINKS: REQ-TC-1502
__f40 __sharc_fabs40(__f40 x)
{
    return __builtin_fabsf40(x);
}

// TRLC-LINKS: REQ-TC-1502
__f40 __sharc_copysign40(__f40 x, __f40 y)
{
    lm40_bits v;
    v.f = x;
    v.w[LM40_HI] = (v.w[LM40_HI] & 0x7fffffffu) | (lm40_hi(y) & 0x80000000u);
    return v.f;
}

// TRLC-LINKS: REQ-TC-1502
__f40 __sharc_fmin40(__f40 x, __f40 y)
{
    if (x != x)
        return y;
    if (y != y)
        return x;
    if (x == y) /* equal values differ at most in the sign of zero: -0 below +0 */
        return (lm40_hi(x) >> 31) ? x : y;
    return x < y ? x : y;
}

// TRLC-LINKS: REQ-TC-1502
__f40 __sharc_fmax40(__f40 x, __f40 y)
{
    if (x != x)
        return y;
    if (y != y)
        return x;
    if (x == y)
        return (lm40_hi(x) >> 31) ? y : x;
    return x > y ? x : y;
}

// TRLC-LINKS: REQ-TC-1502
__f40 __sharc_fdim40(__f40 x, __f40 y)
{
    if (x != x || y != y)
        return x + y;
    return x > y ? x - y : 0.0w;
}

/* The encoding of a finite value read as a 40-bit sign-magnitude integer (h the upper 32
 * bits, l the low byte) steps to the neighbouring value by one; a step out of the normal range
 * gives a zero of the starting sign, a step past the largest finite value an infinity. */
// TRLC-LINKS: REQ-TC-1502
__f40 __sharc_nextafter40(__f40 x, __f40 y)
{
    lm40_bits v;
    v.f = x;
    unsigned h = v.w[LM40_HI], l = v.w[LM40_LO] >> 24;
    unsigned hy = lm40_hi(y);
    if ((h & 0x7f800000u) == 0) {
        h &= 0x80000000u;
        l = 0;
        x = lm40_make(h, 0);
    }
    if ((hy & 0x7f800000u) == 0)
        y = lm40_make(hy & 0x80000000u, 0);
    if (x != x || y != y)
        return x + y;
    if (x == y)
        return y;
    if ((h & 0x7fffffffu) == 0)
        return lm40_make((hy & 0x80000000u) | 0x00800000u, 0);
    if ((x < y) == ((h >> 31) == 0)) {
        if (l == 0xffu) {
            l = 0;
            h++;
        } else {
            l++;
        }
    } else {
        if (l == 0) {
            l = 0xffu;
            h--;
        } else {
            l--;
        }
    }
    if ((h & 0x7f800000u) == 0)
        return lm40_make(h & 0x80000000u, 0);
    return lm40_make(h, l);
}
