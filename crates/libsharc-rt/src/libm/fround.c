// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* truncf, floorf, ceilf, roundf, rintf, nearbyintf, lrintf, lroundf, modff (C11 7.12.9,
 * 7.12.6.12). Exact. Integer operations on the encoding: for 0 <= e < 23 (e the unbiased
 * exponent) the fraction bits below 2^0 are the low 23 - e bits. A subnormal encoding is
 * read as a zero of its sign (the hardware flushes such operands, PGR 11-6). */
#include "libm.h"

// TRLC-LINKS: REQ-TC-062
float truncf(float x)
{
    unsigned u = libm_asuint(x);
    int e = (int)((u >> 23) & 0xff) - 127;
    if (e >= 23)
        return x; /* integral, infinite or NaN */
    if (e < 0)
        return libm_asfloat(u & 0x80000000u);
    return libm_asfloat(u & ~(0x007fffffu >> e));
}

// TRLC-LINKS: REQ-TC-062
float floorf(float x)
{
    unsigned u = libm_asuint(x);
    int e = (int)((u >> 23) & 0xff) - 127;
    if (e >= 23)
        return x;
    if (e < 0) {
        if ((u & 0x7f800000u) == 0 || (u >> 31) == 0)
            return libm_asfloat(u & 0x80000000u);
        return -1.0f;
    }
    unsigned m = 0x007fffffu >> e;
    if ((u & m) == 0)
        return x;
    if (u >> 31)
        u += m; /* away from zero: the carry rounds the magnitude up */
    return libm_asfloat(u & ~m);
}

// TRLC-LINKS: REQ-TC-062
float ceilf(float x)
{
    unsigned u = libm_asuint(x);
    int e = (int)((u >> 23) & 0xff) - 127;
    if (e >= 23)
        return x;
    if (e < 0) {
        if ((u & 0x7f800000u) == 0 || (u >> 31) != 0)
            return libm_asfloat(u & 0x80000000u);
        return 1.0f;
    }
    unsigned m = 0x007fffffu >> e;
    if ((u & m) == 0)
        return x;
    if ((u >> 31) == 0)
        u += m;
    return libm_asfloat(u & ~m);
}

// TRLC-LINKS: REQ-TC-062
float roundf(float x)
{
    unsigned u = libm_asuint(x);
    int e = (int)((u >> 23) & 0xff) - 127;
    if (e >= 23)
        return x;
    if (e < 0) {
        if (e == -1)
            return libm_asfloat((u & 0x80000000u) | 0x3f800000u); /* 0.5 <= |x| < 1 */
        return libm_asfloat(u & 0x80000000u);
    }
    unsigned m = 0x007fffffu >> e;
    if ((u & m) == 0)
        return x;
    u += 0x00400000u >> e; /* half a unit: halfway cases away from zero */
    return libm_asfloat(u & ~m);
}

/* Round to nearest, ties to even (the only rounding mode, PGR 11-6): for |x| < 2^23 the
 * sum |x| + 2^23 has no fraction bits left, so the add rounds |x| to an integer. */
// TRLC-LINKS: REQ-TC-062
float rintf(float x)
{
    unsigned u = libm_asuint(x);
    unsigned a = u & 0x7fffffffu;
    if (a >= 0x4b000000u)
        return x; /* |x| >= 2^23, infinite or NaN */
    if (a < 0x00800000u)
        return libm_asfloat(u & 0x80000000u);
    float r = (libm_asfloat(a) + 8388608.0f) - 8388608.0f;
    return libm_asfloat(libm_asuint(r) | (u & 0x80000000u));
}

// TRLC-LINKS: REQ-TC-062
float nearbyintf(float x)
{
    return rintf(x);
}

/* long is 32 bits on the target; results outside the int range saturate (NaN gives the
 * maximum), computed in int so a 64-bit host long gives the same values. */
// TRLC-LINKS: REQ-TC-062
static long libm_to_long(float r)
{
    if (!(r < 2147483648.0f))
        return 2147483647;
    if (r < -2147483648.0f)
        return -2147483647 - 1;
    return (int)r;
}

// TRLC-LINKS: REQ-TC-062
long lrintf(float x)
{
    return libm_to_long(rintf(x));
}

// TRLC-LINKS: REQ-TC-062
long lroundf(float x)
{
    return libm_to_long(roundf(x));
}

// TRLC-LINKS: REQ-TC-062
float modff(float x, float *ip)
{
    unsigned u = libm_asuint(x);
    float i = truncf(x);
    *ip = i;
    if ((u & 0x7fffffffu) > 0x7f800000u)
        return x; /* NaN */
    if ((u & 0x7fffffffu) == 0x7f800000u)
        return libm_asfloat(u & 0x80000000u);
    /* exact (same binade or the integer part is zero); the sign of x also for zero */
    return libm_asfloat(libm_asuint(x - i) | (u & 0x80000000u));
}
