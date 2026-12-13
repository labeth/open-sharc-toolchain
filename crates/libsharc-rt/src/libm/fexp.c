// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* frexpf, ldexpf, scalbnf, logbf, ilogbf (C11 7.12.6). Exact. Without subnormals
 * (PGR 11-6) every nonzero finite float is m * 2^e with the 24-bit significand m; a result
 * below 2^-126 is flushed to a zero of its sign. */
#include "libm.h"

// TRLC-LINKS: REQ-TC-062
float frexpf(float x, int *e)
{
    unsigned u = libm_asuint(x);
    unsigned be = (u >> 23) & 0xff;
    if (be == 0) {
        *e = 0;
        return libm_asfloat(u & 0x80000000u);
    }
    if (be == 0xff) {
        *e = 0;
        return x;
    }
    *e = (int)be - 126;
    return libm_asfloat((u & 0x807fffffu) | 0x3f000000u);
}

/* x * 2^n by at most three exact multiplications by powers of two (each intermediate stays
 * normal while the result is normal, so no rounding happens; a result out of range
 * overflows to infinity or flushes to zero). */
// TRLC-LINKS: REQ-TC-062
float scalbnf(float x, int n)
{
#ifdef __SHARC__
    return __builtin_scalbnf(x, n); /* SCALB (PGR 11-34) clamps any n */
#else
    float y = x;
    if (n > 127) {
        y *= 1.7014118e38f; /* 2^127 */
        n -= 127;
        if (n > 127) {
            y *= 1.7014118e38f;
            n -= 127;
            if (n > 127)
                n = 127;
        }
    } else if (n < -126) {
        y *= 1.9721523e-31f; /* 2^-102 */
        n += 102;
        if (n < -126) {
            y *= 1.9721523e-31f;
            n += 102;
            if (n < -126)
                n = -126;
        }
    }
    return y * libm_asfloat((unsigned)(n + 127) << 23);
#endif
}

// TRLC-LINKS: REQ-TC-062
float ldexpf(float x, int n)
{
    return scalbnf(x, n);
}

// TRLC-LINKS: REQ-TC-062
float logbf(float x)
{
    unsigned a = libm_asuint(x) & 0x7fffffffu;
    if (a < 0x00800000u)
        return -1.0f / 0.0f; /* zero (or a flushed subnormal): -infinity */
    if (a >= 0x7f800000u)
        return libm_asfloat(a); /* +infinity, or NaN */
    return (float)((int)(a >> 23) - 127);
}

// TRLC-LINKS: REQ-TC-062
int ilogbf(float x)
{
    unsigned a = libm_asuint(x) & 0x7fffffffu;
    if (a < 0x00800000u || a > 0x7f800000u)
        return -2147483647 - 1; /* FP_ILOGB0, FP_ILOGBNAN */
    if (a == 0x7f800000u)
        return 2147483647;
    return (int)(a >> 23) - 127;
}
