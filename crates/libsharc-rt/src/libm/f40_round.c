// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The 40-bit (-fdouble=40) trunc, floor, ceil, round, rint, nearbyint, lrint, lround and modf
 * (C11 7.12.9, 7.12.6.12), as __sharc_<name>40. Exact. For |x| < 2^31 the sum |x| + 2^31 has
 * no fraction bits left (the 40-bit format has a 32-bit significand), so the add rounds |x| to
 * an integer, ties to even, and subtracting 2^31 again is exact; the other functions step
 * that integer by one where it went the wrong way. |x| >= 2^31, infinities and NaNs are
 * integral already and come back as they are. A subnormal encoding reads as a zero of its sign
 * (PGR 11-6), and a zero result keeps the sign of x. */
#include "f40_core.h"

#define LIBM40_TWO31 0x1p31w

/* rint(|x|) for |x| < 2^31 */
// TRLC-LINKS: REQ-TC-1500
static inline __f40 libm40_rint_abs(__f40 a)
{
    return (a + LIBM40_TWO31) - LIBM40_TWO31;
}

/* x is integral already (|x| >= 2^31, infinite or NaN) when its biased exponent is at least
 * 127 + 31 */
#define LIBM40_INTEGRAL(h) (((h) & 0x7fffffffu) >= 0x4f000000u)
#define LIBM40_ZEROISH(h) (((h) & 0x7f800000u) == 0u)

// TRLC-LINKS: REQ-TC-1500
__f40 __sharc_rint40(__f40 x)
{
    unsigned h = lm40_hi(x);
    if (LIBM40_INTEGRAL(h))
        return x;
    if (LIBM40_ZEROISH(h))
        return lm40_make(h & 0x80000000u, 0);
    __f40 r = libm40_rint_abs(__builtin_fabsf40(x));
    return (h >> 31) ? -r : r;
}

// TRLC-LINKS: REQ-TC-1500
__f40 __sharc_nearbyint40(__f40 x)
{
    return __sharc_rint40(x);
}

// TRLC-LINKS: REQ-TC-1500
__f40 __sharc_trunc40(__f40 x)
{
    unsigned h = lm40_hi(x);
    if (LIBM40_INTEGRAL(h))
        return x;
    if (LIBM40_ZEROISH(h))
        return lm40_make(h & 0x80000000u, 0);
    __f40 a = __builtin_fabsf40(x);
    __f40 r = libm40_rint_abs(a);
    if (r > a)
        r = r - 1.0w;
    return (h >> 31) ? -r : r;
}

// TRLC-LINKS: REQ-TC-1500
__f40 __sharc_floor40(__f40 x)
{
    unsigned h = lm40_hi(x);
    if (LIBM40_INTEGRAL(h))
        return x;
    if (LIBM40_ZEROISH(h))
        return lm40_make(h & 0x80000000u, 0);
    __f40 a = __builtin_fabsf40(x);
    __f40 r = libm40_rint_abs(a);
    if (h >> 31) {
        if (r < a)
            r = r + 1.0w; /* floor(-a) = -ceil(a) */
        return -r;
    }
    if (r > a)
        r = r - 1.0w;
    return r;
}

// TRLC-LINKS: REQ-TC-1500
__f40 __sharc_ceil40(__f40 x)
{
    unsigned h = lm40_hi(x);
    if (LIBM40_INTEGRAL(h))
        return x;
    if (LIBM40_ZEROISH(h))
        return lm40_make(h & 0x80000000u, 0);
    __f40 a = __builtin_fabsf40(x);
    __f40 r = libm40_rint_abs(a);
    if (h >> 31) {
        if (r > a)
            r = r - 1.0w; /* ceil(-a) = -floor(a), -0 for -1 < x < 0 */
        return -r;
    }
    if (r < a)
        r = r + 1.0w;
    return r;
}

/* Halfway cases away from zero: rint went down exactly when a - rint(a) is 1/2 (exact: the
 * two are within 1/2 of each other, so either rint(a) is 0 or Sterbenz's lemma applies). */
// TRLC-LINKS: REQ-TC-1500
__f40 __sharc_round40(__f40 x)
{
    unsigned h = lm40_hi(x);
    if (LIBM40_INTEGRAL(h))
        return x;
    if (LIBM40_ZEROISH(h))
        return lm40_make(h & 0x80000000u, 0);
    __f40 a = __builtin_fabsf40(x);
    __f40 r = libm40_rint_abs(a);
    if (a - r == 0.5w)
        r = r + 1.0w;
    return (h >> 31) ? -r : r;
}

/* long is 32 bits on the target: results outside its range saturate, NaN gives LONG_MAX
 * (as lrintf and lroundf) */
// TRLC-LINKS: REQ-TC-1500
static long libm40_to_long(__f40 r)
{
    if (!(r < 0x1p31w))
        return 2147483647;
    if (r < -0x1p31w)
        return -2147483647 - 1;
    return (long)r;
}

// TRLC-LINKS: REQ-TC-1500
long __sharc_lrint40(__f40 x)
{
    return libm40_to_long(__sharc_rint40(x));
}

// TRLC-LINKS: REQ-TC-1500
long __sharc_lround40(__f40 x)
{
    return libm40_to_long(__sharc_round40(x));
}

/* x - trunc(x) is exact (same binade, or the integral part is zero); the fraction has the
 * sign of x, also when it is zero; an infinity has fraction +-0, a NaN gives NaN for both */
// TRLC-LINKS: REQ-TC-1500
__f40 __sharc_modf40(__f40 x, __f40 *ip)
{
    unsigned h = lm40_hi(x);
    __f40 i = __sharc_trunc40(x);
    *ip = i;
    if (x != x)
        return x;
    if (LIBM40_INTEGRAL(h) || LIBM40_ZEROISH(h))
        return lm40_make(h & 0x80000000u, 0);
    __f40 f = __builtin_fabsf40(x - i);
    return (h >> 31) ? -f : f;
}
