// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* Internal helpers of the 40-bit libm (the __sharc_<name>40 functions, docs/libm.md; not
 * installed: the driver splices this text in place of the `#include "f40_core.h"` line).
 *
 * The sources use only __f40 + - * (each rounds once to 32 significant bits, round to
 * nearest even, RND32 clear), the correctly rounded / and square root, comparisons,
 * conversions that are exact (int and float to __f40) or applied to values in range
 * (__f40 to int, __f40 to float), integer operations and the three word accessors below.
 * The host tests build the same C over a bit-exact model of those operations
 * (LIBM_F40_HOST: the model's 40-bit type stands for __f40 and it supplies the accessors),
 * so the host computes the SHARC's bits.
 *
 * Exact building blocks (no FMA on the SHARC): Fast2Sum and the splitting product of
 * T. J. Dekker, "A floating-point technique for extending the available precision",
 * Numerische Mathematik 18, 1971; TwoSum of D. E. Knuth, TAOCP vol. 2, 4.2.2. They hold in any
 * binary format under round to nearest as long as no intermediate falls below 2^-126 (the
 * format flushes there), which the callers ensure by working on scaled values. */
#ifndef SHARC_LIBM_F40_CORE_H
#define SHARC_LIBM_F40_CORE_H

#ifndef LIBM_F40_HOST
/* __f40 in memory (docs/abi.md): word LM40_LO = register bits 7-0 (the low 8 fraction bits)
 * in its bits 31-24, word LM40_HI = bits 39-8 (sign, 8-bit exponent, the top 23 fraction
 * bits: an IEEE single). */
#define LM40_LO 0
#define LM40_HI 1
typedef union {
    __f40 f;
    unsigned w[2];
} lm40_bits;

/* bits 39-8 of x */
// TRLC-LINKS: REQ-TC-1480
static inline unsigned lm40_hi(__f40 x)
{
    lm40_bits v;
    v.f = x;
    return v.w[LM40_HI];
}

/* bits 7-0 of x */
// TRLC-LINKS: REQ-TC-1480
static inline unsigned lm40_lo(__f40 x)
{
    lm40_bits v;
    v.f = x;
    return v.w[LM40_LO] >> 24;
}

/* the value with bits 39-8 = hi and bits 7-0 = lo */
// TRLC-LINKS: REQ-TC-1480
static inline __f40 lm40_make(unsigned hi, unsigned lo)
{
    lm40_bits v;
    v.w[LM40_HI] = hi;
    v.w[LM40_LO] = lo << 24;
    return v.f;
}
#endif

#define LM40_INF lm40_make(0x7F800000u, 0u)
#define LM40_NAN lm40_make(0xFFFFFFFFu, 0xFFu)

/* 2^n for -126 <= n <= 127 */
// TRLC-LINKS: REQ-TC-1480
static inline __f40 lm40_pow2(int n)
{
    return lm40_make((unsigned)(n + 127) << 23, 0u);
}

/* t 2^m for -252 <= m <= 254: exact while the result is normal, a zero below 2^-126,
 * infinity above the largest finite value (two multiplications by powers of two: the
 * first is exact for the callers' t in [1/2, 4), the second rounds only by flushing or
 * overflowing). */
// TRLC-LINKS: REQ-TC-1480
static inline __f40 lm40_scale(__f40 t, int m)
{
    int m1 = m >> 1;
    return t * lm40_pow2(m1) * lm40_pow2(m - m1);
}

/* x with its significand cut to the top 16 bits (toward zero): x = lm40_top16(x) + rest,
 * both with at most 16 significant bits, so their products with 16-bit values are exact. */
// TRLC-LINKS: REQ-TC-1480
static inline __f40 lm40_top16(__f40 x)
{
    return lm40_make(lm40_hi(x) & 0xFFFFFF00u, 0u);
}

/* a + b = *hi + *lo exactly, for |a| >= |b| or a == 0 (Fast2Sum) */
// TRLC-LINKS: REQ-TC-1480
static inline void lm40_fast2sum(__f40 a, __f40 b, __f40 *hi, __f40 *lo)
{
    __f40 s = a + b;
    *lo = b - (s - a);
    *hi = s;
}

/* a + b = *hi + *lo exactly (TwoSum) */
// TRLC-LINKS: REQ-TC-1480
static inline void lm40_two_sum(__f40 a, __f40 b, __f40 *hi, __f40 *lo)
{
    __f40 s = a + b;
    __f40 bb = s - a;
    *lo = (a - (s - bb)) + (b - bb);
    *hi = s;
}

/* a b = *hi + *lo exactly, *hi the rounded product (Dekker's product on 16-bit halves) */
// TRLC-LINKS: REQ-TC-1480
static inline void lm40_two_prod(__f40 a, __f40 b, __f40 *hi, __f40 *lo)
{
    __f40 ah = lm40_top16(a), al = a - ah;
    __f40 bh = lm40_top16(b), bl = b - bh;
    __f40 p = a * b;
    *lo = (((ah * bh - p) + ah * bl) + al * bh) + al * bl;
    *hi = p;
}

#endif
