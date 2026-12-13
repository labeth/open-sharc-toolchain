// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* Internal helpers shared by the libm sources (not installed; the driver splices this text
 * in place of the `#include "libm.h"` line). The same C is compiled by sharc-cc for the
 * target and by the host cc for the exhaustive tests (docs/libm.md): only float + - * and
 * correctly rounded /, integer operations and bit casts through a union, so both builds give
 * the same bits under round to nearest with flush to zero. Conversions from float to int
 * are only applied to values already inside the int range (SHARC FIX saturates, PGR 11-28;
 * x86 gives 0x80000000). */
#ifndef SHARC_LIBM_H
#define SHARC_LIBM_H

/* The library's own definitions of the functions <math.h> makes inline (fminf, fmaxf,
 * floorf): when this C follows a program that included <math.h> in one translation unit
 * (sharc-bench's interpreter oracle), their names are functions again. */
#undef fminf
#undef fmaxf
#undef floorf

typedef union {
    float f;
    unsigned u;
    int i;
} libm_fu;

// TRLC-LINKS: REQ-TC-062
static inline unsigned libm_asuint(float x)
{
    libm_fu v;
    v.f = x;
    return v.u;
}

// TRLC-LINKS: REQ-TC-062
static inline float libm_asfloat(unsigned u)
{
    libm_fu v;
    v.u = u;
    return v.f;
}

/* t * 2^m for -252 <= m <= 254: exact while the result is normal, a zero below 2^-126,
 * infinity above FLT_MAX. One SCALB on the SHARC (PGR 11-34); two multiplications by
 * powers of two elsewhere (the first exact, the second rounds only by flushing or
 * overflowing), which give the same bits. */
// TRLC-LINKS: REQ-TC-062
static inline float libm_scale(float t, int m)
{
#ifdef __SHARC__
    return __builtin_scalbnf(t, m);
#else
    int m1 = m >> 1;
    return t * libm_asfloat((unsigned)(m1 + 127) << 23) * libm_asfloat((unsigned)(m - m1 + 127) << 23);
#endif
}

#endif
