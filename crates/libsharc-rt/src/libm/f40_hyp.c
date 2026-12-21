// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* sinh, cosh and tanh in the 40-bit format (__sharc_sinh40, __sharc_cosh40,
 * __sharc_tanh40), on the table-driven exponential of f40_exp.c, which gives e^a and e^-a
 * each as 2^m (T + c) with T a table entry and c a small correction. Their halves are
 * A + a and B + b with A and B exact, so
 *     sinh a = (A - B) + (a - b),  cosh a = (A + B) + (a + b),
 * the leading sum exact (Fast2Sum) and one rounding at the end. Below 1/4, where A - B
 * cancels, sinh x = x + x^3 S(x^2) and tanh x = x + x^3 T(x^2) (minimax polynomials); above
 * 12.5, e^-a is below 2^-36 of e^a and the functions are e^a/2 and 1. tanh elsewhere is
 * the quotient of the two pairs: one division and its exact residual (Dekker) times a
 * float reciprocal. Measured errors: docs/libm.md. */
#include "f40_core.h"

int __sharc_libm40_exp_parts(__f40 x, __f40 *th, __f40 *c);

/* scripts/libm/gen_f40.py hyp */
/* SHP: weighted error 2^-43.88 (unrounded minimax 2^-53.93), 4 coefficients on [1e-30, 0.0637563] */
#define SHP0 0x1.55555556p-3w
#define SHP1 0x1.11110d1ap-7w
#define SHP2 0x1.a034c9ecp-13w
#define SHP3 0x1.3b7ad1dep-19w
/* THP: weighted error 2^-44.05 (unrounded minimax 2^-50.24), 6 coefficients on [1e-30, 0.0637563] */
#define THP0 -0x1.55555556p-2w
#define THP1 0x1.11111236p-3w
#define THP2 -0x1.ba1ce74cp-5w
#define THP3 0x1.669daa16p-6w
#define THP4 -0x1.2ad35308p-7w
#define THP5 0x1.3989d0e4p-8w

/* for 0 <= a < 12.5: e^a/2 = *ah + *al and e^-a/2 = *bh + *bl, *ah and *bh table entries
 * times powers of two */
// TRLC-LINKS: REQ-TC-1510
static void hyp_halves(__f40 a, __f40 *ah, __f40 *al, __f40 *bh, __f40 *bl)
{
    __f40 th, c, s;
    int m = __sharc_libm40_exp_parts(a, &th, &c);
    s = lm40_pow2(m - 1);
    *ah = th * s;
    *al = c * s;
    m = __sharc_libm40_exp_parts(-a, &th, &c);
    s = lm40_pow2(m - 1);
    *bh = th * s;
    *bl = c * s;
}

/* e^a/2 for 12.5 <= a < 90: infinity from 2^128 on */
// TRLC-LINKS: REQ-TC-1510
static __f40 hyp_big(__f40 a)
{
    __f40 th, c;
    int m = __sharc_libm40_exp_parts(a, &th, &c);
    return lm40_scale(th + c, m - 1);
}

// TRLC-LINKS: REQ-TC-1510
__f40 __sharc_sinh40(__f40 x)
{
    __f40 ax = __builtin_fabsf40(x), ah, al, bh, bl, u, ue;
    if (!(ax < 90.0w)) {
        if (x != x)
            return x + x;
        return x > 0.0w ? LM40_INF : -LM40_INF;
    }
    if (ax < 0x1p-17w)
        return x; /* x^3/6 is below 2^-36 ulp; keeps -0 */
    if (ax < 0.25w) {
        __f40 z = x * x;
        return x + x * z * (SHP0 + z * (SHP1 + z * (SHP2 + z * SHP3)));
    }
    if (ax >= 12.5w)
        u = hyp_big(ax);
    else {
        hyp_halves(ax, &ah, &al, &bh, &bl);
        lm40_fast2sum(ah, -bh, &u, &ue);
        u = u + (ue + (al - bl));
    }
    return x < 0.0w ? -u : u;
}

// TRLC-LINKS: REQ-TC-1510
__f40 __sharc_cosh40(__f40 x)
{
    __f40 ax = __builtin_fabsf40(x), ah, al, bh, bl, u, ue;
    if (!(ax < 90.0w)) {
        if (x != x)
            return x + x;
        return LM40_INF;
    }
    if (ax >= 12.5w)
        return hyp_big(ax);
    hyp_halves(ax, &ah, &al, &bh, &bl);
    lm40_fast2sum(ah, bh, &u, &ue);
    return u + (ue + (al + bl));
}

// TRLC-LINKS: REQ-TC-1510
__f40 __sharc_tanh40(__f40 x)
{
    __f40 ax = __builtin_fabsf40(x), ah, al, bh, bl, nh, nl, dh, dl, q, p, pl;
    if (x != x)
        return x + x;
    if (ax < 0x1p-17w)
        return x; /* x^3/3 is below 2^-35 ulp; keeps -0 */
    if (ax < 0.25w) {
        __f40 z = x * x;
        return x + x * z * (THP0 + z * (THP1 + z * (THP2 + z * (THP3 + z * (THP4 + z * THP5)))));
    }
    if (ax >= 12.5w)
        return x < 0.0w ? -1.0w : 1.0w; /* 2 e^(-2|x|) is below 2^-35 */
    hyp_halves(ax, &ah, &al, &bh, &bl);
    lm40_fast2sum(ah, -bh, &nh, &nl);
    lm40_fast2sum(nh, nl + (al - bl), &nh, &nl);
    lm40_fast2sum(ah, bh, &dh, &dl);
    lm40_fast2sum(dh, dl + (al + bl), &dh, &dl);
    /* (nh + nl) / (dh + dl) = q + ((nh - q dh) + nl - q dl) / dh, the residual exact */
    q = nh / dh;
    lm40_two_prod(q, dh, &p, &pl);
    q = q + (((nh - p) - pl) + (nl - q * dl)) * (__f40)(1.0f / (float)dh);
    return x < 0.0w ? -q : q;
}
