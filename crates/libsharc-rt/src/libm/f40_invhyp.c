// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* asinh, acosh and atanh in the 40-bit format (__sharc_asinh40, __sharc_acosh40,
 * __sharc_atanh40), on the logarithm kernel of f40_log.c, which takes its argument as a
 * pair and keeps the relative accuracy of ln w around w = 1:
 *     asinh x = ln(x + sqrt(x^2 + 1)),  acosh x = ln(x + sqrt(x^2 - 1)),
 *     atanh x = ln((1 + x)/(1 - x))/2,
 * with the logarithm's argument w computed as a pair good to 2^-60: x^2 +- 1 exactly
 * (Dekker's product, TwoSum), its square root as the correctly rounded root and the
 * correction (h - r^2)/(2 r) with h - r^2 exact, the quotient with its exact residual. From
 * 2^20 on, asinh and acosh are ln(2x) (the next term is 1/(4 x^2)); below 2^-17, asinh and
 * atanh are x. Measured errors: docs/libm.md. */
#include "f40_core.h"

__f40 __sharc_libm40_log_scaled(__f40 xh, __f40 xl, int n, __f40 *lo);

/* ln(x + sqrt(h + hl)) for x >= 0, h > 0, |hl| <= 2^-31 h, x + sqrt(h) >= 1 */
// TRLC-LINKS: REQ-TC-1511
static __f40 log_x_plus_root(__f40 x, __f40 h, __f40 hl)
{
    __f40 r = __builtin_sqrtf40(h), p, pl, wh, wl, lo;
    lm40_two_prod(r, r, &p, &pl);
    __f40 rl = (((h - p) - pl) + hl) / (r + r); /* sqrt(h + hl) = r + rl */
    lm40_two_sum(x, r, &wh, &wl);
    lm40_fast2sum(wh, wl + rl, &wh, &wl);
    r = __sharc_libm40_log_scaled(wh, wl, 0, &lo);
    return r + lo;
}

// TRLC-LINKS: REQ-TC-1511
__f40 __sharc_asinh40(__f40 x)
{
    __f40 ax = __builtin_fabsf40(x), s, sl, h, hl, r;
    if (!(ax < LM40_INF))
        return x + x; /* infinity, NaN */
    if (ax < 0x1p-17w)
        return x; /* x^3/6 is below 2^-36 ulp; keeps -0 */
    if (ax >= 0x1p+20w) {
        r = __sharc_libm40_log_scaled(ax, 0.0w, 1, &hl);
        r = r + hl;
    } else {
        lm40_two_prod(ax, ax, &s, &sl);
        lm40_two_sum(s, 1.0w, &h, &hl);
        r = log_x_plus_root(ax, h, hl + sl);
    }
    return x < 0.0w ? -r : r;
}

// TRLC-LINKS: REQ-TC-1511
__f40 __sharc_acosh40(__f40 x)
{
    __f40 s, sl, h, hl;
    if (x != x)
        return x + x;
    if (!(x >= 1.0w))
        return LM40_NAN;
    if (x == 1.0w)
        return 0.0w;
    if (x >= 0x1p+20w) {
        if (!(x < LM40_INF))
            return x;
        h = __sharc_libm40_log_scaled(x, 0.0w, 1, &hl);
        return h + hl;
    }
    lm40_two_prod(x, x, &s, &sl);
    lm40_fast2sum(s, -1.0w, &h, &hl);
    lm40_fast2sum(h, hl + sl, &h, &hl); /* x^2 - 1 */
    return log_x_plus_root(x, h, hl);
}

// TRLC-LINKS: REQ-TC-1511
__f40 __sharc_atanh40(__f40 x)
{
    __f40 ax = __builtin_fabsf40(x), nh, nl, dh, dl, q, p, pl, lo;
    if (x != x)
        return x + x;
    if (!(ax < 1.0w)) {
        if (ax == 1.0w)
            return x > 0.0w ? LM40_INF : -LM40_INF;
        return LM40_NAN;
    }
    if (ax < 0x1p-17w)
        return x; /* x^3/3 is below 2^-35 ulp; keeps -0 */
    lm40_fast2sum(1.0w, ax, &nh, &nl);
    lm40_fast2sum(1.0w, -ax, &dh, &dl);
    /* (nh + nl) / (dh + dl) = q + ((nh - q dh) + nl - q dl) / dh, the residual exact */
    q = nh / dh;
    lm40_two_prod(q, dh, &p, &pl);
    lm40_fast2sum(q, (((nh - p) - pl) + (nl - q * dl)) / dh, &q, &pl);
    q = __sharc_libm40_log_scaled(q, pl, 0, &lo);
    q = 0.5w * (q + lo);
    return x < 0.0w ? -q : q;
}
