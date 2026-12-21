// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* pow in the 40-bit format (__sharc_pow40): x^y = e^(y ln|x|) in double-word arithmetic.
 * ln|x| comes as a pair with a relative error below 2^-45 (f40_log.c: y ln|x| reaches 89,
 * so one 40-bit number would lose the result's last 7 bits), y times its high part is
 * exact (Dekker's product), and the exponential takes the pair (f40_exp.c). The special
 * cases follow C11 F.10.4.4. Measured error: docs/libm.md. */
#include "f40_core.h"

__f40 __sharc_libm40_log_pair(__f40 x, __f40 *lo);
__f40 __sharc_libm40_exp_pair(__f40 xh, __f40 xl);

/* 0: y is not an integer; 1: an odd integer; 2: an even integer (y finite, not zero) */
// TRLC-LINKS: REQ-TC-1484
static int pow_int_class(__f40 y)
{
    unsigned hi = lm40_hi(y);
    int e = (int)((hi >> 23) & 0xFFu) - 127;
    unsigned sig = 0x80000000u | ((hi & 0x007FFFFFu) << 8) | lm40_lo(y);
    if (e < 0)
        return 0;
    if (e > 31)
        return 2;
    if (e < 31 && (sig << (e + 1)) != 0u)
        return 0;
    return ((sig >> (31 - e)) & 1u) ? 1 : 2;
}

// TRLC-LINKS: REQ-TC-1484
__f40 __sharc_pow40(__f40 x, __f40 y)
{
    __f40 ax = __builtin_fabsf40(x), ay = __builtin_fabsf40(y);
    if (y == 0.0w || x == 1.0w)
        return 1.0w; /* also for a NaN in the other argument */
    if (x != x || y != y)
        return LM40_NAN;
    int neg = (lm40_hi(x) >> 31) != 0u; /* x negative, or -0 */
    int ypos = y > 0.0w;
    if (!(ay < LM40_INF)) {
        /* y infinite: 1 for |x| = 1, else by |x| against 1 */
        if (ax == 1.0w)
            return 1.0w;
        return (ax > 1.0w) == ypos ? LM40_INF : 0.0w;
    }
    int cls = pow_int_class(y);
    __f40 sign = (neg && cls == 1) ? -1.0w : 1.0w;
    if (ax == 0.0w)
        return ypos ? sign * 0.0w : sign * LM40_INF;
    if (!(ax < LM40_INF))
        return ypos ? sign * LM40_INF : sign * 0.0w;
    if (neg && cls == 0)
        return LM40_NAN; /* a negative base and a fractional exponent */
    __f40 ll, lh = __sharc_libm40_log_pair(ax, &ll), eh, el;
    __f40 t = y * lh;
    if (!(__builtin_fabsf40(t) < 89.0w))
        return t > 0.0w ? sign * LM40_INF : sign * 0.0w; /* beyond the format's range */
    lm40_two_prod(y, lh, &eh, &el);
    lm40_fast2sum(eh, el + y * ll, &eh, &el);
    return sign * __sharc_libm40_exp_pair(eh, el);
}
