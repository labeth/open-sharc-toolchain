// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* Exact decimal expansion of a float or 40-bit value (struct sc_dec, libc.h), rounding it
 * at a decimal position and printing its digits. A value m * 2^e becomes base-10^9 limbs by
 * doubling (e > 0, two bits a step) or halving (e < 0, up to nine bits a step: 10^9 is a
 * multiple of 2^9, so a remainder r of the shift carries exactly as r * 10^9 / 2^s into the
 * next limb). Only additions, shifts, compares and one small multiply per limb: no division
 * and no 64-bit arithmetic, which the SHARC does in software. */
#include "libc.h"

static const sc_u32 sc_p10[10] = {1u,        10u,        100u,        1000u,     10000u,
                                  100000u,   1000000u,   10000000u,   100000000u,
                                  1000000000u};

/* floor(k / 9) for -288 <= k < 300: (n * 7282) >> 16 is floor(n / 9) for 0 <= n < 4096. */
// TRLC-LINKS: REQ-TC-1491
static int div9(int k)
{
    sc_u32 n = (sc_u32)(k + 288);
    return (int)((n * 7282u) >> 16) - 32;
}

/* The limb of position k and the position's power of ten within it. */
// TRLC-LINKS: REQ-TC-1491
static int pos_limb(int k, int *t)
{
    int q = div9(k);
    *t = k - 9 * q;
    return SC_NI - 1 - q;
}

// TRLC-LINKS: REQ-TC-1491
void __sharc_dec_set(struct sc_dec *x, sc_u32 m, int e)
{
    int i, last;
    sc_u32 hi = 0;
    for (i = 0; i < SC_NL; i++)
        x->d[i] = 0;
    while (m >= SC_B) {
        m -= SC_B;
        hi++;
    }
    x->d[SC_NI - 1] = m;
    x->d[SC_NI - 2] = hi;
    while (e > 0) {
        int s = e > 1 ? 2 : 1;
        sc_u32 carry = 0;
        for (i = SC_NI - 1; i >= 0; i--) {
            sc_u32 v = (x->d[i] << s) + carry;
            carry = 0;
            while (v >= SC_B) {
                v -= SC_B;
                carry++;
            }
            x->d[i] = v;
        }
        e -= s;
    }
    last = SC_NI - 1;
    while (e < 0) {
        int s = -e > 9 ? 9 : -e;
        sc_u32 mul = SC_B >> s, mask = (1u << s) - 1u, r = 0;
        int top = last + 1 < SC_NL ? last + 1 : last;
        for (i = SC_NI - 2; i <= top; i++) {
            sc_u32 v = x->d[i];
            x->d[i] = r * mul + (v >> s);
            r = v & mask;
        }
        last = top;
        e += s;
    }
}

// TRLC-LINKS: REQ-TC-1491
void __sharc_dec_round(struct sc_dec *x, int k, int mode)
{
    int t, j, i, up;
    sc_u32 low, half, sticky = 0, odd;
    if (k <= -9 * SC_NF)
        return;
    j = pos_limb(k, &t);
    if (t > 0) {
        sc_u32 kept = x->d[j] / sc_p10[t];
        low = x->d[j] - kept * sc_p10[t];
        half = 5u * sc_p10[t - 1];
        odd = kept & 1u;
        i = j + 1;
    } else {
        low = j + 1 < SC_NL ? x->d[j + 1] : 0u;
        half = SC_B / 2u;
        odd = x->d[j] & 1u;
        i = j + 2;
    }
    for (; i < SC_NL; i++)
        sticky |= x->d[i];
    if (mode == SC_RDOWN)
        up = 0;
    else if (mode == SC_RUP)
        up = low != 0 || sticky != 0;
    else
        up = low > half || (low == half && (sticky != 0 || odd != 0));
    if (t > 0)
        x->d[j] -= low;
    for (i = j + 1; i < SC_NL; i++)
        x->d[i] = 0;
    if (up) {
        x->d[j] += sc_p10[t];
        for (i = j; i > 0 && x->d[i] >= SC_B; i--) {
            x->d[i] -= SC_B;
            x->d[i - 1]++;
        }
    }
}

// TRLC-LINKS: REQ-TC-1491
int __sharc_dec_lead(const struct sc_dec *x)
{
    int j, t;
    for (j = 0; j < SC_NL; j++) {
        if (x->d[j] != 0) {
            for (t = 8; x->d[j] < sc_p10[t]; t--)
                ;
            return 9 * (SC_NI - 1 - j) + t;
        }
    }
    return SC_NOPOS;
}

// TRLC-LINKS: REQ-TC-1491
int __sharc_dec_low(const struct sc_dec *x)
{
    int j, t;
    for (j = SC_NL - 1; j >= 0; j--) {
        if (x->d[j] != 0) {
            sc_u32 v = x->d[j];
            for (t = 0; t < 8 && v == (v / sc_p10[t + 1]) * sc_p10[t + 1]; t++)
                ;
            return 9 * (SC_NI - 1 - j) + t;
        }
    }
    return SC_NOPOS;
}

// TRLC-LINKS: REQ-TC-1492
void __sharc_put(struct sc_sink *s, int c)
{
    s->n++;
    if (s->kind == SC_HOOK) {
        __sharc_putchar(c);
    } else if (s->kind == SC_UNBOUNDED || (s->kind == SC_BUF && s->p < s->end)) {
        *s->p = (char)c;
        s->p++;
    }
}

// TRLC-LINKS: REQ-TC-1491
void __sharc_dec_emit(struct sc_sink *s, const struct sc_dec *x, int hi, int lo)
{
    int k = hi;
    while (k >= lo) {
        int t, q, j;
        int dig[9];
        sc_u32 v;
        if (k >= 9 * SC_NI || k < -9 * SC_NF) {
            __sharc_put(s, '0');
            k--;
            continue;
        }
        j = pos_limb(k, &t);
        v = x->d[j];
        for (q = 8; q >= 0; q--) {
            int c = 0;
            while (v >= sc_p10[q]) {
                v -= sc_p10[q];
                c++;
            }
            dig[q] = c;
        }
        for (; t >= 0 && k >= lo; t--, k--)
            __sharc_put(s, '0' + dig[t]);
    }
}
