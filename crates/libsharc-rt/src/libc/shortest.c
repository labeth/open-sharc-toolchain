// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The shortest decimal that reads back as the same value (docs/stdio.md). For n = 1, 2, ...
 * significant digits the exact value is rounded to n digits to nearest (ties to even); if
 * that does not read back, the other n-digit neighbour (rounded the other way) is tried; the
 * first that reads back (__sharc_scanfp, correctly rounded) is the answer, so it is the
 * shortest and, among the shortest, the nearest. 9 digits always read back for float, 11 for
 * the 40-bit format. Printed as %g would print it with the format's DECIMAL_DIG (9 or 11) as
 * precision but only the digits needed: 0.1, 100, 1e+10 (float), 1.17549435e-38. */
#include "libc.h"

// TRLC-LINKS: REQ-TC-1496
static void put_exp(struct sc_sink *s, int e)
{
    int dig[4], n = 0;
    __sharc_put(s, e < 0 ? '-' : '+');
    if (e < 0)
        e = -e;
    do {
        int q = 0;
        while (e >= 10) {
            e -= 10;
            q++;
        }
        dig[n++] = e;
        e = q;
    } while (e != 0 && n < 4);
    if (n < 2)
        __sharc_put(s, '0');
    while (n > 0)
        __sharc_put(s, '0' + dig[--n]);
}

/* Whether the decimal c reads back as v. */
// TRLC-LINKS: REQ-TC-1496
static int reads_back(const struct sc_dec *c, const struct sc_fp *v)
{
    char buf[32];
    struct sc_sink s;
    struct sc_fp r;
    int lead = __sharc_dec_lead(c), low = __sharc_dec_low(c);
    if (lead == SC_NOPOS)
        return 0;
    s.p = buf;
    s.end = buf + 31;
    s.n = 0;
    s.kind = SC_BUF;
    __sharc_dec_emit(&s, c, lead, low);
    __sharc_put(&s, 'e');
    put_exp(&s, low);
    *s.p = 0;
    __sharc_scanfp(buf, v->p, &r);
    return r.cls == SC_NUM && r.m == v->m && r.e == v->e;
}

// TRLC-LINKS: REQ-TC-1496
static int same(const struct sc_dec *a, const struct sc_dec *b)
{
    int i;
    for (i = 0; i < SC_NL; i++)
        if (a->d[i] != b->d[i])
            return 0;
    return 1;
}

// TRLC-LINKS: REQ-TC-1496
int __sharc_shortest(char *buf, unsigned n, const struct sc_fp *v)
{
    struct sc_sink s;
    struct sc_dec x, c, near;
    int nd, lead, X, low, P = v->p == 24 ? 9 : 11;
    const char *w = 0;
    s.p = buf;
    s.end = n ? buf + (n - 1u) : buf;
    s.n = 0;
    s.kind = n ? SC_BUF : SC_COUNT;
    if (v->neg && v->cls != SC_NAN)
        __sharc_put(&s, '-');
    if (v->cls == SC_INF)
        w = "inf";
    else if (v->cls == SC_NAN)
        w = "nan";
    else if (v->cls == SC_ZERO)
        w = "0";
    if (w) {
        for (; *w; w++)
            __sharc_put(&s, *w);
    } else {
        __sharc_dec_set(&x, v->m, v->e);
        lead = __sharc_dec_lead(&x);
        for (nd = 1; nd < 17; nd++) {
            near = x;
            __sharc_dec_round(&near, lead - (nd - 1), SC_RNEAR);
            if (reads_back(&near, v))
                break;
            c = x;
            __sharc_dec_round(&c, lead - (nd - 1), SC_RDOWN);
            if (same(&c, &near)) {
                c = x;
                __sharc_dec_round(&c, lead - (nd - 1), SC_RUP);
            }
            if (reads_back(&c, v)) {
                near = c;
                break;
            }
        }
        X = __sharc_dec_lead(&near);
        low = __sharc_dec_low(&near);
        if (X >= -4 && X < P) {
            __sharc_dec_emit(&s, &near, X < 0 ? 0 : X, 0);
            if (low < 0) {
                __sharc_put(&s, '.');
                __sharc_dec_emit(&s, &near, -1, low);
            }
        } else {
            __sharc_dec_emit(&s, &near, X, X);
            if (low < X) {
                __sharc_put(&s, '.');
                __sharc_dec_emit(&s, &near, X - 1, low);
            }
            __sharc_put(&s, 'e');
            put_exp(&s, X);
        }
    }
    if (n)
        *s.p = 0;
    return s.n;
}
