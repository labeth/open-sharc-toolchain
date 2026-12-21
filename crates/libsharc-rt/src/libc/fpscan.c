// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* Correctly rounded reading of decimal and hexadecimal floating numbers, straight to 24 or
 * 32 significant bits (never through binary64, which would round twice).
 *
 * Decimal: the digits D and exponent E (value D * 10^E) become two big integers A and B with
 * A / B = D * 10^E (A = D * 10^E and B = 1, or A = D and B = 10^-E), both scaled by powers
 * of two until B <= A < 2B; binary long division (shift, compare, subtract) then gives the
 * p significand bits, the rounding bit and, from the remainder, the sticky bit, so the
 * rounding is exact. Only the first SC_ND significant digits enter D; the rest only set the
 * sticky bit. That is exact: a tie of either format (an odd 25- or 33-bit integer times a
 * power of two >= 2^-158) has at most 122 significant digits, so no rounding boundary lies
 * strictly between D * 10^E and the next SC_ND-digit number. Values below 10^-40 are zero and
 * values from 10^39 on infinite before any arithmetic, which bounds the integers to
 * SC_BL limbs.
 *
 * Hexadecimal: the first 15 significant hexadecimal digits (at least 57 bits) and a sticky
 * bit for the rest, rounded in one step. */
#include "libc.h"

#define SC_ND 128
#define SC_BL 20

/* An unsigned big integer: n 32-bit limbs, least significant first. */
struct sc_big {
    int n;
    sc_u32 w[SC_BL];
};

// TRLC-LINKS: REQ-TC-1495
static void big_set(struct sc_big *b, sc_u32 v)
{
    b->n = v != 0;
    b->w[0] = v;
}

/* b = b * m + a */
// TRLC-LINKS: REQ-TC-1495
static void big_muladd(struct sc_big *b, sc_u32 m, sc_u32 a)
{
    int i;
    sc_u32 carry = a;
    for (i = 0; i < b->n; i++) {
        sc_u64 t = (sc_u64)b->w[i] * m + carry;
        b->w[i] = (sc_u32)t;
        carry = (sc_u32)(t >> 32);
    }
    if (carry != 0 && b->n < SC_BL)
        b->w[b->n++] = carry;
}

// TRLC-LINKS: REQ-TC-1495
static int big_bits(const struct sc_big *b)
{
    int k = 32;
    sc_u32 top;
    if (b->n == 0)
        return 0;
    top = b->w[b->n - 1];
    while (!(top & 0x80000000u)) {
        top <<= 1;
        k--;
    }
    return 32 * (b->n - 1) + k;
}

/* b <<= s */
// TRLC-LINKS: REQ-TC-1495
static void big_shl(struct sc_big *b, int s)
{
    int q = s >> 5, r = s & 31, i;
    if (b->n == 0 || s == 0)
        return;
    if (r != 0) {
        sc_u32 carry = 0;
        for (i = 0; i < b->n; i++) {
            sc_u32 v = b->w[i];
            b->w[i] = (v << r) | carry;
            carry = v >> (32 - r);
        }
        if (carry != 0)
            b->w[b->n++] = carry;
    }
    if (q != 0) {
        for (i = b->n - 1; i >= 0; i--)
            b->w[i + q] = b->w[i];
        for (i = 0; i < q; i++)
            b->w[i] = 0;
        b->n += q;
    }
}

// TRLC-LINKS: REQ-TC-1495
static int big_cmp(const struct sc_big *a, const struct sc_big *b)
{
    int i;
    if (a->n != b->n)
        return a->n < b->n ? -1 : 1;
    for (i = a->n - 1; i >= 0; i--)
        if (a->w[i] != b->w[i])
            return a->w[i] < b->w[i] ? -1 : 1;
    return 0;
}

/* a -= b (a >= b) */
// TRLC-LINKS: REQ-TC-1495
static void big_sub(struct sc_big *a, const struct sc_big *b)
{
    int i;
    sc_u32 borrow = 0;
    for (i = 0; i < a->n; i++) {
        sc_u32 bi = i < b->n ? b->w[i] : 0u;
        sc_u32 d = a->w[i] - bi - borrow;
        borrow = (a->w[i] < bi || (a->w[i] == bi && borrow)) ? 1u : 0u;
        a->w[i] = d;
    }
    while (a->n > 0 && a->w[a->n - 1] == 0)
        a->n--;
}

/* b *= 10^k */
// TRLC-LINKS: REQ-TC-1495
static void big_pow10(struct sc_big *b, int k)
{
    static const sc_u32 p10[10] = {1u,       10u,       100u,       1000u,      10000u,
                                   100000u,  1000000u,  10000000u,  100000000u, 1000000000u};
    for (; k >= 9; k -= 9)
        big_muladd(b, p10[9], 0);
    if (k > 0)
        big_muladd(b, p10[k], 0);
}

/* Rounds the magnitude q * 2^e plus a rounding bit rb and a sticky bit (q with its top bit
 * at p - 1) to nearest even and puts it in v, with overflow and flush. */
// TRLC-LINKS: REQ-TC-1495
static void finish(struct sc_fp *v, int p, sc_u32 q, int e, int rb, int sticky)
{
    if (rb && (sticky || (q & 1u))) {
        q++;
        if (q == 0 || (p < 32 && q == (1u << p))) {
            q = 1u << (p - 1);
            e++;
        }
    }
    if (e + p - 1 > 127) {
        v->cls = SC_INF;
    } else if (e + p - 1 < -126) {
        v->cls = SC_ZERO;
    } else {
        v->cls = SC_NUM;
        v->m = q;
        v->e = e;
    }
}

/* value = D * 10^E (D > 0, nd digits, sticky: more nonzero digits followed) */
// TRLC-LINKS: REQ-TC-1495
static void decimal(struct sc_fp *v, int p, struct sc_big *a, int nd, int E, int sticky)
{
    struct sc_big b;
    int lead = nd - 1 + E, la, lb, sa = 0, sb = 0, i, rb;
    sc_u32 q = 0;
    if (lead >= 39) {
        v->cls = SC_INF;
        return;
    }
    if (lead < -40) {
        v->cls = SC_ZERO;
        return;
    }
    big_set(&b, 1u);
    if (E >= 0)
        big_pow10(a, E);
    else
        big_pow10(&b, -E);
    la = big_bits(a);
    lb = big_bits(&b);
    if (la > lb)
        sb = la - lb;
    else
        sa = lb - la;
    big_shl(a, sa);
    big_shl(&b, sb);
    if (big_cmp(a, &b) < 0) {
        big_shl(a, 1);
        sa++;
    }
    /* B <= A < 2B: A / B = 1.xxx; value = (A / B) * 2^(sb - sa) */
    for (i = 0; i < p; i++) {
        q <<= 1;
        if (big_cmp(a, &b) >= 0) {
            big_sub(a, &b);
            q |= 1u;
        }
        big_shl(a, 1);
    }
    rb = big_cmp(a, &b) >= 0;
    if (rb)
        big_sub(a, &b);
    finish(v, p, q, sb - sa - (p - 1), rb, sticky || a->n != 0);
}

// TRLC-LINKS: REQ-TC-1495
static int lower(int c)
{
    return c >= 'A' && c <= 'Z' ? c + 32 : c;
}

/* The length of the case-insensitive prefix word at s (0 if absent). */
// TRLC-LINKS: REQ-TC-1495
static int word(const char *s, const char *w)
{
    int n = 0;
    while (w[n]) {
        if (lower(s[n]) != w[n])
            return 0;
        n++;
    }
    return n;
}

// TRLC-LINKS: REQ-TC-1495
static int hexval(int c)
{
    c = lower(c);
    if (c >= '0' && c <= '9')
        return c - '0';
    if (c >= 'a' && c <= 'f')
        return c - 'a' + 10;
    return -1;
}

/* An optional exponent part at s: its value (clamped) added to *e; the end. */
// TRLC-LINKS: REQ-TC-1495
static const char *exponent(const char *s, int letter, int *e)
{
    const char *p = s;
    int neg = 0, x = 0;
    if (lower(*p) != letter)
        return s;
    p++;
    if (*p == '+' || *p == '-')
        neg = *p++ == '-';
    if (*p < '0' || *p > '9')
        return s;
    while (*p >= '0' && *p <= '9') {
        if (x < 100000)
            x = x * 10 + (*p - '0');
        p++;
    }
    *e += neg ? -x : x;
    return p;
}

// TRLC-LINKS: REQ-TC-1495
static const char *hex(const char *p, int prec, struct sc_fp *v)
{
    sc_u64 acc = 0;
    int nd = 0, e = 0, sticky = 0, point = 0, len, sh, rb;
    sc_u64 rem, half;
    for (;; p++) {
        int d = hexval(*p);
        if (*p == '.' && !point) {
            point = 1;
            continue;
        }
        if (d < 0)
            break;
        if (acc == 0 && d == 0) {
            if (point)
                e -= 4;
            continue;
        }
        if (nd < 15) {
            acc = (acc << 4) | (sc_u32)d;
            nd++;
            if (point)
                e -= 4;
        } else {
            sticky |= d != 0;
            if (!point)
                e += 4;
        }
    }
    p = exponent(p, 'p', &e);
    if (acc == 0) {
        v->cls = SC_ZERO;
        return p;
    }
    if (e > 100000)
        e = 100000;
    else if (e < -100000)
        e = -100000;
    len = 0;
    for (rem = acc; rem != 0; rem >>= 1)
        len++;
    sh = len - prec;
    if (sh <= 0) {
        finish(v, prec, (sc_u32)(acc << -sh), e + sh, 0, 0);
        return p;
    }
    rem = acc & ((1ull << sh) - 1u);
    half = 1ull << (sh - 1);
    rb = rem >= half;
    finish(v, prec, (sc_u32)(acc >> sh), e + sh, rb, sticky || rem != half);
    return p;
}

// TRLC-LINKS: REQ-TC-1495
const char *__sharc_scanfp(const char *s, int prec, struct sc_fp *v)
{
    const char *p = s;
    struct sc_big a;
    int nd = 0, idx = 0, pend = 0, E = 0, sticky = 0, point = 0, any = 0, n, cn = 0;
    sc_u32 chunk = 0;
    v->cls = SC_ZERO;
    v->neg = 0;
    v->p = prec;
    v->m = 0;
    v->e = 0;
    while (*p == ' ' || (*p >= '\t' && *p <= '\r'))
        p++;
    if (*p == '+' || *p == '-')
        v->neg = *p++ == '-';
    if ((n = word(p, "infinity")) != 0 || (n = word(p, "inf")) != 0) {
        v->cls = SC_INF;
        return p + n;
    }
    if ((n = word(p, "nan")) != 0) {
        const char *q = p + n;
        v->cls = SC_NAN;
        if (*q == '(') {
            const char *r = q + 1;
            while ((*r >= '0' && *r <= '9') || (lower(*r) >= 'a' && lower(*r) <= 'z') || *r == '_')
                r++;
            if (*r == ')')
                q = r + 1;
        }
        return q;
    }
    if (p[0] == '0' && lower(p[1]) == 'x' &&
        (hexval(p[2]) >= 0 || (p[2] == '.' && hexval(p[3]) >= 0)))
        return hex(p + 2, prec, v);
    big_set(&a, 0u);
    for (;; p++) {
        int d = *p - '0';
        if (*p == '.' && !point) {
            point = 1;
            continue;
        }
        if (d < 0 || d > 9)
            break;
        any = 1;
        if (idx == 0 && d == 0) {
            if (point)
                E--;
            continue;
        }
        if (idx < SC_ND) {
            idx++;
            if (point)
                E--;
            if (d == 0) {
                pend++;
                continue;
            }
            for (; pend >= 0; pend--) {
                chunk = chunk * 10u + (pend == 0 ? (sc_u32)d : 0u);
                if (++cn == 9) {
                    big_muladd(&a, 1000000000u, chunk);
                    chunk = 0;
                    cn = 0;
                }
                nd++;
            }
            pend = 0;
        } else {
            sticky |= d != 0;
            if (!point)
                E++;
        }
    }
    if (!any) {
        v->neg = 0;
        return s;
    }
    if (cn != 0) {
        static const sc_u32 p10[9] = {1u,      10u,      100u,      1000u,     10000u,
                                      100000u, 1000000u, 10000000u, 100000000u};
        big_muladd(&a, p10[cn], chunk);
    }
    p = exponent(p, 'e', &E);
    E += pend; /* trailing zeros not in D */
    if (nd == 0) {
        v->cls = SC_ZERO;
        return p;
    }
    if (E > 100000)
        E = 100000;
    else if (E < -100000)
        E = -100000;
    decimal(v, prec, &a, nd, E, sticky);
    return p;
}
