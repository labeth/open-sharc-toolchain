// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The floating conversions of printf (C11 7.21.6.1): %e %E %f %F %g %G from the exact
 * decimal expansion (fpdec.c) rounded once at the requested digit, to nearest with ties to
 * even, so every digit is the exact value's; %a %A from the bits. NaN prints as nan (no
 * sign: the SHARC's NaN has its sign bit set). A conversion is laid out once to count its
 * characters, then again into the output with the field's padding. */
#include "libc.h"

/* How one conversion prints: style 'e', 'f', 'a' or 'i' (inf, nan); digits after the
 * point; the leading digit's position ('e') or binary exponent ('a'). */
struct sc_plan {
    int style;
    int prec;
    int lead;
    int upper;
    int point;
    int neg;
    int sign;
    sc_u32 hex;
    int hexlead;
    const char *word;
};

// TRLC-LINKS: REQ-TC-1492
static void put_str(struct sc_sink *s, const char *p)
{
    for (; *p; p++)
        __sharc_put(s, *p);
}

// TRLC-LINKS: REQ-TC-1492
static void put_rep(struct sc_sink *s, int c, int n)
{
    for (; n > 0; n--)
        __sharc_put(s, c);
}

// TRLC-LINKS: REQ-TC-1492
static void put_exp(struct sc_sink *s, int e, int mindig)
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
    put_rep(s, '0', mindig - n);
    while (n > 0)
        __sharc_put(s, '0' + dig[--n]);
}

// TRLC-LINKS: REQ-TC-1492
static void body(struct sc_sink *s, const struct sc_plan *pl, const struct sc_dec *x, int zpad)
{
    int k;
    if (pl->sign)
        __sharc_put(s, pl->sign);
    if (pl->style == 'i') {
        put_str(s, pl->word);
        return;
    }
    if (pl->style == 'a') {
        __sharc_put(s, '0');
        __sharc_put(s, pl->upper ? 'X' : 'x');
    }
    put_rep(s, '0', zpad);
    if (pl->style == 'f') {
        __sharc_dec_emit(s, x, pl->lead < 0 ? 0 : pl->lead, 0);
        if (pl->point)
            __sharc_put(s, '.');
        __sharc_dec_emit(s, x, -1, -pl->prec);
    } else if (pl->style == 'e') {
        __sharc_dec_emit(s, x, pl->lead, pl->lead);
        if (pl->point)
            __sharc_put(s, '.');
        __sharc_dec_emit(s, x, pl->lead - 1, pl->lead - pl->prec);
        __sharc_put(s, pl->upper ? 'E' : 'e');
        put_exp(s, pl->lead, 2);
    } else {
        const char *hd = pl->upper ? "0123456789ABCDEF" : "0123456789abcdef";
        __sharc_put(s, '0' + pl->hexlead);
        if (pl->point)
            __sharc_put(s, '.');
        for (k = 0; k < pl->prec; k++)
            __sharc_put(s, k < 8 ? hd[(pl->hex >> (28 - 4 * k)) & 15u] : '0');
        __sharc_put(s, pl->upper ? 'P' : 'p');
        put_exp(s, pl->lead, 1);
    }
}

/* %a: the significand as 1.hhh (6 hex digits of float's 23 fraction bits, 8 of the 40-bit
 * format's 31, left-aligned in hex), rounded to the precision (ties to even), trailing zeros
 * dropped without one. */
// TRLC-LINKS: REQ-TC-1492
static void plan_hex(struct sc_plan *pl, const struct sc_fp *v, int prec)
{
    int ndig = v->p == 24 ? 6 : 8;
    sc_u32 f = v->cls == SC_NUM ? (v->m << (33 - v->p)) : 0u; /* fraction at bit 31 down */
    pl->hexlead = v->cls == SC_NUM ? 1 : 0;
    pl->lead = v->cls == SC_NUM ? v->e + v->p - 1 : 0;
    if (prec >= 0 && prec < ndig) {
        int sh = 32 - 4 * prec;
        sc_u32 kept = sh == 32 ? 0u : f >> sh;
        sc_u32 rem = sh == 32 ? f : f & ((1u << sh) - 1u);
        sc_u32 half = 1u << (sh - 1);
        sc_u32 odd = prec == 0 ? (sc_u32)pl->hexlead & 1u : kept & 1u;
        if (rem > half || (rem == half && odd)) {
            kept++;
            if (prec == 0 || kept == (1u << (4 * prec))) {
                kept = 0;
                pl->hexlead++; /* 0x2.000p+e, as glibc prints it */
            }
        }
        f = sh == 32 ? 0u : kept << sh;
    } else if (prec < 0) {
        prec = ndig;
        while (prec > 0 && ((f >> (32 - 4 * prec)) & 15u) == 0)
            prec--;
    }
    pl->hex = f;
    pl->prec = prec;
}

/* %e %f %g: x rounded where the conversion cuts it. */
// TRLC-LINKS: REQ-TC-1492
static void plan_dec(struct sc_plan *pl, struct sc_dec *x, const struct sc_fp *v, int conv,
                     int prec, int hash)
{
    int zero = v->cls != SC_NUM;
    if (prec < 0)
        prec = 6;
    if (conv == 'f') {
        __sharc_dec_round(x, -prec, SC_RNEAR);
        pl->style = 'f';
        pl->lead = zero ? 0 : __sharc_dec_lead(x);
    } else if (conv == 'e') {
        if (!zero)
            __sharc_dec_round(x, __sharc_dec_lead(x) - prec, SC_RNEAR);
        pl->style = 'e';
        pl->lead = zero ? 0 : __sharc_dec_lead(x);
    } else {
        int X = 0, low;
        if (prec == 0)
            prec = 1;
        if (!zero) {
            __sharc_dec_round(x, __sharc_dec_lead(x) - (prec - 1), SC_RNEAR);
            X = __sharc_dec_lead(x);
        }
        low = zero ? 0 : __sharc_dec_low(x);
        if (X < prec && X >= -4) {
            pl->style = 'f';
            prec = prec - 1 - X;
            if (!hash)
                prec = low >= 0 ? 0 : (prec < -low ? prec : -low);
        } else {
            pl->style = 'e';
            prec = prec - 1;
            if (!hash)
                prec = prec < X - low ? prec : X - low;
        }
        pl->lead = X;
    }
    if (pl->style == 'f' && pl->lead == SC_NOPOS)
        pl->lead = 0;
    pl->prec = prec;
}

// TRLC-LINKS: REQ-TC-1492
void __sharc_fmt_fp(struct sc_sink *s, const struct sc_spec *sp, const struct sc_fp *v)
{
    struct sc_plan pl;
    struct sc_dec x;
    struct sc_sink count;
    int conv = sp->conv | 0x20, pad, zpad = 0;
    int flags = sp->flags;
    pl.upper = sp->conv != conv;
    pl.neg = v->neg && v->cls != SC_NAN;
    pl.sign = pl.neg ? '-' : (flags & SC_FPLUS) ? '+' : (flags & SC_FSPACE) ? ' ' : 0;
    pl.word = "";
    if (v->cls == SC_INF || v->cls == SC_NAN) {
        pl.style = 'i';
        pl.word = v->cls == SC_INF ? (pl.upper ? "INF" : "inf") : (pl.upper ? "NAN" : "nan");
        flags &= ~SC_FZERO;
    } else if (conv == 'a') {
        pl.style = 'a';
        plan_hex(&pl, v, sp->prec);
    } else {
        if (v->cls == SC_NUM)
            __sharc_dec_set(&x, v->m, v->e);
        else
            __sharc_dec_set(&x, 0u, 0);
        plan_dec(&pl, &x, v, conv, sp->prec, flags & SC_FHASH);
    }
    pl.point = pl.prec > 0 || (flags & SC_FHASH) != 0;
    count.p = 0;
    count.end = 0;
    count.n = 0;
    count.kind = SC_COUNT;
    body(&count, &pl, &x, 0);
    pad = sp->width - count.n;
    if (pad > 0 && (flags & SC_FMINUS) == 0) {
        if (flags & SC_FZERO)
            zpad = pad;
        else
            put_rep(s, ' ', pad);
    }
    body(s, &pl, &x, zpad);
    if (pad > 0 && (flags & SC_FMINUS) != 0)
        put_rep(s, ' ', pad);
}
