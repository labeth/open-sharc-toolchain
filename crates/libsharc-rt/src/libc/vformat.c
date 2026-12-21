// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The printf engine (C11 7.21.6.1) for a freestanding target: %d %i %u %o %x %X %c %s %p %%
 * and the floating conversions (fpfmt.c), with the flags - + space # 0, width and precision
 * (also *), and the length modifiers hh h l ll j z t L (int and long are 32 bits; ll and j
 * read 64-bit arguments). Floating arguments are read as words, so the engine needs no
 * floating type: one word holds a float (a double of the default model, promoted), two words
 * a 40-bit value (bits 39-8, then 7-0; docs/abi.md), chosen per call by the mode (SC_D40 for
 * double, SC_LD40 for long double). Conversions it does not know are printed as written. */
#include "libc.h"

static const sc_u32 sc_p10[10] = {1u,        10u,        100u,        1000u,     10000u,
                                  100000u,   1000000u,   10000000u,   100000000u,
                                  1000000000u};

/* The decimal digits of v, most significant first, into dig; their number. */
// TRLC-LINKS: REQ-TC-1492
static int dec32(char *dig, sc_u32 v)
{
    int q, n = 0;
    for (q = 9; q >= 0; q--) {
        int c = 0;
        while (v >= sc_p10[q]) {
            v -= sc_p10[q];
            c++;
        }
        if (c != 0 || n != 0 || q == 0)
            dig[n++] = (char)('0' + c);
    }
    return n;
}

/* The digits of v in base 8, 10 or 16. A 64-bit decimal splits into two parts below 10^10
 * by subtraction of 10^10 multiples (at most 1844674407 of them, taken 10^k times 10^10 at
 * a time). */
// TRLC-LINKS: REQ-TC-1492
static int digits(char *dig, sc_u64 v, int base, int upper)
{
    const char *hd = upper ? "0123456789ABCDEF" : "0123456789abcdef";
    char tmp[24];
    int n = 0, i;
    if (base == 10) {
        sc_u64 p = 10000000000ull;
        sc_u32 hi = 0;
        int q;
        if ((v >> 32) == 0)
            return dec32(dig, (sc_u32)v);
        for (q = 9; q >= 0; q--) {
            sc_u64 step = p * sc_p10[q];
            while (v >= step) {
                v -= step;
                hi += sc_p10[q];
            }
        }
        /* v < 10^10 now: its high digit and the 9 below */
        n = hi ? dec32(dig, hi) : 0;
        {
            sc_u32 top = 0, lo;
            while (v >= 1000000000ull) {
                v -= 1000000000ull;
                top++;
            }
            lo = (sc_u32)v;
            dig[n++] = (char)('0' + top);
            for (q = 8; q >= 0; q--) {
                int c = 0;
                while (lo >= sc_p10[q]) {
                    lo -= sc_p10[q];
                    c++;
                }
                dig[n++] = (char)('0' + c);
            }
        }
        return n;
    }
    {
        int sh = base == 16 ? 4 : 3;
        sc_u32 lo = (sc_u32)v, hi = (sc_u32)(v >> 32), mask = (sc_u32)base - 1u;
        do {
            tmp[n++] = hd[lo & mask];
            lo = (lo >> sh) | (hi << (32 - sh));
            hi >>= sh;
        } while (lo != 0 || hi != 0);
    }
    for (i = 0; i < n; i++)
        dig[i] = tmp[n - 1 - i];
    return n;
}

// TRLC-LINKS: REQ-TC-1492
static void put_rep(struct sc_sink *s, int c, int n)
{
    for (; n > 0; n--)
        __sharc_put(s, c);
}

/* An integer conversion: magnitude v, sign neg, prefix and precision rules of 7.21.6.1. */
// TRLC-LINKS: REQ-TC-1492
static void fmt_int(struct sc_sink *s, const struct sc_spec *sp, sc_u64 v, int neg, int base)
{
    char dig[24];
    char pre[4];
    int np = 0, nd, zeros, len, i, flags = sp->flags;
    int conv = sp->conv;
    nd = (v == 0 && sp->prec == 0) ? 0 : digits(dig, v, base, conv == 'X');
    if (conv == 'd' || conv == 'i') {
        if (neg)
            pre[np++] = '-';
        else if (flags & SC_FPLUS)
            pre[np++] = '+';
        else if (flags & SC_FSPACE)
            pre[np++] = ' ';
    }
    if ((flags & SC_FHASH) && base == 16 && v != 0) {
        pre[np++] = '0';
        pre[np++] = (char)conv;
    }
    if (conv == 'p') {
        pre[np++] = '0';
        pre[np++] = 'x';
    }
    zeros = sp->prec > nd ? sp->prec - nd : 0;
    if ((flags & SC_FHASH) && base == 8 && zeros == 0 && (nd == 0 || dig[0] != '0'))
        zeros = 1;
    len = np + zeros + nd;
    if (sp->prec < 0 && (flags & (SC_FZERO | SC_FMINUS)) == SC_FZERO && sp->width > len) {
        zeros += sp->width - len;
        len = sp->width;
    }
    if (!(flags & SC_FMINUS))
        put_rep(s, ' ', sp->width - len);
    for (i = 0; i < np; i++)
        __sharc_put(s, pre[i]);
    put_rep(s, '0', zeros);
    for (i = 0; i < nd; i++)
        __sharc_put(s, dig[i]);
    if (flags & SC_FMINUS)
        put_rep(s, ' ', sp->width - len);
}

/* %c and %s: n characters of p, padded. */
// TRLC-LINKS: REQ-TC-1492
static void fmt_chars(struct sc_sink *s, const struct sc_spec *sp, const char *p, int n)
{
    int i;
    if (!(sp->flags & SC_FMINUS))
        put_rep(s, ' ', sp->width - n);
    for (i = 0; i < n; i++)
        __sharc_put(s, p[i]);
    if (sp->flags & SC_FMINUS)
        put_rep(s, ' ', sp->width - n);
}

/* A decimal number at *pp (width or precision digits). */
// TRLC-LINKS: REQ-TC-1492
static int number(const char **pp)
{
    const char *p = *pp;
    int n = 0;
    while (*p >= '0' && *p <= '9') {
        if (n < 100000000)
            n = n * 10 + (*p - '0');
        p++;
    }
    *pp = p;
    return n;
}

// TRLC-LINKS: REQ-TC-1492
int __sharc_vformat(struct sc_sink *s, const char *fmt, __builtin_va_list ap, int mode)
{
    const char *p = fmt;
    while (*p) {
        struct sc_spec sp;
        const char *start = p;
        int len = 0;
        if (*p != '%') {
            __sharc_put(s, *p++);
            continue;
        }
        p++;
        sp.flags = 0;
        for (;; p++) {
            if (*p == '-')
                sp.flags |= SC_FMINUS;
            else if (*p == '+')
                sp.flags |= SC_FPLUS;
            else if (*p == ' ')
                sp.flags |= SC_FSPACE;
            else if (*p == '#')
                sp.flags |= SC_FHASH;
            else if (*p == '0')
                sp.flags |= SC_FZERO;
            else
                break;
        }
        if (*p == '*') {
            sp.width = __builtin_va_arg(ap, int);
            if (sp.width < 0) {
                sp.flags |= SC_FMINUS;
                sp.width = -sp.width;
            }
            p++;
        } else {
            sp.width = number(&p);
        }
        sp.prec = -1;
        if (*p == '.') {
            p++;
            if (*p == '*') {
                sp.prec = __builtin_va_arg(ap, int);
                if (sp.prec < 0)
                    sp.prec = -1;
                p++;
            } else {
                sp.prec = number(&p);
            }
        }
        for (;; p++) {
            if (*p == 'h' || *p == 'z' || *p == 't')
                len = len ? len : 'h';
            else if (*p == 'l')
                len = len == 'l' ? 'q' : 'l';
            else if (*p == 'j')
                len = 'q';
            else if (*p == 'L')
                len = 'L';
            else
                break;
        }
        sp.conv = *p;
        if (*p)
            p++;
        switch (sp.conv) {
        case 'd':
        case 'i': {
            long long v = len == 'q' ? __builtin_va_arg(ap, long long)
                                     : (long long)__builtin_va_arg(ap, int);
            int neg = v < 0;
            fmt_int(s, &sp, neg ? 0ull - (sc_u64)v : (sc_u64)v, neg, 10);
            break;
        }
        case 'u':
        case 'o':
        case 'x':
        case 'X': {
            sc_u64 v = len == 'q' ? __builtin_va_arg(ap, unsigned long long)
                                  : (sc_u64)__builtin_va_arg(ap, unsigned);
            fmt_int(s, &sp, v, 0, sp.conv == 'u' ? 10 : sp.conv == 'o' ? 8 : 16);
            break;
        }
        case 'p': {
            void *v = __builtin_va_arg(ap, void *);
            sp.flags &= ~SC_FHASH;
            fmt_int(s, &sp, (sc_u64)(sc_u32)(unsigned long)v, 0, 16);
            break;
        }
        case 'c': {
            char c = (char)__builtin_va_arg(ap, int);
            fmt_chars(s, &sp, &c, 1);
            break;
        }
        case 's': {
            const char *str = __builtin_va_arg(ap, const char *);
            int n = 0;
            if (!str)
                str = "(null)";
            while (str[n] && (sp.prec < 0 || n < sp.prec))
                n++;
            fmt_chars(s, &sp, str, n);
            break;
        }
        case 'e':
        case 'E':
        case 'f':
        case 'F':
        case 'g':
        case 'G':
        case 'a':
        case 'A': {
            struct sc_fp v;
            int ext = (mode & (len == 'L' ? SC_LD40 : SC_D40)) != 0;
            sc_u32 w0 = __builtin_va_arg(ap, unsigned);
            if (ext)
                __sharc_fp_from40(&v, w0, __builtin_va_arg(ap, unsigned));
            else
                __sharc_fp_from32(&v, w0);
            __sharc_fmt_fp(s, &sp, &v);
            break;
        }
        case '%':
            __sharc_put(s, '%');
            break;
        default:
            while (start < p)
                __sharc_put(s, *start++);
            break;
        }
    }
    return s->n;
}

// TRLC-LINKS: REQ-TC-1492
int __sharc_vsnprintf_m(char *buf, unsigned n, const char *fmt, __builtin_va_list ap, int mode)
{
    struct sc_sink s;
    s.p = buf;
    s.end = n ? buf + (n - 1u) : buf;
    s.n = 0;
    s.kind = n ? SC_BUF : SC_COUNT;
    __sharc_vformat(&s, fmt, ap, mode);
    if (n)
        *s.p = 0;
    return s.n;
}

// TRLC-LINKS: REQ-TC-1492
int __sharc_vsprintf_m(char *buf, const char *fmt, __builtin_va_list ap, int mode)
{
    struct sc_sink s;
    s.p = buf;
    s.end = buf;
    s.n = 0;
    s.kind = SC_UNBOUNDED;
    __sharc_vformat(&s, fmt, ap, mode);
    *s.p = 0;
    return s.n;
}

// TRLC-LINKS: REQ-TC-1493
int __sharc_vprintf_m(const char *fmt, __builtin_va_list ap, int mode)
{
    struct sc_sink s;
    s.p = 0;
    s.end = 0;
    s.n = 0;
    s.kind = SC_HOOK;
    return __sharc_vformat(&s, fmt, ap, mode);
}
