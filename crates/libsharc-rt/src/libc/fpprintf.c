// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The entries of the printf engine (vformat.c) with floating conversions, for the three
 * families of <stdio.h> (printf.c, printf40.c, printf_ld40.c). */
#include "libc.h"

/* One floating conversion of an argument given as its words: a 40-bit value (ext) or a float. */
// TRLC-LINKS: REQ-TC-1492
static void fp_arg(struct sc_sink *s, const struct sc_spec *sp, int ext, sc_u32 w0, sc_u32 w1)
{
    struct sc_fp v;
    if (ext)
        __sharc_fp_from40(&v, w0, w1);
    else
        __sharc_fp_from32(&v, w0);
    __sharc_fmt_fp(s, sp, &v);
}

// TRLC-LINKS: REQ-TC-1492
int __sharc_vsnprintf_m(char *buf, unsigned n, const char *fmt, __builtin_va_list ap, int mode)
{
    struct sc_sink s;
    s.p = buf;
    s.end = n ? buf + (n - 1u) : buf;
    s.n = 0;
    s.kind = n ? SC_BUF : SC_COUNT;
    s.fp = fp_arg;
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
    s.fp = fp_arg;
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
    s.fp = fp_arg;
    return __sharc_vformat(&s, fmt, ap, mode);
}
