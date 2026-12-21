// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The printf family without floating conversions, for programs that must not link the float
 * formatter: <stdio.h> maps the standard names here when __SHARC_INTEGER_PRINTF__ is defined.
 * No argument is floating, so one set serves every -fdouble model. */
#include <stdarg.h>
#include "libc.h"

// TRLC-LINKS: REQ-TC-1497
static void sink(struct sc_sink *s, char *buf, char *end, int kind)
{
    s->p = buf;
    s->end = end;
    s->n = 0;
    s->kind = kind;
    s->fp = 0;
}

// TRLC-LINKS: REQ-TC-1497
int __sharc_vsniprintf(char *restrict buf, unsigned n, const char *restrict fmt, va_list ap)
{
    struct sc_sink s;
    sink(&s, buf, n ? buf + (n - 1u) : buf, n ? SC_BUF : SC_COUNT);
    __sharc_vformat(&s, fmt, ap, 0);
    if (n)
        *s.p = 0;
    return s.n;
}

// TRLC-LINKS: REQ-TC-1497
int __sharc_sniprintf(char *restrict buf, unsigned n, const char *restrict fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = __sharc_vsniprintf(buf, n, fmt, ap);
    va_end(ap);
    return r;
}

// TRLC-LINKS: REQ-TC-1497
int __sharc_vsiprintf(char *restrict buf, const char *restrict fmt, va_list ap)
{
    struct sc_sink s;
    sink(&s, buf, buf, SC_UNBOUNDED);
    __sharc_vformat(&s, fmt, ap, 0);
    *s.p = 0;
    return s.n;
}

// TRLC-LINKS: REQ-TC-1497
int __sharc_siprintf(char *restrict buf, const char *restrict fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = __sharc_vsiprintf(buf, fmt, ap);
    va_end(ap);
    return r;
}

// TRLC-LINKS: REQ-TC-1497
int __sharc_viprintf(const char *restrict fmt, va_list ap)
{
    struct sc_sink s;
    sink(&s, 0, 0, SC_HOOK);
    return __sharc_vformat(&s, fmt, ap, 0);
}

// TRLC-LINKS: REQ-TC-1497
int __sharc_iprintf(const char *restrict fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = __sharc_viprintf(fmt, ap);
    va_end(ap);
    return r;
}
