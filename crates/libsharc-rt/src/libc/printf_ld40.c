// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The printf family for the default double (float) with -flong-double=40 (<stdio.h> maps
 * printf to __sharc_printf_ld40 and so on): double arguments are one word, long double
 * arguments (%Lf) the 40-bit format, two words. */
#include <stdarg.h>
#include "libc.h"

// TRLC-LINKS: REQ-TC-1492
int __sharc_vsnprintf_ld40(char *restrict buf, unsigned n, const char *restrict fmt, va_list ap)
{
    return __sharc_vsnprintf_m(buf, n, fmt, ap, SC_LD40);
}

// TRLC-LINKS: REQ-TC-1492
int __sharc_snprintf_ld40(char *restrict buf, unsigned n, const char *restrict fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = __sharc_vsnprintf_m(buf, n, fmt, ap, SC_LD40);
    va_end(ap);
    return r;
}

// TRLC-LINKS: REQ-TC-1492
int __sharc_vsprintf_ld40(char *restrict buf, const char *restrict fmt, va_list ap)
{
    return __sharc_vsprintf_m(buf, fmt, ap, SC_LD40);
}

// TRLC-LINKS: REQ-TC-1492
int __sharc_sprintf_ld40(char *restrict buf, const char *restrict fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = __sharc_vsprintf_m(buf, fmt, ap, SC_LD40);
    va_end(ap);
    return r;
}

// TRLC-LINKS: REQ-TC-1493
int __sharc_vprintf_ld40(const char *restrict fmt, va_list ap)
{
    return __sharc_vprintf_m(fmt, ap, SC_LD40);
}

// TRLC-LINKS: REQ-TC-1493
int __sharc_printf_ld40(const char *restrict fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = __sharc_vprintf_m(fmt, ap, SC_LD40);
    va_end(ap);
    return r;
}
