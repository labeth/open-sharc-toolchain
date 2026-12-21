// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The printf family of the default model, where double and long double are float: a floating
 * argument is one word. <stdio.h> names these functions when -fdouble=32 (the default) and
 * long double is float too. */
#include <stdarg.h>
#include "libc.h"

// TRLC-LINKS: REQ-TC-1492
int vsnprintf(char *restrict buf, unsigned n, const char *restrict fmt, va_list ap)
{
    return __sharc_vsnprintf_m(buf, n, fmt, ap, 0);
}

// TRLC-LINKS: REQ-TC-1492
int snprintf(char *restrict buf, unsigned n, const char *restrict fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = __sharc_vsnprintf_m(buf, n, fmt, ap, 0);
    va_end(ap);
    return r;
}

// TRLC-LINKS: REQ-TC-1492
int vsprintf(char *restrict buf, const char *restrict fmt, va_list ap)
{
    return __sharc_vsprintf_m(buf, fmt, ap, 0);
}

// TRLC-LINKS: REQ-TC-1492
int sprintf(char *restrict buf, const char *restrict fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = __sharc_vsprintf_m(buf, fmt, ap, 0);
    va_end(ap);
    return r;
}

// TRLC-LINKS: REQ-TC-1493
int vprintf(const char *restrict fmt, va_list ap)
{
    return __sharc_vprintf_m(fmt, ap, 0);
}

// TRLC-LINKS: REQ-TC-1493
int printf(const char *restrict fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = __sharc_vprintf_m(fmt, ap, 0);
    va_end(ap);
    return r;
}
