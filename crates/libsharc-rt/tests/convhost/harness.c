// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* Host driver of the conversion core (libsharc-rt src/libc, built with the system cc): one
 * request per input line, one answer line each, for tests/conv_host.rs.
 *   p PREC TEXT             parse (fpscan.c): "BITS USED" (float: 8 hex digits; 40-bit: 10,
 *                           bits 39-0), USED the characters read
 *   f MODE W0 W1 FORMAT     printf of one floating argument through the engine (vformat.c,
 *                           MODE 0: float, 1: 40-bit), then a tab and glibc's snprintf of
 *                           the same value widened exactly to binary64
 *   s PREC BITS             the shortest decimal (shortest.c)
 *   i FORMAT VALUE          printf of one 64-bit integer argument (%lld etc.), then a tab and
 *                           glibc's; "DIFFERS" when the integer-only functions (iprintf.c)
 *                           write another text
 *   n FORMAT                the integer-only snprintf of 65 and 66: text and length
 * FORMAT runs to the end of the line. */
#include <math.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libc.h"

int __sharc_vsniprintf(char *restrict, unsigned, const char *restrict, va_list);

int __sharc_putchar(int c)
{
    return c;
}

static int ours(char *buf, unsigned n, int mode, const char *fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = __sharc_vsnprintf_m(buf, n, fmt, ap, mode);
    va_end(ap);
    return r;
}

static double widen(const struct sc_fp *v)
{
    double m;
    switch (v->cls) {
    case SC_ZERO:
        return v->neg ? -0.0 : 0.0;
    case SC_INF:
        return v->neg ? -INFINITY : INFINITY;
    case SC_NAN:
        return NAN;
    }
    m = ldexp((double)v->m, v->e);
    return v->neg ? -m : m;
}

static int ours_int(char *buf, unsigned n, const char *fmt, ...)
{
    va_list ap;
    int r;
    va_start(ap, fmt);
    r = __sharc_vsniprintf(buf, n, fmt, ap);
    va_end(ap);
    return r;
}

int main(void)
{
    static char line[100000];
    static char out[4096], ref[4096], alt[4096];
    while (fgets(line, sizeof line, stdin)) {
        size_t len = strlen(line);
        if (len && line[len - 1] == '\n')
            line[--len] = 0;
        if (line[0] == 'p') {
            int prec, used;
            struct sc_fp v;
            char *t = line + 2;
            const char *e;
            prec = (int)strtol(t, &t, 10);
            t++;
            e = __sharc_scanfp(t, prec, &v);
            used = (int)(e - t);
            if (prec == 24) {
                printf("%08x %d\n", __sharc_fp_to32(&v), used);
            } else {
                sc_u32 w0, w1;
                __sharc_fp_to40(&v, &w0, &w1);
                printf("%08x%02x %d\n", w1, w0 >> 24, used);
            }
        } else if (line[0] == 'f') {
            char *t = line + 2;
            int mode = (int)strtol(t, &t, 10);
            unsigned w0 = (unsigned)strtoul(t, &t, 16);
            unsigned w1 = (unsigned)strtoul(t, &t, 16);
            struct sc_fp v;
            t++;
            if (mode)
                __sharc_fp_from40(&v, w0, w1);
            else
                __sharc_fp_from32(&v, w0);
            if (mode)
                ours(out, sizeof out, SC_D40, t, w0, w1);
            else
                ours(out, sizeof out, 0, t, w0);
            snprintf(ref, sizeof ref, t, widen(&v));
            printf("%s\t%s\n", out, ref);
        } else if (line[0] == 's') {
            char *t = line + 2;
            int prec = (int)strtol(t, &t, 10);
            unsigned long long bits = strtoull(t, &t, 16);
            struct sc_fp v;
            if (prec == 24)
                __sharc_fp_from32(&v, (sc_u32)bits);
            else
                __sharc_fp_from40(&v, (sc_u32)(bits & 0xff) << 24, (sc_u32)(bits >> 8));
            __sharc_shortest(out, sizeof out, &v);
            printf("%s\n", out);
        } else if (line[0] == 'i') {
            char *t = line + 2;
            long long x = strtoll(t, &t, 10);
            t++;
            ours(out, sizeof out, 0, t, x);
            snprintf(ref, sizeof ref, t, x);
            if (ours_int(alt, sizeof alt, t, x) != (int)strlen(alt) || strcmp(alt, out) != 0)
                strcpy(out, "DIFFERS");
            printf("%s\t%s\n", out, ref);
        } else if (line[0] == 'n') {
            int r = ours_int(out, sizeof out, line + 2, 65, 66);
            printf("%s %d\n", out, r);
        }
    }
    return 0;
}
