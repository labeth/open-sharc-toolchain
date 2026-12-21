// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* strtol, strtoul, atoi, atol (C11 7.22.1.2, 7.22.1.4): bases 0 and 2 to 36, results
 * saturated at the range ends (long is 32 bits); no errno. */
#include "libc.h"

// TRLC-LINKS: REQ-TC-1494
static int digit_value(int c)
{
    if (c >= '0' && c <= '9')
        return c - '0';
    if (c >= 'a' && c <= 'z')
        return c - 'a' + 10;
    if (c >= 'A' && c <= 'Z')
        return c - 'A' + 10;
    return 99;
}

/* The magnitude (saturated at lim + 1, lim + 1 included) and the end of the digits. */
// TRLC-LINKS: REQ-TC-1494
static const char *scan_int(const char *s, int base, int *neg, sc_u32 *mag, int *over)
{
    const char *p = s, *digits;
    sc_u32 v = 0;
    *neg = 0;
    *over = 0;
    while (*p == ' ' || (*p >= '\t' && *p <= '\r'))
        p++;
    if (*p == '+' || *p == '-')
        *neg = *p++ == '-';
    if ((base == 0 || base == 16) && p[0] == '0' && (p[1] | 0x20) == 'x' &&
        digit_value(p[2]) < 16) {
        p += 2;
        base = 16;
    } else if (base == 0) {
        base = p[0] == '0' ? 8 : 10;
    }
    digits = p;
    if (base < 2 || base > 36)
        return s;
    for (; digit_value(*p) < base; p++) {
        sc_u64 w = (sc_u64)v * (sc_u32)base + (sc_u32)digit_value(*p);
        if ((w >> 32) != 0)
            *over = 1;
        else
            v = (sc_u32)w;
    }
    if (p == digits)
        return s;
    *mag = v;
    return p;
}

// TRLC-LINKS: REQ-TC-1494
long strtol(const char *restrict s, char **restrict end, int base)
{
    int neg, over;
    sc_u32 mag = 0, lim;
    const char *p = scan_int(s, base, &neg, &mag, &over);
    if (end)
        *end = (char *)p;
    lim = neg ? 0x80000000u : 0x7FFFFFFFu;
    if (over || mag > lim)
        mag = lim;
    if (!neg || mag == 0)
        return (long)mag;
    return -(long)(mag - 1u) - 1;
}

// TRLC-LINKS: REQ-TC-1494
unsigned long strtoul(const char *restrict s, char **restrict end, int base)
{
    int neg, over;
    sc_u32 mag = 0;
    const char *p = scan_int(s, base, &neg, &mag, &over);
    if (end)
        *end = (char *)p;
    if (over)
        return 0xFFFFFFFFul;
    return neg ? 0u - mag : mag;
}

// TRLC-LINKS: REQ-TC-1494
int atoi(const char *s)
{
    return (int)strtol(s, 0, 10);
}

// TRLC-LINKS: REQ-TC-1494
long atol(const char *s)
{
    return strtol(s, 0, 10);
}
