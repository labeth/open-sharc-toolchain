// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* putchar and puts (C11 7.21.7.3, 7.21.7.9) through the output hook __sharc_putchar, which a
 * program defines to reach its UART or other console (docs/stdio.md). A hook that returns
 * EOF (-1) makes them return EOF. */
#include "libc.h"

// TRLC-LINKS: REQ-TC-1493
int putchar(int c)
{
    return __sharc_putchar(c);
}

// TRLC-LINKS: REQ-TC-1493
int puts(const char *s)
{
    int r = 0;
    for (; *s; s++)
        if (__sharc_putchar(*s) == -1)
            r = -1;
    if (__sharc_putchar('\n') == -1)
        r = -1;
    return r;
}
