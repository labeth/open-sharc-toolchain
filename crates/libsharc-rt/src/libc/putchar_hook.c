// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The default output hook of printf, puts and putchar: it drops the character. This
 * member is linked only when no input defines __sharc_putchar (archive semantics,
 * sharc_ld::link_lazy), so a program overrides it by defining its own:
 *     int __sharc_putchar(int c) { uart_send(c); return c; }
 * The simulator has no host console to write to. */
#include "libc.h"

// TRLC-LINKS: REQ-TC-1493
int __sharc_putchar(int c)
{
    return c;
}
