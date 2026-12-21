// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* One formatted character into its sink (libc.h): a buffer, the output hook, or only counted. */
#include "libc.h"

// TRLC-LINKS: REQ-TC-1492
void __sharc_put(struct sc_sink *s, int c)
{
    s->n++;
    if (s->kind == SC_HOOK) {
        __sharc_putchar(c);
    } else if (s->kind == SC_UNBOUNDED || (s->kind == SC_BUF && s->p < s->end)) {
        *s->p = (char)c;
        s->p++;
    }
}
