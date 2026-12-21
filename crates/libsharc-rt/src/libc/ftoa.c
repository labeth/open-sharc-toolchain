// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* __sharc_ftoa_shortestf and __sharc_ftoa_shortest40 (<stdio.h>): the shortest decimal that
 * reads back as x (shortest.c), written into buf as snprintf writes; the length it needs. */
#include "libc.h"

// TRLC-LINKS: REQ-TC-1496
int __sharc_ftoa_shortestf(char *buf, unsigned n, float x)
{
    union {
        float f;
        sc_u32 u;
    } b;
    struct sc_fp v;
    b.f = x;
    __sharc_fp_from32(&v, b.u);
    return __sharc_shortest(buf, n, &v);
}

// TRLC-LINKS: REQ-TC-1496
int __sharc_ftoa_shortest40(char *buf, unsigned n, __f40 x)
{
    union {
        __f40 f;
        sc_u32 w[2];
    } b;
    struct sc_fp v;
    b.f = x;
    __sharc_fp_from40(&v, b.w[0], b.w[1]);
    return __sharc_shortest(buf, n, &v);
}
