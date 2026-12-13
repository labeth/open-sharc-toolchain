// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* nextafterf (C11 7.12.11.3). Steps over the representable floats of a flush-to-zero
 * format (PGR 11-6): the neighbours of zero are +-2^-126, and a step below 2^-126 gives a
 * zero of the starting sign. */
#include "libm.h"

// TRLC-LINKS: REQ-TC-062
float nextafterf(float x, float y)
{
    unsigned ux = libm_asuint(x), uy = libm_asuint(y);
    unsigned ax = ux & 0x7fffffffu;
    if (ax < 0x00800000u) {
        ux &= 0x80000000u;
        ax = 0;
        x = libm_asfloat(ux);
    }
    if ((uy & 0x7fffffffu) < 0x00800000u)
        y = libm_asfloat(uy & 0x80000000u);
    if (x != x || y != y)
        return x + y;
    if (x == y)
        return y;
    if (ax == 0)
        return libm_asfloat((uy & 0x80000000u) | 0x00800000u);
    if ((x < y) == ((ux >> 31) == 0))
        ux++;
    else
        ux--;
    if ((ux & 0x7f800000u) == 0)
        ux &= 0x80000000u;
    return libm_asfloat(ux);
}
