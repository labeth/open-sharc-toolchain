// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* fmodf, remainderf (C11 7.12.10.1, 7.12.10.2). Exact. fmodf divides the significands
 * by shift and subtract (binary long division, one quotient bit per step); remainderf
 * reduces modulo 2|y| with fmodf and then by |y| at most twice, ties to an even quotient. */
#include "libm.h"

// TRLC-LINKS: REQ-TC-062
float fmodf(float x, float y)
{
    unsigned ux = libm_asuint(x), uy = libm_asuint(y);
    unsigned sx = ux & 0x80000000u;
    unsigned ax = ux & 0x7fffffffu, ay = uy & 0x7fffffffu;
    if (ax < 0x00800000u)
        ax = 0;
    if (ay < 0x00800000u)
        ay = 0;
    if (ax >= 0x7f800000u || ay == 0 || ay > 0x7f800000u)
        return (x * y) / (x * y); /* NaN */
    if (ax < ay)
        return libm_asfloat(sx | ax); /* includes x = 0 */
    int ex = (int)(ax >> 23), ey = (int)(ay >> 23);
    unsigned mx = (ax & 0x007fffffu) | 0x00800000u;
    unsigned my = (ay & 0x007fffffu) | 0x00800000u;
    for (; ex > ey; ex--) {
        if (mx >= my)
            mx -= my;
        mx <<= 1;
    }
    if (mx >= my)
        mx -= my;
    if (mx == 0)
        return libm_asfloat(sx);
    while (mx < 0x00800000u) {
        mx <<= 1;
        ex--;
    }
    if (ex <= 0)
        return libm_asfloat(sx); /* below 2^-126: flushed */
    return libm_asfloat(sx | ((unsigned)ex << 23) | (mx & 0x007fffffu));
}

// TRLC-LINKS: REQ-TC-062
float remainderf(float x, float y)
{
    unsigned ux = libm_asuint(x), uy = libm_asuint(y);
    unsigned sx = ux & 0x80000000u;
    unsigned ax = ux & 0x7fffffffu, ay = uy & 0x7fffffffu;
    if (ax < 0x00800000u)
        ax = 0;
    if (ay < 0x00800000u)
        ay = 0;
    if (ax >= 0x7f800000u || ay == 0 || ay > 0x7f800000u)
        return (x * y) / (x * y);
    float p = libm_asfloat(ay);
    float r = libm_asfloat(ax);
    if (ay <= 0x7effffffu)
        r = fmodf(r, p + p); /* |r| < 2|y|, same quotient parity information */
    if (ay < 0x01000000u) {
        /* |y| < 2^-125: halving |y| would leave the normal range; compare r + r */
        if (r + r > p) {
            r -= p;
            if (r + r >= p)
                r -= p;
        }
    } else {
        float h = 0.5f * p;
        if (r > h) {
            r -= p;
            if (r >= h)
                r -= p;
        }
    }
    return libm_asfloat(libm_asuint(r) ^ sx);
}
