// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* sinhf, coshf, tanhf (C11 7.12.5.5, 7.12.5.4, 7.12.5.6). Small |x|: odd minimax
 * polynomials x + x^3 P(x^2) (scripts/libm/fit.py sinh 3 on |x| < 1, tanh 4 on |x| < 0.55).
 * Otherwise from E = e^|x| = y 2^m (exp.c's __sharc_libm_expk, the expf core before
 * scaling): cosh = (E + 1/E)/2, sinh = (E - 1/E)/2 (cancellation at most 1.16 for
 * |x| >= 1), tanh = 1 - 2/(e^2|x| + 1); for |x| >= 9 the 1/E terms are below 2^-25 of the
 * result and cosh, sinh are y 2^(m-1), exact scaling, so they reach FLT_MAX without
 * overflowing early. Measured bounds: docs/libm.md. */
#include "libm.h"

float __sharc_libm_expk(float x, int *m);

// TRLC-LINKS: REQ-TC-062
float coshf(float x)
{
    float a = __builtin_fabsf(x);
    if (a != a)
        return x + x;
    if (a < 0x1p-12f)
        return 1.0f;
    if (a > 90.0f)
        return libm_asfloat(0x7f800000u);
    int m;
    float y = __sharc_libm_expk(a, &m);
    if (a >= 9.0f)
        return libm_scale(y, m - 1);
    float e = libm_scale(y, m);
    return 0.5f * e + 0.5f / e;
}

// TRLC-LINKS: REQ-TC-062
float sinhf(float x)
{
    unsigned sx = libm_asuint(x) & 0x80000000u;
    float a = __builtin_fabsf(x);
    if (a != a)
        return x + x;
    if (a < 0x1p-12f)
        return x; /* sinh x = x (1 + x^2/6) rounds to x; keeps -0 */
    float r;
    if (a < 1.0f) {
        float z = a * a;
        r = a + a * z * (0x1.555556p-3f + z * (0x1.111134p-7f + z * (0x1.9ffe92p-13f + z * 0x1.7a15cep-19f)));
    } else if (a > 90.0f) {
        r = libm_asfloat(0x7f800000u);
    } else {
        int m;
        float y = __sharc_libm_expk(a, &m);
        if (a >= 9.0f) {
            r = libm_scale(y, m - 1);
        } else {
            float e = libm_scale(y, m);
            r = 0.5f * e - 0.5f / e;
        }
    }
    return libm_asfloat(libm_asuint(r) | sx);
}

// TRLC-LINKS: REQ-TC-062
float tanhf(float x)
{
    unsigned sx = libm_asuint(x) & 0x80000000u;
    float a = __builtin_fabsf(x);
    if (a != a)
        return x + x;
    if (a < 0x1p-12f)
        return x;
    float r;
    if (a < 0.55f) {
        float z = a * a;
        r = a + a * z * (-0x1.55554ap-2f + z * (0x1.110d26p-3f + z * (-0x1.b92876p-5f
                + z * (0x1.593cd8p-6f + z * -0x1.9b2f28p-8f))));
    } else if (a >= 9.1f) {
        r = 1.0f; /* 1 - tanh 9.1 < 2^-25 */
    } else {
        int m;
        float y = __sharc_libm_expk(2.0f * a, &m);
        r = 1.0f - 2.0f / (libm_scale(y, m) + 1.0f);
    }
    return libm_asfloat(libm_asuint(r) | sx);
}
