// SPDX-License-Identifier: GPL-3.0-or-later
#include "check.h"
#include <initializer_list>
#include <math.h>

namespace {
const unsigned patterns[] = {0u, 0x80000000u, 0x3f800000u, 0xbf800000u, 0x7f800000u, 0xff800000u, 0x7fc00000u, 0x42f6e979u};
float make(unsigned bits) { float x; __builtin_memcpy(&x, &bits, sizeof x); return hide(x); }

__attribute__((noinline)) unsigned relations(float a, float b) {
    unsigned s = 0;
    for (bool r : {a < b, a <= b, a > b, a >= b, a == b, a != b, !(a < b), !(a <= b), !(a > b), !(a >= b)}) s = s * 2 + r;
    return s;
}
__attribute__((noinline)) int route(float a, float b) { if (!(a < b)) return 1; if (a != a) return 2; return 3; }

void comparisons() {
    for (unsigned p : patterns)
        for (unsigned q : patterns) {
            float a = make(p), b = make(q);
            put(relations(a, b)), put(route(a, b));
            put(__builtin_isunordered(a, b)), put(__builtin_islessgreater(a, b));
            put(a < b ? a : b), put(copysignf(a, b));
            put(a == a && b == b ? a * b + 1.f : 0.f);
        }
}

void conversions() {
    for (float x : {0.f, .5f, -.5f, 1.99f, -1.99f, 1e6f, -1e6f, 2147483520.f}) {
        x = hide(x);
        put(int(x)), put((long long)x);
        if (x >= 0) put(unsigned(x));
        put(-x), put(fabsf(x)), put(float(int(x)));
        put(floorf(x)), put(ceilf(x));
    }
    put(unsigned(hide(3e9f)));
    for (int x : {0, 1, -1, 16777217, 2147483647, -2147483647 - 1}) {
        x = hide(x);
        put(float(x)), put(float(unsigned(x))), put(float(x & 1) * .25f);
    }
    double d = hide(1.25); // single precision here, and exact in both
    put(float(d * 2 + 1)), put(int(d * 4));
}

void library() {
    for (float x : {.25f, 1.f, 2.5f}) {
        x = hide(x);
        putRounded(sinf(x)), putRounded(cosf(x)), putRounded(tanhf(x)), putRounded(sqrtf(x));
        putRounded(expf(x)), putRounded(logf(x)), putRounded(log10f(x)), putRounded(powf(x, 1.5f));
        putRounded(fminf(x, 1.f)), putRounded(fmaxf(x, 1.f)), putRounded(1.f / x), putRounded(fmodf(x, .75f));
    }
}

// An interleaved filter bank: states, coefficients and samples by reference.
struct Biquad { float b0, b1, b2, a1, a2, z1 = 0, z2 = 0; float operator()(float x) {
    float y = b0 * x + z1;
    z1 = b1 * x - a1 * y + z2;
    z2 = b2 * x - a2 * y;
    return y;
} };
void filters() {
    Biquad bank[2] = {{.5f, .25f, .125f, -.5f, .25f}, {.25f, .5f, .25f, .125f, .0625f}};
    float block[32];
    for (int i = 0; i < 32; ++i) block[i] = (i * 5 % 16) - 8;
    for (int i = 0; i < 32; i += 2) for (int c = 0; c < 2; ++c) block[i + c] = bank[c](block[i + c]);
    for (float x : block) putRounded(x);
}

Test tests[] = {{"floats: comparisons", comparisons}, {"floats: conversions", conversions},
                {"floats: library", library}, {"floats: filters", filters}};
} // namespace
