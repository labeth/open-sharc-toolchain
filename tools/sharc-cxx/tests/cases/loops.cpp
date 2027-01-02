// SPDX-License-Identifier: GPL-3.0-or-later
// Loops whose addresses and tests are computed in a shorter way than they are written.
#include "check.h"
#include <initializer_list>

namespace loops {
struct Mixer {
    float pad[138], gains[4][8], more[47], now[8];
    Mixer() {
        for (int i = 0; i < 32; ++i) gains[i / 8][i % 8] = (i % 3 - 1) * .5f + i * .125f;
        for (int i = 0; i < 8; ++i) now[i] = float(i + 1);
    }
    void run();
};

// The gains are apart from `now`, which lies far from the start of the object.
#pragma optimize_for_speed
__attribute__((noinline)) void Mixer::run() {
    for (int d = 0; d < 4; ++d) {
        float a = now[0], b = now[1], c = now[2], e = now[3];
        const float *g = gains[d];
        now[0] = (a + b) * g[0];
        now[1] = (a - b) * g[1];
        now[2] = (c + e) * g[2];
        now[3] = (c - e) * g[3];
        now[4] = (a + c) * g[4] + now[5];
    }
}

// A walk that does reach the words it is compared with.
__attribute__((noinline)) void overlap(float *x, int rounds) {
    for (int d = 0; d < rounds; ++d) {
        float a = x[8], b = x[9];
        x[8] = a * x[4 * d];
        x[9] = b * x[4 * d + 1];
        x[10] = a * x[4 * d + 2];
    }
}

// Steps that are known only at run time: one stage of a transform, and all of them.
#pragma optimize_for_speed
__attribute__((noinline)) void stage(float *w, const float *t, int s) {
    int m = 1 << s, half = m >> 1, step = 32 / m;
    for (int j = 0; j < half; ++j) {
        float wr = t[j * step], wi = t[j * step + 1];
        for (int g = j; g < 32; g += m) {
            float *a = &w[2 * g], *b = &w[2 * (g + half)];
            float tr = wr * b[0] - wi * b[1], ti = wr * b[1] + wi * b[0];
            b[0] = a[0] - tr;
            b[1] = a[1] - ti;
            a[0] += tr;
            a[1] += ti;
        }
    }
}

__attribute__((noinline)) int doubling(const int *x, int n) {
    int sum = 0;
    for (int m = 2; m <= n; m <<= 1)
        for (int g = 0; g < n; g += m) sum = sum * 3 + x[g] - x[g + m / 2];
    return sum;
}

__attribute__((noinline)) int strided(const int *x, int from, int to, int step) {
    int sum = 0;
    for (int i = from; i < to; i += step) sum = sum * 5 + x[2 * i] + x[2 * i + 1];
    return sum;
}

// Counters without a sign, up and down.
__attribute__((noinline)) unsigned counted(const int *x) {
    unsigned sum = 0;
    for (unsigned i = 1; i < 20; i += 3) sum = sum * 7 + x[i];
    for (unsigned i = 30; i > 2; i -= 4) sum = sum * 7 + x[i];
    for (unsigned i = 0xfffffff0u; i != 0xfffffffcu; i += 4) sum = sum * 7 + i;
    return sum;
}

// A delay line: the head wraps, the tap behind it too.
struct Line { int length, head, delay; float *data; };
#pragma optimize_for_speed
__attribute__((noinline)) float delayed(Line *lines, int n, float x) {
    for (int i = 0; i < n; ++i) {
        Line &l = lines[i];
        l.data[l.head] = x;
        int tap = l.head - l.delay;
        if (tap < 0) tap += l.length;
        x = l.data[tap] * .5f + x;
        if (++l.head == l.length) l.head = 0;
    }
    return x;
}

// Comparisons beside a difference that overflows.
__attribute__((noinline)) int ordered(int a, int b) {
    int d = int(unsigned(a) - unsigned(b));
    return (a < b) + 2 * (a == b) + 4 * (a > b) + 8 * (a <= b) + 16 * (d < 0) + 32 * (d == 0) + (d & 64);
}

// LLVM finds the reversal of nine bits.
__attribute__((noinline)) unsigned reversed(unsigned x) {
    return (x & 1) << 8 | (x & 2) << 6 | (x & 4) << 4 | (x & 8) << 2 | (x & 16) | (x >> 2 & 8) | (x >> 4 & 4) |
           (x >> 6 & 2) | (x >> 8 & 1);
}

Test test("loops", [] {
    Mixer m;
    m.run();
    for (float x : m.now) put(x);
    float w[64], t[34];
    for (int i = 0; i < 64; ++i) w[i] = float((i * 37) % 23 - 11);
    for (int i = 0; i < 34; ++i) t[i] = (i % 5) * .25f;
    overlap(w, hide(4));
    for (int s = 0; s <= 5; ++s) stage(w, t, s);
    for (float x : w) put(x);
    int x[64];
    for (int i = 0; i < 64; ++i) x[i] = i * i - 50 * i;
    for (int n : {1, 2, 7, 16, 32}) put(doubling(x, n));
    for (int step : {1, 2, 3, 30, 40}) put(strided(x, hide(0), 31, step));
    put(strided(x, 5, hide(5), 1));
    put(counted(x));
    float ring[3][7] = {};
    Line lines[] = {{7, 0, 3, ring[0]}, {5, 4, 4, ring[1]}, {6, 2, 1, ring[2]}};
    for (int i = 0; i < 20; ++i) put(delayed(lines, 3, float(i)));
    const int ends[] = {0, 1, -1, 5, 0x7fffffff, -0x7fffffff - 1};
    for (int a : ends)
        for (int b : ends) put(ordered(hide(a), hide(b)));
    for (unsigned i = 0; i < 512; i += 37) put(reversed(i));
});
} // namespace loops
