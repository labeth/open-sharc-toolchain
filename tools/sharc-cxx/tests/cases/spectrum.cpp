// SPDX-License-Identifier: GPL-3.0-or-later
#include "check.h"

namespace spectrum {
struct Spectrum { float pad, bins[16], table[9], power[9]; };

__attribute__((noinline, minsize)) static int reverseIndex(int x, int size) {
    int y = 0;
    for (int bit = 1; bit < size; bit <<= 1) {
        y = (y << 1) | (x & 1);
        x >>= 1;
    }
    return y;
}

__attribute__((noinline, minsize)) int window(float *dst, const float *ring, const float *table,
                                              int origin, int pos) {
    for (int i = 0; i < 4; ++i, ++pos) {
        float x = ring[(origin + pos) & 7];
        float c = table[pos <= 4 ? pos : 8-pos];
        dst[2*pos] = x * (.5f - c*.5f);
        dst[2*pos+1] = 0;
    }
    return pos;
}

static float sharedTable[9];

template<bool shared = false>
__attribute__((noinline)) void unpack(Spectrum *p, int start, int end) {
    const float *table = shared ? sharedTable : p->table;
#pragma clang loop unroll(disable)
    for (int k = start; k < end; ++k) {
        int a = (2*k) & 14, b = (-2*k) & 14;
        float x = p->bins[a], y = p->bins[a+1], z = p->bins[b], w = p->bins[b+1];
        float u = (y+w)*.5f, v = (x-z)*-.5f;
        float c = table[k], s = table[k >= 4 ? k-4 : 4-k];
        float re = (x+z)*.5f + (c*u + v*s), im = (y-w)*.5f + (c*v - s*u);
        p->power[k] = re*re + im*im;
    }
}

struct Stage { bool enabled; float taps[5], state[2][2]; };

__attribute__((noinline)) void cascade(Stage *bank, float *p, int ch) {
#pragma clang loop unroll(disable)
    for (int k = 0; k < 4; ++k) {
        if (!bank[k].enabled) continue;
        float *c = bank[k].taps, *state = bank[k].state[ch];
        float b0 = c[0], b1 = c[1], b2 = c[2], a1 = c[3], a2 = c[4];
        float s1 = state[0], s2 = state[1];
#pragma clang loop unroll(disable)
        for (int i = 0; i < 4; ++i) {
            float x = p[i], y = b0*x + s1;
            s1 = b1*x + a1*y + s2;
            s2 = b2*x + a2*y;
            p[i] = y;
        }
        state[0] = s1;
        state[1] = s2;
    }
}

__attribute__((noinline)) void section(float *p, const float *c, float *state) {
    if (!c) return;
    float b0 = c[0], b1 = c[1], b2 = c[2], a1 = c[3], a2 = c[4];
    float s1 = state[0], s2 = state[1];
#pragma clang loop unroll(disable)
    for (int i = 0; i < 8; ++i) {
        float x = p[i], y = b0*x + s1;
        s1 = b1*x + a1*y + s2;
        s2 = b2*x + a2*y;
        p[i] = y;
    }
    state[0] = s1;
    state[1] = s2;
}

// A hit may change the next iteration's bound through an alias.
__attribute__((noinline, minsize)) float scan(const float *x, int first, const int *last,
                                             float threshold, int *hit) {
    float sum = 0;
    for (int i = first; i <= *last; ++i) {
        float sample = x[i];
        sum += sample;
        if (sample > threshold) *hit = i;
    }
    return sum;
}

struct Window { float table[9], ring[16], out[16]; int frame; };

__attribute__((noinline)) void pack(Window *w, int begin, int end, int r) {
    for (int n = begin; n < end; ++n) {
        int i = 2*n, j = i+1;
        float a = .5f - w->table[i <= 8 ? i : 16-i]*.5f;
        float b = .5f - w->table[j <= 8 ? j : 16-j]*.5f;
        w->out[2*r] = a*w->ring[(w->frame+i)&15];
        w->out[2*r+1] = b*w->ring[(w->frame+j)&15];
        int bit = 4;
        while (r & bit) {
            r ^= bit;
            bit >>= 1;
        }
        r |= bit;
    }
}

__attribute__((noinline, minsize)) int partialStage(float *x, int g, int half, int size, int budget, float c, float s) {
    int stride = 2*half;
    while (g < size && budget != 0) {
        float *a = x + 2*g, *b = x + 2*(g+half);
        float ar = a[0], ai = a[1], br = b[0], bi = b[1];
        float dr = ar-br, di = ai-bi;
        a[0] = ar+br;
        a[1] = ai+bi;
        b[0] = c*dr + s*di;
        b[1] = c*di - s*dr;
        g += stride;
        --budget;
    }
    return g + 100*budget;
}

struct Record { int left, field, right; };
__attribute__((noinline, minsize)) void tick(Record *rows, int *age) {
    for (int i = 0; i < 6; ++i) rows[i].field = 0;
    for (int i = 0; i < 6; ++i)
        if (age[i] < 17) ++age[i];
}

// Returns 73, or the number of the first check that failed.
int run() {
    Record records[6];
    for (int i = 0; i < 6; ++i) records[i] = {i+1, 42, i+8};
    int age[] = {88, -2, 16, 17, 18, 2147483647, 0, 99};
    tick(records, age + 1);
    for (int i = 0; i < 6; ++i)
        if (records[i].left != i+1 || records[i].field || records[i].right != i+8) return 74;
    if (age[0] != 88 || age[1] != -1 || age[2] != 17 || age[3] != 17 ||
        age[4] != 18 || age[5] != 2147483647 || age[6] != 1 || age[7] != 99) return 75;
    Stage bank[4] = {};
    float samples[] = {1,2,-3,5};
    cascade(bank, samples, 0);
    bank[1] = {true, {2,1}, {{7,8},{3,-1}}};
    bank[3] = {true, {-1}, {{9,10},{2,4}}};
    cascade(bank, samples, 1);
    if (samples[0] != -3 || samples[1] != 0 || samples[2] != 4 || samples[3] != -7 ||
        bank[1].state[1][0] != 5 || bank[1].state[0][0] != 7 || bank[3].state[1][1] != 0) return 11;
    Window w = {};
    w.frame = 9;
    for (int i = 0; i < 9; ++i) w.table[i] = 1-2*i;
    for (int i = 0; i < 16; ++i) w.ring[i] = i+1;
    // Ring wraps inside the first pair. Mirror weights 6,7,8,7,6,5
    // land at reversed indices 6,1,5. An empty interval must not write.
    pack(&w, 3, 6, 6);
    pack(&w, 4, 4, 6);
    const float packed[] = {0,0,16,21,0,0,0,0,0,0,24,25,96,7,0,0};
    for (int i = 0; i < 16; ++i) if (w.out[i] != packed[i]) return 3;
    const float x[] = {19, 3, 4, -2, 7, 1, 8};
    int last = 6, hit = -1;
    if (scan(x, 7, &last, 2, &hit) != 0 || hit != -1) return 3;
    if (scan(x, 6, &last, 8, &hit) != 8 || hit != -1) return 4;
    if (scan(x, 1, &last, 4, &hit) != 21 || hit != 6) return 5;
    if (scan(x, 1, &last, 4, &last) != 12 || last != 4) return 6;
    if (scan(x, 1, &last, 2, &last) != 3 || last != 1) return 7;
    if (reverseIndex(0x35, 16) != 10 || reverseIndex(3, 512) != 384 ||
        reverseIndex(-2, 32768) != 16383 || reverseIndex(1, 5) != 4) return 8;
    // Stop mid-stage, then resume at the returned index with spare budget.
    float pairs[] = {5, 7, 2, 3, 1, 6, 3, 1, 4, 2, 6, 5};
    if (partialStage(pairs, 0, 1, 6, 0, 2, 3) != 0 || pairs[0] != 5) return 3;
    int next = partialStage(pairs, 0, 1, 6, 2, 2, 3);
    if (next != 4 || pairs[0] != 7 || pairs[1] != 10 || pairs[2] != 18 || pairs[3] != -1 ||
        pairs[6] != 11 || pairs[7] != 16 || pairs[8] != 4) return 4;
    if (partialStage(pairs, next, 1, 6, 3, 2, 3) != 206 || pairs[10] != -13 || pairs[11] != 0) return 5;

    float block[] = {1,3,-2,0,4,-1,2,5,99}, delays[] = {2,-3}, taps[] = {2,3,-2,-1,.5f};
    section(block, taps, delays);
    const float filtered[] = {4,2,3,-14,27.5f,-24.5f,31.25f,-25.5f,99};
    for (int i = 0; i < 9; ++i) if (block[i] != filtered[i]) return 3;
    if (delays[0] != 52.125f || delays[1] != -22.75f) return 4;
    // The first imaginary store clears ring[7] before the next sample.
    float data[16] = {2, 5, 7, 9, 11, 13, 17, 19, 1, 1, 1, 1, 1, 1, 1, 1};
    float table[] = {1, .5f, 0, -.5f, -1};
    if (window(data, data, table, 3, 3) != 7) return 9;
    const float expected[] = {12.75f, 0, 0, 0, 1.5f, 0, 2.5f, 0};
    for (int i = 0; i < 8; ++i)
        if (data[6+i] != expected[i]) return 10;
    Spectrum spectrum = {};
    for (int i = 0; i < 16; ++i) spectrum.bins[i] = i-6;
    for (int i = 0; i < 9; ++i) spectrum.table[i] = i-3;
    unpack(&spectrum, 1, 1);
    unpack(&spectrum, 3, 9);
    if (spectrum.power[1] || spectrum.power[2] || spectrum.power[3] != 20) return 1;
    unpack(&spectrum, 0, 3);
    const float powers[] = {106,340,50,20,106,160,250,520,986};
    for (int i = 0; i < 9; ++i)
        if (spectrum.power[i] != powers[i]) return 2;
    for (int i = 0; i < 9; ++i) {
        sharedTable[i] = spectrum.table[i];
        spectrum.table[i] = spectrum.power[i] = 0;
    }
    unpack<true>(&spectrum, 1, 9);
    if (spectrum.power[0]) return 11;
    for (int i = 1; i < 9; ++i)
        if (spectrum.power[i] != powers[i]) return 12;
    return 73;
}
Test test("spectrum", [] { put(run()); });
} // namespace spectrum
