// SPDX-License-Identifier: GPL-3.0-or-later
#include "check.h"
#include <string.h>

namespace scatter {
#pragma optimize_for_speed
__attribute__((noinline)) unsigned nextIndex(unsigned index) {
    unsigned bit = 256;
    while (index & bit) {
        index ^= bit;
        bit >>= 1;
    }
    return index | bit;
}

__attribute__((noinline)) void forward(float *dst, const float *src) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 8; ++i) dst[i] = src[i];
}

__attribute__((noinline)) void independent(float *__restrict dst, const float *__restrict src) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 8; ++i) dst[i] = src[i];
}

struct Line { float *data; int length, head, delay; };
struct Banks { int pad; Line lines[3][8]; float gains[3][8]; };

template<int N> __attribute__((always_inline)) inline void swapSamples(Line *lines, float *samples) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < N; ++i) {
        auto &line = lines[i];
        int head = line.head;
        line.data[head] = samples[i];
        int tail = head - line.delay;
        if (tail < 0) tail += line.length;
        samples[i] = line.data[tail];
        line.head = head + 1 == line.length ? 0 : head + 1;
    }
}

template<bool Exchange = false>
__attribute__((noinline)) void transform(float *__restrict p, const float *__restrict gains, int n, Banks *banks = nullptr) {
#pragma clang loop unroll(disable)
    for (int row = 0; row < (Exchange ? 3 : n); ++row) {
        auto *w = Exchange ? banks->gains[row] : gains + 8*row;
        if (Exchange) swapSamples<8>(banks->lines[row], p);
        else forward(p, w);
        float a = p[0], b = p[1], c = p[2], d = p[3], e = p[4], f = p[5], g = p[6], h = p[7];
        auto pair = [](float &x, float &y) { float old = x; x += y; y = old - y; };
        pair(a,b); pair(c,d); pair(e,f); pair(g,h);
        pair(a,c); pair(b,d); pair(e,g); pair(f,h);
        pair(a,e); pair(b,f); pair(c,g); pair(d,h);
        p[0] = a*w[0]; p[1] = b*w[1]; p[2] = c*w[2]; p[3] = d*w[3];
        p[4] = e*w[4]; p[5] = f*w[5]; p[6] = g*w[6]; p[7] = h*w[7];
    }
}
#pragma optimize_as_cmd_line

template<int N, int Step> __attribute__((noinline)) void scale(float (*p)[2], int col, float gain) {
#pragma clang loop unroll(disable)
    for (int i = 0; i != N*Step; i += Step) p[i][col] *= gain;
}

__attribute__((noinline)) void copyRows(float *dst, const float *src, int n) {
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            memcpy(dst + 6*(n*i+j), src + 5*(n*j+i), 5*sizeof(float));
}

struct FilterLine { float *data; int length, head, delay; float state; };

__attribute__((noinline)) void scatter(FilterLine *lines, float *src, float *in, float *coeff, float bias) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 4; ++i) {
        auto &line = lines[i];
        float old = line.state;
        line.state = old + coeff[0] * ((src[i] - bias) - old);
        int pos = line.head;
        line.data[pos] = in[i] + line.state * coeff[1];
        line.head = pos + 1 == line.length ? 0 : pos + 1;
    }
}

__attribute__((noinline)) void interleave(float *dst, const float *src) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 5; ++i) {
        dst[2*i] = src[i];
        dst[2*i+1] = src[11+i];
    }
}

template<bool Pack> __attribute__((noinline)) void transpose(float *__restrict dst, const float *__restrict src) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 10; ++i) {
#pragma clang loop unroll(full)
        for (int j = 0; j < 8; ++j) {
            if (Pack) dst[8*i+j] = src[11*j+i];
            else dst[11*j+i] = src[8*i+j];
        }
    }
}

__attribute__((noinline)) void overlap(float *dst, const float *src) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 10; ++i) {
#pragma clang loop unroll(full)
        for (int j = 0; j < 8; ++j) dst[8*i+j] = src[11*j+i];
    }
}

template<int Offset> __attribute__((noinline)) void mix(float *p) {
    static const float weights[] = {1,2,3,4, -1,1,-1,1};
    float *out = p + Offset;
#pragma clang loop unroll(disable)
    for (int row = 0; row < 4; ++row) {
        float *x = p + 5*row;
        float a = weights[row], b = weights[4+row];
#pragma clang loop unroll(disable)
        for (int i = 0; i < 5; ++i) {
            out[10+i] = x[i] + out[10+i];
            out[i] += a*x[i];
            out[5+i] += b*x[i];
        }
    }
}

template<int Gap> __attribute__((noinline)) void fill(float *p, float value) {
    float *middle = p + 5, *last = middle + 5 + Gap;
#pragma clang loop unroll(disable)
    for (int i = 0; i < 5; ++i) {
        last[i] = value;
        p[i] = value;
        middle[i] = value;
    }
}

__attribute__((noinline)) int totalLength(Line *const *lines, int seed) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 6; ++i)
        if (lines[i]) seed += lines[i]->length;
    return seed;
}

__attribute__((noinline)) void taps(Line *lines, int pos, int length, const int *delay,
                                    const float *gain, float *out) {
    float a = 0, b = 0, c = 0, d = 0, e = 0, f = 0, g = 0, h = 0;
#pragma clang loop unroll(disable)
    for (int ch = 0; ch < 2; ++ch) {
        const float *data = lines[ch].data;
#pragma clang loop unroll(disable)
        for (int i = 0; i < 4; ++i) {
            int start = pos - *delay++;
            if (start < 0) start += length;
            const float *x = data + start;
            float w = *gain++;
            a += w*x[0]; b += w*x[1]; c += w*x[2]; d += w*x[3];
            e += w*x[4]; f += w*x[5]; g += w*x[6]; h += w*x[7];
        }
    }
    out[0] = a; out[1] = b; out[2] = c; out[3] = d;
    out[4] = e; out[5] = f; out[6] = g; out[7] = h;
}

__attribute__((noinline)) void exchange(Line *lines, float *samples) {
    swapSamples<4>(lines, samples);
}

template<bool Reset = false>
__attribute__((noinline)) float blockPeak(const float *p, float peak) {
    if (Reset) peak = 0;
#pragma clang loop unroll(disable)
    for (int i = 0; i < 8; ++i) {
        float sample = __builtin_fabsf(p[i]);
        if (sample > peak) peak = sample;
    }
    return peak;
}

__attribute__((noinline, minsize)) int bounded(int i, int end, unsigned left, volatile int *sum) {
    while (i < end && left) {
        *sum = *sum + i++;
        --left;
    }
    if (i < end) return i;
    *sum = *sum + 1;
    return end;
}

__attribute__((noinline, minsize)) int clearPair(int *a, int *b, int start, int end, int *progress) {
    while (start < end) {
        a[start] = 0;
        b[start] = 0;
        *progress = ++start;
    }
    return start;
}

__attribute__((noinline, minsize)) float stereoPeaks(const float *const *channels) {
    float peaks[2] = {};
    for (int ch = 0; ch < 2; ++ch) {
        const float *samples = channels[ch];
        float p = 0;
        for (int i = 0; i < 8; ++i) {
            float x = __builtin_fabsf(samples[i]);
            if (x > p) p = x;
        }
        peaks[ch] = p;
    }
    return peaks[0] - peaks[1];
}

__attribute__((noinline)) float interpolate(const float *ring, int length, float pos) {
    int i = (int)pos;
    int next = i + 1 < length ? i + 1 : 0;
    float fraction = pos - (float)i;
    float a = ring[i], b = ring[next];
    return a + fraction * (b - a);
}

__attribute__((noinline)) void delayedPair(Line *lines, float **channels) {
    float *left = lines[0].data, *right = lines[1].data;
    float *a = channels[0], *b = channels[1];
    int head = lines[0].head, length = lines[0].length;
#pragma clang loop unroll(disable)
    for (int i = 0; i < 5; ++i) {
        int tap = head - lines[0].delay;
        while (tap < 0) tap += length;
        a[i] = left[tap];
        b[i] = right[tap];
        left[head] += a[i];
        right[head] += b[i];
        if (++head == length) head = 0;
    }
}

__attribute__((noinline)) void butterfly(float *x, const float *table, int stage) {
    int stride = 1 << stage, half = stride >> 1, step = (16 / stride) * 2;
    for (int j = 0; j < half; ++j) {
        int k = j * step;
        float c = table[k], s = table[k >= 8 ? k - 8 : 8 - k];
        for (int i = j; i < 16; i += stride) {
            float *a = x + 2*i, *b = x + 2*(i+half);
            float r = c*b[0] + s*b[1], t = c*b[1] - s*b[0];
            b[0] = a[0] - r;
            b[1] = a[1] - t;
            a[0] += r;
            a[1] += t;
        }
    }
}

__attribute__((noinline)) void stereoGain(float *a, float *b, const float *gain) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 8; ++i) {
        a[i] = *gain * a[i];
        b[i] = *gain * b[i];
    }
}

// Returns 73, or the number of the first check that failed.
int run() {
    // With (1,2) on both sides, the rotated pair is (c+2s,2c-s).
    // Stages 1 and 4 each have one single-trip loop; 5 has zero table step.
    float table[16], x[64];
    for (int i = 0; i < 16; ++i) table[i] = i+1;
    for (int stage = 1; stage <= 5; ++stage) {
        for (int i = 0; i < 64; ++i) x[i] = 1 + (i & 1);
        butterfly(x, table, stage);
        int half = 1 << (stage-1);
        for (int i = 0; i < 32; ++i) {
            int k = (i & (half-1)) * ((16 >> stage) * 2);
            int c = k+1, s = k < 8 ? 9-k : k-7;
            int sign = stage < 5 && i >= 16 ? 0 : (i & half) ? -1 : 1;
            if (x[2*i] != 1 + sign*(c+2*s) || x[2*i+1] != 2 + sign*(2*c-s)) return 46;
        }
    }
    // The second channel overwrites the first before feedback. The tap
    // wraps multiple times, and the write head wraps twice in five frames.
    float l[] = {1, 2, 4}, r[] = {10, 20, 40}, shared[5];
    Line pair[] = {{l, 3, 2, 7}, {r, 3, 2, 7}};
    float *outputs[] = {shared, shared};
    delayedPair(pair, outputs);
    const float tapsExpected[] = {20, 60, 70, 90, 150};
    for (int i = 0; i < 5; ++i) if (shared[i] != tapsExpected[i]) return 44;
    if (l[0] != 211 || l[1] != 72 || l[2] != 114 || r[0] != 220 || r[1] != 90 || r[2] != 150) return 45;
    const float wave[] = {2, -6, 10, 123};
    if (interpolate(wave, 3, 1.25f) != -2 || interpolate(wave, 3, 2.75f) != 4 ||
        interpolate(wave, 1, .5f) != 2) return 71;
    // The first store changes the gain before the other channel reads it.
    float a[] = {2, 1, 1, 1, 1, 1, 1, 3};
    float b[] = {3, 1, 1, 1, 1, 1, 1, 5};
    stereoGain(a, b, a);
    if (a[0] != 4 || b[0] != 12 || a[7] != 12 || b[7] != 20) return 46;
    float packed[80], planes[88] = {};
    for (int i = 0; i < 80; ++i) packed[i] = i + 1;
    transpose<false>(planes, packed);
    for (int j = 0; j < 8; ++j) {
        for (int i = 0; i < 10; ++i) if (planes[11*j+i] != 8*i+j+1) return 40;
        if (planes[11*j+10] != 0) return 41;
    }
    planes[24] = -7;
    transpose<true>(packed, planes);
    for (int i = 0; i < 80; ++i) if (packed[i] != (i == 18 ? -7 : i+1)) return 42;
    // The first store overwrites the next frame's first channel.
    overlap(planes + 1, planes);
    if (planes[9] != 1) return 43;
    int first[] = {1, 2, 3, 4, 5}, second[] = {6, 7, 8, 9, 10};
    if (clearPair(nullptr, nullptr, 3, 2, nullptr) != 3 ||
        clearPair(nullptr, nullptr, 2, 2, nullptr) != 2) return 70;
    // The last progress write must win over a zero to the same word.
    if (clearPair(first, second, 1, 4, second + 3) != 4 || first[0] != 1 || first[1] || first[2] ||
        first[3] || first[4] != 5 || second[0] != 6 || second[1] || second[2] || second[3] != 4 ||
        second[4] != 10) return 71;
    Line aLine{nullptr, 11, 0, 0}, bLine{nullptr, 3, 0, 0};
    Line *slots[] = {nullptr, &aLine, nullptr, &bLine, &aLine, nullptr};
    if (totalLength(slots, -7) != 18) return 69;
    if (nextIndex(0) != 256 || nextIndex(384) != 64 || nextIndex(1023) != 512) return 70;
    float vector[8];
    const float signal[] = {1,2,4,8,16,32,64,128};
    const float other[8] = {-17, 4, -8};
    const float *stereoInput[] = {signal, other};
    if (stereoPeaks(stereoInput) != 111) return 70;
    transform(vector, signal, 1);
    const float expected[] = {255,-170,-612,408,-3600,2400,8640,-5760};
    for (int i = 0; i < 8; ++i) if (vector[i] != expected[i]) return 68;
    Banks banks;
    float cells[3][8];
    for (int i = 0; i < 8; ++i) {
        vector[i] = signal[i];
        banks.gains[0][i] = 1;
        banks.gains[1][i] = 1;
        banks.gains[2][i] = signal[i];
        for (int j = 0; j < 3; ++j) banks.lines[j][i] = {&cells[j][i], 1, 0, 0};
    }
    transform<true>(vector, nullptr, 3, &banks);
    // Two unscaled transforms compose to eight times the identity.
    for (int i = 0; i < 8; ++i)
        if (cells[0][i] != signal[i] || cells[1][i]*signal[i] != expected[i] ||
            cells[2][i] != 8*signal[i] || vector[i] != 8*expected[i]) return 69;
    float lanes[][2] = {{1,2},{3,4},{5,6},{7,8},{9,10},{11,12}};
    scale<4, 1>(lanes, 1, -2.f);
    scale<5, -1>(lanes + 5, 0, .5f);
    const float scaled[] = {1,-4,1.5f,-8,2.5f,-12,3.5f,-16,4.5f,10,5.5f,12};
    for (int i = 0; i < 12; ++i) if (lanes[i/2][i%2] != scaled[i]) return 67;
    int sum = 0;
    if (bounded(-3, 4, 2, &sum) != -1 || sum != -5 ||
        bounded(2, 4, 5, &sum) != 4 || sum != 1 ||
        bounded(6, 4, 1, &sum) != 4 || bounded(1, 4, 0, &sum) != 1 || sum != 2) return 61;
    float rows[24] = {}, input[20];
    for (int i = 0; i < 20; ++i) input[i] = i + 1;
    float right[12], sums[8];
    for (int i = 0; i < 12; ++i) right[i] = 2*(i+1);
    Line channels[] = {{input,8,1,0}, {right,8,1,0}};
    int delays[] = {1,5,1,5,1,5,1,5};
    taps(channels, 1, 8, delays, input, sums);
    for (int i = 0; i < 8; ++i)
        if (sums[i] != 62*(i+1) + 136) return 66;
    float copy[11] = {};
    independent(copy + 1, input);
    for (int i = 1; i <= 8; ++i) if (copy[i] != i) return 62;
    if (copy[9] != 0) return 64;
    // Each store supplies the next load. Reading ahead would retain old samples.
    forward(copy + 2, copy + 1);
    for (int i = 2; i <= 9; ++i) if (copy[i] != 1) return 63;
    if (copy[0] != 0 || copy[10] != 0) return 65;
    copyRows(rows, input, 2);
    for (int i = 0; i < 4; ++i) {
        if (rows[6*i+5] != 0) return 58;
        for (int j = 0; j < 5; ++j)
            if (rows[6*i+j] != 10*(i%2) + 5*(i/2) + j + 1) return 59;
    }
    float peaks[] = {-7, 1, __builtin_bit_cast(float, 0x7fc00000u), 2, -3, 0, 1, -9, 99};
    if (blockPeak<true>(peaks, 10) != 9) return 60;
    if (blockPeak(peaks, 1) != 9 || blockPeak(peaks, 10) != 10) return 56;
    peaks[7] = -1;
    if (blockPeak<true>(peaks, 10) != 7) return 61;
    if (blockPeak(peaks, 1) != 7) return 57;
    float ring[] = {1, 2, 3}, samples[] = {4, 5, 6, 7};
    Line lines[] = {{ring,3,2,0}, {ring,3,0,1}, {ring,3,1,1}, {ring,3,2,1}};
    exchange(lines, samples);
    for (int i = 0; i < 4; ++i)
        if (samples[i] != (i ? i+3 : 4) || lines[i].head != i%3) return 54;
    if (ring[0] != 5 || ring[1] != 6 || ring[2] != 7) return 55;
    float p[35];
    p[15] = 7;
    fill<0>(p, -3.f);
    for (int i = 0; i < 15; ++i)
        if (p[i] != -3.f) return 51;
    if (p[15] != 7) return 52;
    fill<1>(p, 2.f);
    for (int i = 0; i < 16; ++i)
        if (p[i] != (i == 10 ? -3.f : 2.f)) return 53;
    for (int i = 0; i < 35; ++i) p[i] = i+1;
    mix<20>(p);
    for (int i = 0; i < 5; ++i)
        if (p[20+i] != 131+11*i || p[25+i] != 36+i || p[30+i] != 65+5*i) return 49;
    // One word of overlap: the first output becomes the last input.
    mix<19>(p);
    if (p[19] != 130 || p[33] != 80+5+10+15+130) return 50;
    // The second plane has six words of padding before it. Writes to the
    // first plane feed later reads when interleaving in place.
    float data[16];
    for (int i = 0; i < 16; ++i) data[i] = i + 1;
    interleave(data, data);
    const float want[] = {1,12,12,13,12,14,13,15,12,16,11,12,13,14,15,16};
    for (int i = 0; i < 16; ++i)
        if (data[i] != want[i]) return 48;
    // Each write supplies the next filter's input. The third head wraps.
    float src[] = {3, 5, 7, 9}, in[] = {2, 3, 4, 5}, coeff[] = {.5f, 2.f};
    FilterLine filters[] = {{src,4,1,0,2}, {src,4,2,0,1}, {src,4,3,0,0}, {src,4,0,0,-1}};
    scatter(filters, src, in, coeff, 1.f);
    for (int i = 0; i < 4; ++i)
        if (src[(i+1)%4] != 6+3*i || filters[i].state != 2+i || filters[i].head != (i+2)%4) return 47;
    return 73;
}
Test test("scatter", [] { put(run()); });
} // namespace scatter
