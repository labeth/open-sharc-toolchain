// SPDX-License-Identifier: GPL-3.0-or-later
#include "check.h"
#include <builtins.h>

namespace streams {
// Force real, potentially overlapping pointer arguments at the loop boundary.
__attribute__((noinline)) void scale(float *dst, const float *src) {
    for (int i = 0; i < 12; ++i) dst[i] = src[i] * 2.f;
}
__attribute__((noinline)) void split(float *a, float *b, const float *src) {
    for (int i = 0; i < 12; ++i) b[i] = a[i] = src[i] * 2.f;
}
__attribute__((noinline)) void accumulate(float *a, float *b, const float *src) {
    for (int i = 0; i < 12; ++i) {
        a[i] += src[i];
        b[i] += 3.f * src[i];
    }
}
__attribute__((noinline)) static void ramp(float *out, const float *step) {
    float dry = *step - 2.f, wet = 1.f;
#pragma clang loop unroll(disable)
    for (int i = 0; i < 16; ++i) {
        dry += *step;
        wet -= .5f;
        out[i] = dry + wet;
    }
}
__attribute__((noinline)) void difference(float *dst, const float *a, const float *b) {
    for (int i = 0; i < 12; ++i) dst[i] = a[i] - b[i];
}
__attribute__((noinline)) void invert(float *dst, const float *src) {
    for (int i = 0; i < 12; ++i) dst[i] = -src[i];
    dst[12] = src[12] + src[13];
}
__attribute__((noinline)) void clip(float *dst, const float *src) {
    for (int i = 0; i < 12; ++i) dst[i] = fclipf(src[i] * 2.f, 21.f);
}

__attribute__((noinline)) float smooth(float *dst, const float *src, float *state, const float *gain) {
    float y = *state;
    for (int i = 0; i < 12; ++i) {
        y += *gain * (src[i] - y);
        dst[i] = y;
        *state = y;
    }
    return y;
}

__attribute__((noinline)) void limitBlock(float *samples, float bound) {
    for (int i = 0; i < 12; ++i) samples[i] = fclipf(samples[i], bound);
}

__attribute__((noinline)) void pack(float *dst, const float *left, const float *right) {
#pragma clang loop unroll(full)
    for (int i = 0; i < 8; ++i) {
        dst[2*i] = left[i] * .5f;
        dst[2*i+1] = right[i] * .5f;
    }
}

__attribute__((noinline)) void stereo(float *left, float *right) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 12; ++i) {
        left[i] = fclipf(left[i], 3.f) * 2.f;
        right[i] = fclipf(right[i], 4.f) * .5f;
    }
}

template<int N = 12> __attribute__((noinline)) void update(float *dst, const float *src) {
#pragma clang loop unroll(disable)
    for (int i = 1; i <= N; ++i) dst[i] = dst[i] * .5f + src[i] * 2.f;
}

template<int N = 6> __attribute__((noinline)) float dot(const float *a, const float *b) {
    float sum = 3.f;
#pragma clang loop unroll(disable)
    for (int i = 1; i <= N; ++i) sum += a[i] * b[i];
    return sum;
}

__attribute__((noinline)) void rows(float *out, const float *__restrict x, const float *matrix) {
#pragma clang loop unroll(disable)
    for (int i = 0; i < 4; ++i) {
        float sum = out[i];
#pragma clang loop unroll(full)
        for (int j = 0; j < 6; ++j) sum += x[j] * matrix[6*i+j];
        out[i] = sum;
    }
}

__attribute__((noinline)) float energy(const float *a) {
    float sum = 5.f;
#pragma clang loop unroll(disable)
    for (int i = 0; i < 32; ++i) sum += a[i] * a[i];
    return sum;
}

__attribute__((noinline)) void lanes(int *dst, const int *src) {
#pragma clang loop unroll(disable)
    for (int lane = 0; lane < 5; ++lane) {
#pragma clang loop unroll(disable)
        for (int n = 0; n < 7; ++n) dst[8*n+lane] = src[8*n+lane];
    }
#pragma clang loop unroll(disable)
    for (int lane = 0; lane < 5; ++lane) {
#pragma clang loop unroll(disable)
        for (int n = 0; n < 7; ++n) dst[56+8*n+lane] = -17;
    }
    // A varying fill must not reuse the value from the first lane.
#pragma clang loop unroll(disable)
    for (int lane = 0; lane < 5; ++lane) {
#pragma clang loop unroll(disable)
        for (int n = 0; n < 7; ++n) dst[112+8*n+lane] = lane;
    }
}

__attribute__((noinline)) unsigned ringCopy(float *ring, float *linear, unsigned pos) {
    for (int i = 0; i < 12; ++i) {
        ring[pos++] = linear[i];
        if (pos == 16) pos = 0;
    }
    for (int i = 0; i < 12; ++i) {
        linear[i] = ring[pos++];
        if (pos == 16) pos = 0;
    }
    return pos;
}

__attribute__((noinline)) float peak(const float *src, unsigned n, float seed) {
    for (unsigned i = 0; i != n; ++i)
        if (src[i] > seed) seed = src[i];
    return seed;
}

__attribute__((noinline)) float magnitude(const float *src, unsigned n) {
    float best = 0;
    for (unsigned i = 0; i != n; ++i) {
        float x = __builtin_fabsf(src[i]);
        if (x > best) best = x;
    }
    return best;
}

struct DelayLine { float *data; int length, head, delay; };

__attribute__((noinline)) float gather(DelayLine *__restrict lines, float *out) {
    float sum = 3.f;
#pragma clang loop unroll(disable)
    for (int i = 0; i < 8; ++i) {
        int tail = lines[i].head - lines[i].delay;
        if (tail < 0) tail += lines[i].length;
        out[i] = lines[i].data[tail];
        sum += out[i];
    }
    return sum;
}

__attribute__((noinline)) void sumStereo(float *out, const float *src) {
    float left = 3.f, right = -4.f;
#pragma clang loop unroll(disable)
    for (int i = 0; i < 10; i += 2) {
        left += src[i];
        right += src[i+1];
    }
    out[0] = left;
    out[1] = right;
}

__attribute__((noinline, minsize)) void delayRamp(float *ring, const float *in, float *out, int head, int tail,
                                                  float gain, float step) {
    for (int i = 0; i < 8; ++i) {
        ring[head] = in[i];
        gain += step;
        out[i] = ring[tail] * gain;
        if (++head >= 12) head = 0;
        if (++tail >= 12) tail = 0;
    }
}

// Returns 73, or the number of the first check that failed.
int run() {
    // Each wrapped read can see a preceding write into the same ring.
    float ring[] = {1, 2, 4, 8, 16, 32, 64, 128};
    DelayLine lines[] = {{ring,8,0,1}, {ring,8,1,1}, {ring,8,4,1}, {ring,8,0,6},
                         {ring,8,6,1}, {ring,8,1,5}, {ring,8,3,2}, {ring,8,0,2}};
    if (gather(lines, ring) != 595.f || ring[0] != 128 || ring[1] != 128 || ring[2] != 8 ||
        ring[3] != 8 || ring[4] != 32 || ring[5] != 32 || ring[6] != 128 || ring[7] != 128) return 46;
    // The first left sample absorbs both the seed and the following unit.
    float stereoIn[] = {0x1p30f, 2, 1, 5, -0x1p30f, -1, 7, 3, -2, 11};
    sumStereo(stereoIn, stereoIn);
    if (stereoIn[0] != 5.f || stereoIn[1] != 16.f) return 45;
    float samples[] = {-9.f, 0.f, __builtin_bit_cast(float, 0x7fc00000u), 4.f, -7.f, 12.f};
    if (peak(nullptr, 0, -2.f) != -2.f || peak(samples, 1, -10.f) != -9.f ||
        peak(samples, 2, -1.f) != 0.f || peak(samples, 6, -1.f) != 12.f ||
        peak(samples, 5, -1.f) != 4.f || magnitude(samples + 1, 4) != 7.f) return 42;
    volatile unsigned bits = __builtin_bit_cast(unsigned, peak(samples + 1, 1, -0.f));
    if (bits != 0x80000000u) return 41;
    // End exactly at the boundary, then wrap only the writer, only the
    // reader, and both. The zero-delay read must see the current write.
    const int heads[] = {4, 5, 0, 11}, tails[] = {4, 4, 10, 8};
#pragma clang loop unroll(disable)
    for (int delay = 0; delay <= 3; ++delay) {
        float history[13] = {}, block[] = {1,2,3,4,5,6,7,8};
        delayRamp(history, block, block, heads[delay], tails[delay], -1.f, .25f);
        if (history[12] != 0) return 47;
        for (int i = 0; i < 8; ++i) {
            float sample = i < delay ? 0.f : i-delay+1;
            if (block[i] != sample * ((i+1)*.25f-1.f)) return 40;
        }
    }
    int buf[169];
    for (int i = 0; i < 169; ++i) buf[i] = i + 1;
    lanes(buf+1, buf);
    // Each lane reads the previous lane's store. Padding stays untouched.
    for (int i = 0; i < 168; ++i) {
        int lane = i % 8;
        int expected = lane >= 5 ? i + 2 : i < 56 ? i - lane + 1 : i < 112 ? -17 : lane;
        if (buf[i+1] != expected) return 24;
    }
    float data[16], want[16];
    for (int i = 0; i < 12; ++i) data[i] = want[i] = i + 1;
    accumulate(data, want, data);
    for (int i = 0; i < 12; ++i)
        if (data[i] != 2*(i+1) || want[i] != 7*(i+1)) return 45;
    for (unsigned start = 0; start < 16; ++start) {
        for (int i = 0; i < 16; ++i) data[i] = want[i] = i + 1;
        for (int i = 0; i < 12; ++i) want[(start+i)&15] = want[i+1];
        for (int i = 0; i < 12; ++i) want[i+1] = want[(start+12+i)&15];
        if (ringCopy(data, data+1, start) != ((start+24)&15)) return 43;
        for (int i = 0; i < 16; ++i)
            if (data[i] != want[i]) return 44;
    }
    data[0] = 0.f;
    data[2] = 2.f;
    ramp(want, data + 2);
    if (want[15] != 25.f) return 47;
    ramp(data, data + 2);
    // The third write changes the fixed-offset step from 2 to 5.5.
    for (int i = 0; i < 16; ++i)
        if (data[i] != (i < 3 ? 2.5f + 1.5f*i : 5.5f + 5.f*(i-2))) return 42;
    for (int i = 0; i < 16; ++i) data[i] = want[i] = i + 1;
    split(data + 2, data + 1, data);
    for (int i = 0; i < 12; ++i) want[i+1] = want[i+2] = want[i] * 2.f;
    for (int i = 0; i < 16; ++i)
        if (data[i] != want[i]) return 41;
    for (int i = 0; i < 16; ++i) data[i] = want[i] = i + 1;
    pack(data, data + 8, data);
    for (int i = 0; i < 8; ++i) {
        want[2*i] = (i + 9) * .5f;
        want[2*i+1] = want[i] * .5f;
    }
    for (int i = 0; i < 16; ++i)
        if (data[i] != want[i]) return 40;
    for (int i = 0; i < 16; ++i) data[i] = want[i] = i + 1;
    difference(data + 2, data, data + 1);
    for (int i = 2; i < 14; ++i) want[i] = want[i-2] - want[i-1];
    for (int i = 0; i < 16; ++i)
        if (data[i] != want[i]) return 28;
    for (int i = 0; i < 16; ++i) data[i] = i + 1;
    invert(data + 1, data);
    for (int i = 0; i <= 12; ++i)
        if (data[i] != (i % 2 ? -1.f : 1.f)) return 35;
    if (data[13] != 15.f) return 36;
    // Writing the first result changes the coefficient from 0.5 to 1.
    float state = 0.f;
    data[0] = .5f;
    for (int i = 0; i < 12; ++i) want[i] = i + 2;
    if (smooth(data, want, &state, data) != 13.f || state != 13.f || data[0] != 1.f) return 37;
    for (int i = 1; i < 12; ++i)
        if (data[i] != want[i]) return 38;
    for (int i = 0; i < 16; ++i) data[i] = i - 7;
    limitBlock(data + 1, 3.f);
    for (int i = 0; i < 16; ++i) {
        int x = i - 7;
        if (data[i] != (i == 0 || i > 12 ? x : x < -3 ? -3 : x > 3 ? 3 : x)) return 27;
    }
    stereo(data + 1, data);
    if (data[0] != -2.f || data[1] != -2.f || data[6] != -1.f || data[12] != 6.f) return 39;
    for (int i = 0; i < 16; ++i) data[i] = want[i] = i + 1;
    update(data + 1, data);
    for (int i = 2; i < 14; ++i) want[i] = .5f * (i + 1) + 2.f * want[i-1];
    for (int i = 0; i < 16; ++i)
        if (data[i] != want[i]) return 25;
    float a[] = {41, 1, 1, 1, 2, 3, 4};
    float b[] = {13, 0x1p30f, 1, -0x1p30f, 5, -2, 3};
    if (dot(a, b) != 16.f || dot(a, a) != 35.f) return 26;
    float input[66], weights[65];
    for (int i = 0; i < 65; ++i) {
        input[i] = i;
        weights[i] = 1.f;
    }
    if (energy(input + 1) != 11445.f) return 29;
    float out[] = {2, 3, 4, 5};
    rows(out, a + 1, input);
    for (int i = 0; i < 4; ++i)
        if (out[i] != 43 + 73*i) return 31;
    // A separate sum per lane would retain the second term instead of losing it.
    input[1] = 0x1p30f;
    input[3] = -0x1p30f;
    if (dot<64>(input, weights) != 2074.f) return 30;
    for (int i = 0; i < 66; ++i) input[i] = i;
    update<64>(input, weights);
    for (int i = 1; i <= 64; ++i)
        if (input[i] != .5f*i + 2.f) return 32;
    if (input[0] != 0.f || input[65] != 65.f) return 33;
    input[1] = 1.f;
    for (int i = 2; i < 66; ++i) input[i] = 0.f;
    update<64>(input + 1, input);
    if (input[65] != 0x1p64f) return 34;
    for (int limit = 0; limit <= 1; ++limit) {
        for (int offset = -1; offset <= 3; ++offset) {
            for (int i = 0; i < 16; ++i) data[i] = want[i] = i % 2 ? i : -i;
            for (int i = 1; i <= 12; ++i) {
                float y = want[i] + want[i];
                want[i+offset] = !limit ? y : y > 21 ? 21 : y < -21 ? -21 : y;
            }
            if (limit) clip(data+1+offset, data+1);
            else scale(data+1+offset, data+1);
            for (int i = 0; i < 16; ++i)
                if (data[i] != want[i]) return 10*limit + offset + 2;
        }
    }
    return 73;
}
Test test("streams", [] { put(run()); });
} // namespace streams
