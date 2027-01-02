// SPDX-License-Identifier: GPL-3.0-or-later
#include "check.h"

namespace planes {
// Keep these stream checks in a separate image to fit ADSP-21371 SRAM.
__attribute__((noinline)) void clear(float *p, int start, int end) {
    do { p[start++] = 0.f; } while (start < end);
}

__attribute__((noinline)) void unpack(float *dst, const float *src) {
    for (int i = 0; i < 7; ++i, src += 3) {
        dst[i] = src[0];
        dst[i+7] = src[1];
        dst[i+14] = src[2];
    }
}

// Returns 73, or the number of the first check that failed.
int run() {
    float frame[21], planar[21];
    for (int i = 0; i < 21; ++i) frame[i] = i + 1;
    unpack(planar, frame);
    for (int ch = 0; ch < 3; ++ch)
        for (int s = 0; s < 7; ++s)
            if (planar[ch*7+s] != frame[s*3+ch]) return 41;
    float guard[] = {1,2,3,4,5,6,7,8};
    clear(guard + 2, -1, 2);
    clear(guard, 5, 3);
    for (int i = 0; i < 8; ++i)
        if (guard[i] != ((i >= 1 && i < 4) || i == 5 ? 0.f : i + 1.f)) return 40;
    return 73;
}
Test test("planes", [] { put(run()); });
} // namespace planes
