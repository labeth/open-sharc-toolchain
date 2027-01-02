// SPDX-License-Identifier: GPL-3.0-or-later
// Each case puts values. check.py compares those of the simulator with those of this computer,
// so a case puts no size, no address and no value that an 8-bit char or a 16-bit short changes.
#pragma once

struct Test {
    const char *name;
    void (*run)();
    Test *next;
    static Test *first;
    Test(const char *name, void (*run)()) : name(name), run(run), next(first) { first = this; }
};

void put(unsigned x);
void put(float x); // its bits; every NaN is the same
inline void put(int x) { put(unsigned(x)); }
inline void put(bool x) { put(unsigned(x)); }
inline void put(long long x) { put(unsigned(x)); put(unsigned(x >> 32)); }
inline void put(unsigned long long x) { put(unsigned(x)); put(unsigned(x >> 32)); }
// A result of the library: equal to about 16 bits.
inline void putRounded(float x) { put(int(x * 4096.f + (x < 0 ? -.5f : .5f))); }

// A value that the compiler cannot know.
template <class T> __attribute__((noinline)) T hide(T x) {
    volatile T y = x;
    return y;
}
