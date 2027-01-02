// SPDX-License-Identifier: GPL-3.0-or-later
#include "check.h"
#include <initializer_list>
#include <stdint.h>

namespace {
const int values[] = {0, 1, -1, 2, -2, 7, -7, 31, 32, 1000, -1000, 65535, 2147483647, -2147483647 - 1, 0x12345678};

void pairs() {
    for (int a : values)
        for (int b : values) {
            a = hide(a), b = hide(b);
            unsigned x = a, y = b;
            put(unsigned(a < b) | unsigned(a <= b) << 1 | unsigned(x < y) << 2 | unsigned(x <= y) << 3 |
                unsigned(a == b) << 4);
            put(x * y - (x ^ y));
            if (b != 0 && !(b == -1 && a == -2147483647 - 1)) {
                put(unsigned(a / b) * 3 + unsigned(a % b));
                put(x / y + x % y);
            }
            put((a >> (y & 31)) ^ (x >> (y & 31)) ^ (x << (y & 31)));
        }
}

// An optimizer makes llvm.fshl, llvm.abs and others of these.
template <class T> __attribute__((noinline)) T rotate(T x, unsigned n) { return x << (n & 31) | x >> (-n & 31); }
__attribute__((noinline)) int magnitude(int x) { return x < 0 ? -x : x; }
__attribute__((noinline)) unsigned saturatingAdd(unsigned a, unsigned b) { return a + b < a ? ~0u : a + b; }
__attribute__((noinline)) int atLeast(int a, int b) { return a > b ? a : b; }
__attribute__((noinline)) unsigned atMost(unsigned a, unsigned b) { return a < b ? a : b; }
__attribute__((noinline)) int bits(unsigned x) {
    int n = 0;
    for (; x; x &= x - 1) ++n;
    return n;
}

void idioms() {
    for (int v : values) {
        unsigned x = hide(v);
        for (unsigned n : {0u, 1u, 13u, 31u, 32u, 33u}) put(rotate(x, hide(n)));
        put(rotate(x, 7));
        put(magnitude(v == -2147483647 - 1 ? 0 : v));
        put(saturatingAdd(x, 0x80000000u));
        put(atLeast(v, -3));
        put(atMost(x, 1000));
        put(bits(x));
        put(__builtin_popcount(x));
        put(__builtin_bswap32(x));
        if (x) {
            put(__builtin_clz(x));
            put(__builtin_ctz(x));
        }
        int sum;
        put(__builtin_add_overflow(int(x), hide(0x70000000), &sum)), put(sum);
        put(__builtin_sub_overflow(int(x), hide(0x70000000), &sum)), put(sum);
        put(__builtin_mul_overflow(int(x), hide(3), &sum)), put(sum);
        unsigned total;
        put(__builtin_add_overflow(x, hide(0xf0000000u), &total)), put(total);
        put(__builtin_sub_overflow(x, hide(5u), &total)), put(total);
        put(__builtin_mul_overflow(x, hide(5u), &total)), put(total);
    }
}

__attribute__((noinline)) int select(long long x) {
    switch (x) {
    case 5: return 1;
    case 0x100000005LL: return 2;
    case -1: return 3;
    default: return 4;
    }
}

void wide() {
    const long long list[] = {0, 1, -1, 3, -3, 0x100000000LL, -0x100000000LL, 0x123456789abcdefLL, 5, 0x100000005LL};
    for (long long a : list) {
        a = hide(a);
        put(select(a));
        put(float(a) == 0x1p32f);
        for (long long b : list) {
            b = hide(b);
            unsigned long long x = a, y = b;
            put(a + b), put(a - b), put(a * b), put(a ^ b);
            put(unsigned(a < b) | unsigned(x < y) << 1 | unsigned(a == b) << 2);
            if (b) put(a / b), put(a % b), put(x / y), put(x % y);
        }
        for (int n : {0, 1, 31, 32, 33, 63}) {
            n = hide(n);
            put(a >> n), put((unsigned long long)a >> n), put((unsigned long long)a << n);
        }
    }
}

__attribute__((noinline)) int branches(int x) {
    switch (x) {
    case 0: return 11;
    case 1: case 2: x += 5; [[fallthrough]];
    case 3: return x * 2;
    case -1: return 7;
    case 1000: return 8;
    }
    return -x;
}
// Two values that change places on one edge of the loop.
__attribute__((noinline)) int exchange(int n) {
    int a = 1, b = 2, c = 3;
    while (n-- > 0) {
        int t = a;
        a = b, b = c, c = t;
    }
    return a * 100 + b * 10 + c;
}
template <int N> __attribute__((noinline)) int narrow(int x) {
    struct { int s : N; unsigned u : N; } f;
    f.s = x & ((1 << (N - 1)) - 1);
    f.u = x;
    return f.s * 1000 + f.u;
}

void flow() {
    for (int i = -2; i < 5; ++i) put(branches(hide(i)));
    put(branches(hide(1000)));
    for (int i = 0; i < 5; ++i) put(exchange(hide(i)));
    for (int v : values) put(narrow<3>(v)), put(narrow<8>(v)), put(narrow<16>(v));
    bool flag = hide(4) > 3;
    flag ^= true, put(flag);
    flag |= hide(2), put(flag);
    put(int(flag) + flag);
    // No comparison of signed with unsigned: an unsigned char does not fit into an int here.
    char c = 'a';
    unsigned char u = hide(65);
    signed char s = -5;
    c += 2, u -= 1, s *= 3;
    put(int(c)), put(int(u)), put(int(s)), put(c == 'c'), put(u < c);
    short h = -3;
    unsigned short w = 70;
    h -= 4;
    put(h * int(w)), put(h < 0), put(int(h) >> 1);
}

int zero, v1 = 41; // names as a compiler makes them for its own variables
unsigned _v3 = 17;
__attribute__((noinline)) int shadowed(int a, int b) { return a * v1 + b * int(_v3) + zero; }
void names() { put(shadowed(hide(3), hide(5))); }

Test tests[] = {{"integers: pairs", pairs}, {"integers: idioms", idioms}, {"integers: wide", wide},
                {"integers: flow", flow}, {"integers: names", names}};
} // namespace
