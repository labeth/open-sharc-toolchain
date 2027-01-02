// SPDX-License-Identifier: GPL-3.0-or-later
#include "check.h"
#include <initializer_list>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

// record.c: C reads and writes what C++ made.
struct Record {
    bool on;
    unsigned char kind;
    short level;
    unsigned low : 3, middle : 11, high : 18;
    int negative : 5;
    unsigned : 0;
    unsigned next : 1;
    float gain[2];
    const char *name;
};
extern "C" int record_sum(const Record *r);
extern "C" void record_fill(Record *r, int x);

namespace {
#ifdef __SHARC__
struct Empty {};
static_assert(sizeof(Record) == 9 && offsetof(Record, gain) == 6 && sizeof(Empty) == 1);
static_assert(sizeof(char) == 1 && sizeof(short) == 1 && sizeof(long long) == 2 && sizeof(double) == 1);
static_assert(sizeof "abc" == 4 && sizeof(int[3]) / sizeof(*(int *)0) == 3);
struct alignas(8) Aligned { int x; };
static_assert(alignof(Aligned) == 8 && sizeof(Aligned) == 8);
struct alignas(Aligned) AlsoAligned { int x; };
static_assert(alignof(AlsoAligned) == 8 && alignof(long long) == 1);
#endif

void fields() {
    Record r = {true, 9, -4, 5, 1000, 70000, -3, 1, {1.5f, 2.5f}, "q"};
    put(record_sum(&r));
    for (int x : {0, 1, -1, 12345, -98765}) {
        record_fill(&r, hide(x));
        put(r.on), put(int(r.kind)), put(int(r.level)), put(r.low), put(r.middle), put(r.high);
        put(r.negative), put(r.next), put(r.gain[0]), put(r.gain[1]), put(int(r.name[0]));
        r.middle += 3, r.negative = -r.negative, r.low ^= 5, r.next ^= 1;
        put(record_sum(&r));
    }
}

static const Record packed[2] = {{false, 1, 2, 7, 2047, 1, -16, 0, {3, 4}, "a"}, {true, 3, 4, 0, 1, 262143, 15, 1, {5, 6}, "b"}};
void constants() { put(record_sum(&packed[hide(0)])), put(record_sum(&packed[hide(1)])); }

__attribute__((noinline)) int length(const char *s) { const char *p = s; while (*p) ++p; return p - s; }
void strings() {
    const char *s = "tab\tquote\"back\\slash\x41\101";
    put(length(s));
    for (const char *p = s; *p; ++p) put(int(*p));
    char copy[] = "abc" "def";
    copy[2] = 'X';
    put(length(copy)), put(int(copy[2])), put(int(copy[6]));
    const char *raw = R"x(a\n"(b))x";
    for (; *raw; ++raw) put(int(*raw));
    const char *lines[] = {"", "x", "longer"};
    for (auto *l : lines) put(length(l));
    put('\n' + '\0' + '\'' + '"' + '\x7f' + '\17');
}

struct Block { int a[5]; float b; };
struct Twin { long long wide; int x, y; };
void copies() {
    Block p = {{1, 2, 3, 4, 5}, 6}, q = {};
    memcpy(&q, &p, sizeof q);
    put(q.a[4]), put(q.b);
    memmove(p.a + 1, p.a, 4 * sizeof(int));
    for (int x : p.a) put(x);
    memset(&p, 0, sizeof p);
    put(p.a[1]), put(p.b == 0.f);
    put(memcmp(&p, &q, sizeof p) != 0);
    __builtin_memcpy(&p, &q, sizeof p), put(p.a[4]), put(p.b);
    __builtin_memset(&p.a[3], 0, 2 * sizeof(int)), put(p.a[2]), put(p.a[4]);
    Block blocks[3];
    for (auto &b : blocks) b = q;
    for (auto &b : blocks) put(b.a[2]);
    int all[40];
    for (int &x : all) x = -1;
    for (int &x : all) put(x);
    float f = -1.5f;
    unsigned bits;
    memcpy(&bits, &f, sizeof bits), put(bits);
    union { float f; unsigned u; } pun;
    pun.u = hide(0x40490fdbu), put(pun.f);
    Twin t = {0x1122334455667788LL, 3, 4}, u = hide(1) ? t : Twin{};
    put(u.wide), put(u.x), put(u.y);
}

// Two pointers to unrelated types at one address must be read and written in order.
__attribute__((noinline)) int overlap(int *a, float *b) { *a = 1; *b = 2.f; return *a; }
void aliases() {
    union { int i; float f; } u;
    put(overlap(&u.i, &u.f));
    volatile int port = 3;
    port = port + 1, port = port + port;
    put(int(port));
    volatile struct { int a; unsigned b : 4, c : 4; } flags = {};
    flags.c = 9, flags.b = 5, flags.a = flags.c;
    put(int(flags.a)), put(unsigned(flags.b));
}

// Loops that LLVM likes to turn into distances of pointers.
struct Triple { int a, b, c; };
template <class T> __attribute__((noinline)) int distance(const T *a, const T *b) { return b - a; }
template <class T> __attribute__((noinline)) int count(const T *first, const T *last) {
    int n = 0;
    for (; first != last; ++first) ++n;
    return n;
}
__attribute__((noinline)) int find(const int *p, const int *end, int x) {
    auto *start = p;
    while (p != end && *p != x) ++p;
    return p == end ? -1 : int(p - start);
}
__attribute__((noinline)) void spread(int *out, const int *first, const int *last) {
    while (first < last) *out++ = *first++, *out++ = last - first;
}
__attribute__((noinline)) int backwards(const Triple *t, int n) {
    int s = 0;
    for (const Triple *p = t + n; p-- != t;) s = s * 3 + p->b;
    return s;
}
int matrix[4][3][2];
__attribute__((noinline)) int index(int i, int j, int k) { return matrix[i][j][k] * 2 + (&matrix[i][0][0])[k]; }
void pointers() {
    Triple t[7];
    for (int i = 0; i < 7; ++i) t[i] = {i, i * i, -i};
    put(distance(t, t + 5)), put(distance(t + 5, t)), put(count(t, t + 6)), put(backwards(t, 7));
    int list[10], out[20];
    for (int i = 0; i < 10; ++i) list[i] = i * 7 % 10;
    put(find(list, list + 10, 4)), put(find(list, list + 10, 11));
    spread(out, list + 1, list + 9);
    for (int i = 0; i < 16; ++i) put(out[i]);
    for (int i = 0; i < 24; ++i) (&matrix[0][0][0])[i] = i;
    for (int i = 0; i < 4; ++i) put(index(i, 2 - i % 3, i & 1));
    put(int(&matrix[3][0][0] - &matrix[1][2][1]));
    uintptr_t a = (uintptr_t)&list[1], b = (uintptr_t)&list[7];
    put(unsigned((b - a) / sizeof(int)));
    auto *back = (int *)(a + 2 * sizeof(int));
    put(*back), put(a % sizeof(int) == 0);
    put(unsigned(offsetof(Triple, c) / sizeof(int)));
}

Test tests[] = {{"memory: fields", fields}, {"memory: constants", constants}, {"memory: strings", strings},
                {"memory: copies", copies}, {"memory: aliases", aliases}, {"memory: pointers", pointers}};
} // namespace
