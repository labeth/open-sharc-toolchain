// ENGMODEL-OWNER-UNIT: FU-TC-RT
// The host model of the SHARC 40-bit float for the 40-bit libm tests (docs/libm.md): a C++
// type F40 that stands for __f40 when the library's C sources are built on the host, with
// every operation computed in integers as sir::arith defines it for FMode::EXT (sign, 8-bit
// exponent, 31-bit fraction; one rounding to nearest even per operation; subnormal inputs
// read as zero; results below 2^-126 flush to zero; NaN results are all ones). It is a port
// of sir::arith kept inline so sweeps run at tens of millions of operations per second;
// tests/libm40_host.rs checks it against sir::arith operation by operation and
// tests/libm40_sim.rs checks sir::arith against the simulator.
#ifndef SHARC_F40HOST_HPP
#define SHARC_F40HOST_HPP

#include <cstdint>
#include <cstdio>
#include <cstdlib>

typedef unsigned __int128 f40_u128;

namespace f40m {

const uint64_t MASK = 0xFFFFFFFFFFull;
const uint64_t NAN40 = MASK;

enum Kind { ZERO, INF, NANK, NUM };

struct Un {
    Kind k;
    bool neg;
    int exp;      // unbiased
    uint64_t sig; // hidden bit at bit 31
};

static inline Un unpack(uint64_t v)
{
    Un u;
    u.neg = (v >> 39) & 1;
    int e = (int)((v >> 31) & 0xFF);
    uint64_t f = v & 0x7FFFFFFFull;
    u.exp = e - 127;
    u.sig = f | 0x80000000ull;
    u.k = e == 0 ? ZERO : e == 255 ? (f ? NANK : INF) : NUM;
    return u;
}

static inline uint64_t pack_zero(bool neg) { return (uint64_t)neg << 39; }
static inline uint64_t pack_inf(bool neg) { return pack_zero(neg) | (0xFFull << 31); }

// the exact value sig 2^exp (sig != 0) rounded to 32 significant bits and packed
static inline uint64_t round_pack(bool neg, f40_u128 sig, int exp)
{
    uint64_t hi = (uint64_t)(sig >> 64), lo = (uint64_t)sig;
    int len = hi ? 128 - __builtin_clzll(hi) : 64 - __builtin_clzll(lo);
    uint64_t q;
    int e;
    if (len > 32) {
        int sh = len - 32;
        q = (uint64_t)(sig >> sh);
        f40_u128 rem = sig & (((f40_u128)1 << sh) - 1);
        f40_u128 half = (f40_u128)1 << (sh - 1);
        if (rem > half || (rem == half && (q & 1)))
            q++;
        e = exp + sh;
        if (q >> 32) {
            q >>= 1;
            e++;
        }
    } else {
        q = lo << (32 - len);
        e = exp - (32 - len);
    }
    int unb = e + 31;
    if (unb > 127)
        return pack_inf(neg);
    if (unb < -126)
        return pack_zero(neg);
    return pack_zero(neg) | ((uint64_t)(unb + 127) << 31) | (q & 0x7FFFFFFFull);
}

static inline uint64_t add_un(Un a, Un b)
{
    if (a.k == NUM && b.k == NUM) {
        if (!(a.exp > b.exp || (a.exp == b.exp && a.sig >= b.sig))) {
            Un t = a;
            a = b;
            b = t;
        }
        unsigned d = (unsigned)(a.exp - b.exp);
        f40_u128 sa = (f40_u128)a.sig << 72;
        f40_u128 sb = d <= 72 ? (f40_u128)b.sig << (72 - d) : 1;
        int exp = a.exp - 31 - 72;
        if (a.neg == b.neg)
            return round_pack(a.neg, sa + sb, exp);
        f40_u128 s = sa - sb;
        return s == 0 ? 0 : round_pack(a.neg, s, exp);
    }
    if (a.k == NANK || b.k == NANK)
        return NAN40;
    if (a.k == INF && b.k == INF)
        return a.neg != b.neg ? NAN40 : pack_inf(a.neg);
    if (a.k == INF)
        return pack_inf(a.neg);
    if (b.k == INF)
        return pack_inf(b.neg);
    if (a.k == ZERO && b.k == ZERO)
        return pack_zero(a.neg && b.neg);
    Un n = a.k == NUM ? a : b;
    return pack_zero(n.neg) | ((uint64_t)(n.exp + 127) << 31) | (n.sig & 0x7FFFFFFFull);
}

static inline uint64_t add(uint64_t x, uint64_t y) { return add_un(unpack(x), unpack(y)); }

static inline uint64_t sub(uint64_t x, uint64_t y)
{
    Un b = unpack(y);
    b.neg = !b.neg;
    return add_un(unpack(x), b);
}

static inline uint64_t mul(uint64_t x, uint64_t y)
{
    Un a = unpack(x), b = unpack(y);
    if (a.k == NANK || b.k == NANK)
        return NAN40;
    bool neg = a.neg != b.neg;
    if (a.k == INF || b.k == INF)
        return (a.k == ZERO || b.k == ZERO) ? NAN40 : pack_inf(neg);
    if (a.k == ZERO || b.k == ZERO)
        return pack_zero(neg);
    return round_pack(neg, (f40_u128)(a.sig * b.sig), a.exp + b.exp - 62);
}

static inline uint64_t div(uint64_t x, uint64_t y)
{
    Un a = unpack(x), b = unpack(y);
    if (a.k == NANK || b.k == NANK)
        return NAN40;
    bool neg = a.neg != b.neg;
    if ((a.k == INF && b.k == INF) || (a.k == ZERO && b.k == ZERO))
        return NAN40;
    if (a.k == INF || b.k == ZERO)
        return pack_inf(neg);
    if (a.k == ZERO || b.k == INF)
        return pack_zero(neg);
    f40_u128 n = (f40_u128)a.sig << 64;
    f40_u128 q = n / b.sig;
    f40_u128 sticky = (n % b.sig) != 0;
    return round_pack(neg, (q << 1) | sticky, a.exp - b.exp - 65);
}

static inline f40_u128 isqrt(f40_u128 n)
{
    if (n == 0)
        return 0;
    uint64_t hi = (uint64_t)(n >> 64);
    int len = hi ? 128 - __builtin_clzll(hi) : 64 - __builtin_clzll((uint64_t)n);
    f40_u128 x = (f40_u128)1 << ((len + 1) / 2);
    for (;;) {
        f40_u128 y = (x + n / x) / 2;
        if (y >= x)
            return x;
        x = y;
    }
}

static inline uint64_t sqrt(uint64_t x)
{
    Un a = unpack(x);
    if (a.k == NANK)
        return NAN40;
    if (a.k == ZERO)
        return pack_zero(a.neg);
    if (a.neg)
        return NAN40;
    if (a.k == INF)
        return pack_inf(false);
    f40_u128 s = a.sig;
    int e = a.exp - 31;
    if (e & 1) {
        s <<= 1;
        e -= 1;
    }
    s <<= 80;
    e -= 80;
    f40_u128 r = isqrt(s);
    f40_u128 sticky = r * r != s;
    return round_pack(false, (r << 1) | sticky, e / 2 - 1);
}

static inline uint64_t neg(uint64_t x)
{
    Un a = unpack(x);
    if (a.k == NANK)
        return NAN40;
    if (a.k == ZERO)
        return pack_zero(!a.neg);
    return (x & MASK) ^ (1ull << 39);
}

static inline uint64_t abs(uint64_t x)
{
    Un a = unpack(x);
    if (a.k == NANK)
        return NAN40;
    if (a.k == ZERO)
        return 0;
    return (x & MASK) & ~(1ull << 39);
}

// -1, 0, 1 for less, equal, greater; 2 when unordered
static inline int cmp(uint64_t x, uint64_t y)
{
    Un a = unpack(x), b = unpack(y);
    if (a.k == NANK || b.k == NANK)
        return 2;
    int sa = a.k == ZERO ? 0 : a.neg ? -1 : 1;
    int sb = b.k == ZERO ? 0 : b.neg ? -1 : 1;
    if (sa != sb)
        return sa < sb ? -1 : 1;
    if (sa == 0)
        return 0;
    int64_t ea = a.k == INF ? 1000 : a.exp, eb = b.k == INF ? 1000 : b.exp;
    uint64_t ma = a.k == INF ? 0 : a.sig, mb = b.k == INF ? 0 : b.sig;
    int m = ea != eb ? (ea < eb ? -1 : 1) : ma != mb ? (ma < mb ? -1 : 1) : 0;
    return sa > 0 ? m : -m;
}

// Rn = TRUNC Fx without saturation: toward zero; NaN, infinity and overflow give all ones
static inline uint32_t trunc(uint64_t x)
{
    Un a = unpack(x);
    if (a.k == NANK || a.k == INF)
        return 0xFFFFFFFFu;
    if (a.k == ZERO || a.exp < 0)
        return 0;
    if (a.exp >= 32)
        return 0xFFFFFFFFu;
    uint64_t mag = a.sig >> (31 - a.exp);
    if (!a.neg)
        return mag > 0x7FFFFFFFull ? 0xFFFFFFFFu : (uint32_t)mag;
    return mag > 0x80000000ull ? 0xFFFFFFFFu : (uint32_t)(0 - mag);
}

// Fn = FLOAT Rx: exact (32 significant bits)
static inline uint64_t from_int(int32_t v)
{
    if (v == 0)
        return 0;
    bool n = v < 0;
    uint64_t mag = n ? (uint64_t)(-(int64_t)v) : (uint64_t)v;
    return round_pack(n, mag, 0);
}

// Fn = RND Fx: the value rounded to 24 significant bits (a float in bits 39-8)
static inline uint64_t rnd32(uint64_t x)
{
    Un a = unpack(x);
    if (a.k == NANK)
        return NAN40;
    if (a.k == ZERO)
        return pack_zero(a.neg);
    if (a.k == INF)
        return pack_inf(a.neg);
    uint64_t q = a.sig >> 8, rem = a.sig & 0xFF;
    int e = a.exp;
    if (rem > 0x80 || (rem == 0x80 && (q & 1)))
        q++;
    if (q >> 24) {
        q >>= 1;
        e++;
    }
    if (e > 127)
        return pack_inf(a.neg);
    return pack_zero(a.neg) | ((uint64_t)(e + 127) << 31) | ((q & 0x7FFFFF) << 8);
}

} // namespace f40m

struct F40 {
    uint64_t b;
    F40() = default;
    F40(int v) : b(f40m::from_int(v)) {}
    // a float widens exactly (its bits become bits 39-8)
    F40(float f)
    {
        union {
            float f;
            uint32_t u;
        } v;
        v.f = f;
        b = (uint64_t)v.u << 8;
    }
    // constants with the w suffix: they must be exact in the format (at most 32 significant
    // bits), so the host and cfront agree without a rounding rule
    F40(long double v)
    {
        if (v == 0) {
            b = 0;
            return;
        }
        bool n = v < 0;
        long double a = n ? -v : v;
        int e = 0;
        while (a >= 4294967296.0L) {
            a *= 0.5L;
            e++;
        }
        while (a < 2147483648.0L) {
            a *= 2.0L;
            e--;
        }
        uint64_t q = (uint64_t)a;
        if ((long double)q != a || e + 31 > 127 || e + 31 < -126) {
            fprintf(stderr, "f40host: constant %La is not exact in the 40-bit format\n", v);
            abort();
        }
        b = f40m::round_pack(n, q, e);
    }
    F40(unsigned) = delete;
    F40(double) = delete;
    F40(long) = delete;
    F40(unsigned long) = delete;
    F40(long long) = delete;
    F40(unsigned long long) = delete;
    explicit operator int() const { return (int)f40m::trunc(b); }
    explicit operator float() const
    {
        union {
            float f;
            uint32_t u;
        } v;
        v.u = (uint32_t)(f40m::rnd32(b) >> 8);
        return v.f;
    }
    F40 &operator+=(F40 o)
    {
        b = f40m::add(b, o.b);
        return *this;
    }
    F40 &operator-=(F40 o)
    {
        b = f40m::sub(b, o.b);
        return *this;
    }
    F40 &operator*=(F40 o)
    {
        b = f40m::mul(b, o.b);
        return *this;
    }
};

static inline F40 f40_raw(uint64_t b)
{
    F40 r;
    r.b = b;
    return r;
}
static inline F40 operator+(F40 x, F40 y) { return f40_raw(f40m::add(x.b, y.b)); }
static inline F40 operator-(F40 x, F40 y) { return f40_raw(f40m::sub(x.b, y.b)); }
static inline F40 operator*(F40 x, F40 y) { return f40_raw(f40m::mul(x.b, y.b)); }
static inline F40 operator/(F40 x, F40 y) { return f40_raw(f40m::div(x.b, y.b)); }
static inline F40 operator-(F40 x) { return f40_raw(f40m::neg(x.b)); }
static inline F40 operator+(F40 x) { return x; }
static inline bool operator==(F40 x, F40 y) { return f40m::cmp(x.b, y.b) == 0; }
static inline bool operator!=(F40 x, F40 y) { return f40m::cmp(x.b, y.b) != 0; }
static inline bool operator<(F40 x, F40 y) { return f40m::cmp(x.b, y.b) == -1; }
static inline bool operator>(F40 x, F40 y) { return f40m::cmp(x.b, y.b) == 1; }
static inline bool operator<=(F40 x, F40 y)
{
    int c = f40m::cmp(x.b, y.b);
    return c == -1 || c == 0;
}
static inline bool operator>=(F40 x, F40 y)
{
    int c = f40m::cmp(x.b, y.b);
    return c == 1 || c == 0;
}

// the builtins and the word accessors of libm/f40_core.h
static inline F40 __builtin_fabsf40(F40 x) { return f40_raw(f40m::abs(x.b)); }
static inline F40 __builtin_sqrtf40(F40 x) { return f40_raw(f40m::sqrt(x.b)); }
static inline unsigned lm40_hi(F40 x) { return (unsigned)(x.b >> 8); }
static inline unsigned lm40_lo(F40 x) { return (unsigned)(x.b & 0xFF); }
static inline F40 lm40_make(unsigned hi, unsigned lo)
{
    return f40_raw(((uint64_t)hi << 8) | (lo & 0xFF));
}

#define __f40 F40
#define LIBM_F40_HOST 1

#endif
