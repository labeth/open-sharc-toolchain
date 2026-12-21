// ENGMODEL-OWNER-UNIT: FU-TC-RT
// The host harness of the 40-bit libm (docs/libm.md): the library's C sources built as C++
// over the bit-exact model of f40host.hpp, measured against a reference of higher precision.
//
//   harness ops                      model operations from stdin ("op a b", hexadecimal),
//                                    one result per line (tests/libm40_host.rs: against sir)
//   harness eval FN                  FN of the arguments on stdin ("a [b]"), one result per line
//   harness stride FN LO HI STEP     FN over the encodings LO, LO+STEP, ... below HI
//   harness random FN SEED N         FN over N structured random arguments
//   harness hard FN                  FN over its known hard cases
//   harness list FN                  FN over the arguments on stdin ("a [b]"), measured
//
// The reference is the x87 long double function of the system's libm (64 significant bits:
// its error is below 2^-28 ulp of the 40-bit format). With LIBM40_MPFR (the build found
// MPFR) every argument that sets a new largest error and one argument in 256 are computed
// again with MPFR at 192 bits: the reported maximum is the MPFR figure, and `refdiff` is the
// largest difference between the two references' error figures.
#include "f40host.hpp"

#include <cmath>
#include <cstring>
#include <string>
#include <vector>
#ifdef LIBM40_MPFR
#include <mpfr.h>
#endif

typedef long double ld;

F40 __sharc_exp40(F40);
F40 __sharc_exp240(F40);
F40 __sharc_exp1040(F40);
F40 __sharc_expm140(F40);
F40 __sharc_log40(F40);
F40 __sharc_log240(F40);
F40 __sharc_log1040(F40);
F40 __sharc_log1p40(F40);
F40 __sharc_sin40(F40);
F40 __sharc_cos40(F40);
F40 __sharc_tan40(F40);
void __sharc_sincos40(F40, F40 *, F40 *);
F40 __sharc_pow40(F40, F40);
F40 __sharc_cbrt40(F40);
F40 __sharc_hypot40(F40, F40);
F40 __sharc_sqrt40(F40);
F40 __sharc_sinpi40(F40);
F40 __sharc_cospi40(F40);
F40 __sharc_sinh40(F40);
F40 __sharc_cosh40(F40);
F40 __sharc_tanh40(F40);
F40 __sharc_asinh40(F40);
F40 __sharc_acosh40(F40);
F40 __sharc_atanh40(F40);

// ---------------------------------------------------------------- values and encodings

static bool is_nan(uint64_t b) { return ((b >> 31) & 0xFF) == 255 && (b & 0x7FFFFFFF); }
static bool is_inf(uint64_t b) { return ((b >> 31) & 0xFF) == 255 && !(b & 0x7FFFFFFF); }
static bool is_zero(uint64_t b) { return ((b >> 31) & 0xFF) == 0; }
static bool sign(uint64_t b) { return (b >> 39) & 1; }

// the exact value of a 40-bit pattern (subnormal encodings read as zero)
static ld value(uint64_t b)
{
    int e = (int)((b >> 31) & 0xFF);
    if (e == 0)
        return sign(b) ? -0.0L : 0.0L;
    if (e == 255)
        return (b & 0x7FFFFFFF) ? (ld)NAN : sign(b) ? -(ld)INFINITY : (ld)INFINITY;
    ld m = (ld)((b & 0x7FFFFFFF) | 0x80000000ull);
    m = ldexpl(m, e - 127 - 31);
    return sign(b) ? -m : m;
}

static uint64_t encode(bool neg, int exp, uint32_t frac31)
{
    return ((uint64_t)neg << 39) | ((uint64_t)(exp + 127) << 31) | (frac31 & 0x7FFFFFFF);
}

// ---------------------------------------------------------------- the functions

#ifdef LIBM40_MPFR
typedef int (*Mp1)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
typedef int (*Mp2)(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
static int mp_exp2(mpfr_ptr r, mpfr_srcptr x, mpfr_rnd_t m) { return mpfr_exp2(r, x, m); }
static int mp_exp10(mpfr_ptr r, mpfr_srcptr x, mpfr_rnd_t m) { return mpfr_exp10(r, x, m); }
// sin(pi x) and cos(pi x): x modulo 2 is exact, pi has the working precision
static int mp_trigpi(mpfr_ptr r, mpfr_srcptr x, mpfr_rnd_t m, bool cosine)
{
    if (!mpfr_number_p(x)) {
        mpfr_set_nan(r);
        return 0;
    }
    mpfr_t t, pi;
    mpfr_inits2(256, t, pi, (mpfr_ptr)0);
    mpfr_set_ui(t, 2, MPFR_RNDN);
    mpfr_fmod(t, x, t, MPFR_RNDN);
    mpfr_const_pi(pi, MPFR_RNDN);
    mpfr_mul(t, t, pi, MPFR_RNDN);
    int k = cosine ? mpfr_cos(r, t, m) : mpfr_sin(r, t, m);
    mpfr_clears(t, pi, (mpfr_ptr)0);
    return k;
}
static int mp_sinpi(mpfr_ptr r, mpfr_srcptr x, mpfr_rnd_t m) { return mp_trigpi(r, x, m, false); }
static int mp_cospi(mpfr_ptr r, mpfr_srcptr x, mpfr_rnd_t m) { return mp_trigpi(r, x, m, true); }
#define MP(f) , f
#else
#define MP(f)
#endif

static F40 w_sincos_s(F40 x)
{
    F40 s, c;
    __sharc_sincos40(x, &s, &c);
    return s;
}
static F40 w_sincos_c(F40 x)
{
    F40 s, c;
    __sharc_sincos40(x, &s, &c);
    return c;
}
// sin(pi x) and cos(pi x) to long double: the argument modulo 2 and its reflection into
// [-1/4, 1/4] are exact, so the error is that of pi and of sinl and cosl (2^-63). Integers
// give a zero with the sign of x (sinpi), n + 1/2 gives +0 (cospi).
static ld ref_sinpi(ld x)
{
    if (x != x || fabsl(x) == (ld)INFINITY)
        return (ld)NAN;
    const ld pi = 3.14159265358979323846264338327950288L;
    ld r = fmodl(fabsl(x), 2.0L), s = 1;
    if (r >= 1) {
        r -= 1;
        s = -1;
    }
    if (r > 0.5L)
        r = 1 - r;
    ld v = r > 0.25L ? cosl(pi * (0.5L - r)) : sinl(pi * r);
    if (v == 0)
        return copysignl(0.0L, x);
    return copysignl(1.0L, x) * s * v;
}
static ld ref_cospi(ld x)
{
    if (x != x || fabsl(x) == (ld)INFINITY)
        return (ld)NAN;
    const ld pi = 3.14159265358979323846264338327950288L;
    ld r = fmodl(fabsl(x), 2.0L), s = 1;
    if (r > 1)
        r = 2 - r;
    if (r > 0.5L) {
        r = 1 - r;
        s = -1;
    }
    ld v = r > 0.25L ? sinl(pi * (0.5L - r)) : cosl(pi * r);
    return v == 0 ? 0.0L : s * v;
}
static F40 w_sqrt(F40 x) { return __sharc_sqrt40(x); }
static F40 w_inject(F40 x) { return f40_raw(__builtin_sqrtf40(x).b + 2); }

enum { ODD = 1, EVEN = 2, INC = 4, DEC = 8 };

struct Fn {
    const char *name;
    F40 (*f1)(F40);
    F40 (*f2)(F40, F40);
    ld (*r1)(ld);
    ld (*r2)(ld, ld);
    int elo, ehi; // exponents of the arguments a random run draws from
    int flags;
#ifdef LIBM40_MPFR
    Mp1 m1;
    Mp2 m2;
#endif
};

#define U(n, f, r, lo, hi, fl, m) {n, f, nullptr, r, nullptr, lo, hi, fl MP(m) MP(nullptr)}
#define B(n, f, r, lo, hi, fl, m) {n, nullptr, f, nullptr, r, lo, hi, fl MP(nullptr) MP(m)}

static const Fn FNS[] = {
    U("inject_2ulp", w_inject, sqrtl, -4, 4, 0, mpfr_sqrt),
#ifdef LM40_EXP
    U("exp", __sharc_exp40, expl, -34, 7, INC, mpfr_exp),
    U("exp2", __sharc_exp240, exp2l, -34, 8, INC, mp_exp2),
    U("exp10", __sharc_exp1040, exp10l, -34, 6, INC, mp_exp10),
    U("expm1", __sharc_expm140, expm1l, -40, 7, INC, mpfr_expm1),
#endif
#ifdef LM40_LOG
    U("log", __sharc_log40, logl, -126, 127, INC, mpfr_log),
    U("log2", __sharc_log240, log2l, -126, 127, INC, mpfr_log2),
    U("log10", __sharc_log1040, log10l, -126, 127, INC, mpfr_log10),
    U("log1p", __sharc_log1p40, log1pl, -40, 127, INC, mpfr_log1p),
#endif
#ifdef LM40_TRIG
    U("sin", __sharc_sin40, sinl, -34, 127, ODD, mpfr_sin),
    U("cos", __sharc_cos40, cosl, -34, 127, EVEN, mpfr_cos),
    U("tan", __sharc_tan40, tanl, -34, 127, ODD, mpfr_tan),
    U("sincos_s", w_sincos_s, sinl, -34, 127, ODD, mpfr_sin),
    U("sincos_c", w_sincos_c, cosl, -34, 127, EVEN, mpfr_cos),
    U("sinpi", __sharc_sinpi40, ref_sinpi, -40, 33, ODD, mp_sinpi),
    U("cospi", __sharc_cospi40, ref_cospi, -40, 33, EVEN, mp_cospi),
#endif
#ifdef LM40_HYP
    U("sinh", __sharc_sinh40, sinhl, -34, 7, ODD | INC, mpfr_sinh),
    U("cosh", __sharc_cosh40, coshl, -34, 7, EVEN, mpfr_cosh),
    U("tanh", __sharc_tanh40, tanhl, -34, 5, ODD | INC, mpfr_tanh),
#endif
#ifdef LM40_INVHYP
    U("asinh", __sharc_asinh40, asinhl, -34, 127, ODD | INC, mpfr_asinh),
    U("acosh", __sharc_acosh40, acoshl, 0, 127, INC, mpfr_acosh),
    U("atanh", __sharc_atanh40, atanhl, -34, -1, ODD | INC, mpfr_atanh),
#endif
#ifdef LM40_POW
    B("pow", __sharc_pow40, powl, -126, 127, 0, mpfr_pow),
#endif
#ifdef LM40_ROOT
    B("hypot", __sharc_hypot40, hypotl, -126, 127, 0, mpfr_hypot),
    U("cbrt", __sharc_cbrt40, cbrtl, -126, 127, ODD | INC, mpfr_cbrt),
    U("sqrt", w_sqrt, sqrtl, -126, 127, INC, mpfr_sqrt),
#endif
};

static const Fn *find(const char *name)
{
    for (const Fn &f : FNS)
        if (!strcmp(f.name, name))
            return &f;
    fprintf(stderr, "harness: no function %s\n", name);
    exit(2);
}

// ---------------------------------------------------------------- error measure

struct Stats {
    double max_ulp = 0;
    uint64_t arg = 0, arg2 = 0, got = 0;
    ld ref = 0;
    uint64_t n = 0, bad = 0, zsign = 0, mono = 0, sym = 0, tiny = 0, mp = 0;
    double refdiff = 0;
    uint64_t bad_arg = 0, bad_arg2 = 0;
};

static void note_bad(Stats &s, uint64_t a, uint64_t b)
{
    if (!s.bad++) {
        s.bad_arg = a;
        s.bad_arg2 = b;
    }
}

// The error of `got` in ulps of the exact result `ref`, or -1 when the result's class is
// wrong (counted in s). A result whose exact value is below 2^-126 may be a zero or
// +-2^-126 (counted in s.tiny, not measured); one that rounds to infinity may be infinite.
static double ulp_error(Stats &s, uint64_t a, uint64_t b, uint64_t got, ld ref)
{
    if (ref != ref) {
        if (!is_nan(got))
            note_bad(s, a, b);
        return -1;
    }
    if (is_nan(got)) {
        note_bad(s, a, b);
        return -1;
    }
    if (ref == 0) {
        if (!is_zero(got))
            note_bad(s, a, b);
        else if (sign(got) != (bool)std::signbit(ref))
            s.zsign++;
        return -1;
    }
    ld aref = fabsl(ref);
    if (sign(got) != (ref < 0) && !(is_zero(got) && aref < 0x1p-126L)) {
        note_bad(s, a, b);
        return -1;
    }
    if (aref >= 0x1p+128L) { // infinite, or beyond the format
        if (!is_inf(got))
            note_bad(s, a, b);
        return -1;
    }
    if (aref < 0x1p-126L) {
        ld g = fabsl(value(got));
        if (g != 0 && g != 0x1p-126L)
            note_bad(s, a, b);
        s.tiny++;
        return -1;
    }
    int e;
    frexpl(aref, &e); // aref in [2^(e-1), 2^e)
    ld ulp = ldexpl(1.0L, e - 32);
    ld g = is_inf(got) ? 0x1p+128L : fabsl(value(got));
    if (is_inf(got) && aref < 0x1p+127L) {
        note_bad(s, a, b);
        return -1;
    }
    return (double)(fabsl(g - aref) / ulp);
}

#ifdef LIBM40_MPFR
static void mp_set(mpfr_t r, uint64_t b)
{
    int e = (int)((b >> 31) & 0xFF);
    if (e == 0)
        mpfr_set_zero(r, sign(b) ? -1 : 1);
    else if (e == 255 && (b & 0x7FFFFFFF))
        mpfr_set_nan(r);
    else if (e == 255)
        mpfr_set_inf(r, sign(b) ? -1 : 1);
    else {
        mpfr_set_ui_2exp(r, (unsigned long)((b & 0x7FFFFFFF) | 0x80000000ull), e - 127 - 31, MPFR_RNDN);
        if (sign(b))
            mpfr_neg(r, r, MPFR_RNDN);
    }
}

// the error of a finite nonzero `got` against MPFR's value, in ulps of the exact result; -1
// when the result is not a normal number
static double mp_error(const Fn &f, uint64_t a, uint64_t b, uint64_t got)
{
    static mpfr_t x, y, r, g;
    static bool init = false;
    if (!init) {
        mpfr_inits2(192, x, y, r, g, (mpfr_ptr)0);
        init = true;
    }
    mp_set(x, a);
    if (f.m1)
        f.m1(r, x, MPFR_RNDN);
    else {
        mp_set(y, b);
        f.m2(r, x, y, MPFR_RNDN);
    }
    if (!mpfr_number_p(r) || mpfr_zero_p(r))
        return -1;
    mpfr_exp_t e = mpfr_get_exp(r); // |r| in [2^(e-1), 2^e)
    if (e - 1 < -126 || e - 1 > 127)
        return -1;
    if (is_inf(got))
        mpfr_set_ui_2exp(g, 1, 128, MPFR_RNDN);
    else
        mp_set(g, got);
    mpfr_abs(g, g, MPFR_RNDN);
    mpfr_abs(r, r, MPFR_RNDN);
    mpfr_sub(g, g, r, MPFR_RNDN);
    mpfr_abs(g, g, MPFR_RNDN);
    mpfr_mul_2si(g, g, 32 - e, MPFR_RNDN);
    return mpfr_get_d(g, MPFR_RNDN);
}
#endif

static uint64_t call(const Fn &f, uint64_t a, uint64_t b)
{
    return f.f1 ? f.f1(f40_raw(a)).b : f.f2(f40_raw(a), f40_raw(b)).b;
}

static void one(const Fn &f, Stats &s, uint64_t a, uint64_t b)
{
    uint64_t got = call(f, a, b);
    ld ref = f.f1 ? f.r1(value(a)) : f.r2(value(a), value(b));
    s.n++;
    double err = ulp_error(s, a, b, got, ref);
    if (err < 0)
        return;
#ifdef LIBM40_MPFR
    if (err > s.max_ulp - 0x1p-12 || (s.n & 255) == 0) {
        double me = mp_error(f, a, b, got);
        if (me >= 0) {
            s.mp++;
            if (fabs(me - err) > s.refdiff)
                s.refdiff = fabs(me - err);
            err = me;
        }
    }
#endif
    if (err > s.max_ulp) {
        s.max_ulp = err;
        s.arg = a;
        s.arg2 = b;
        s.got = got;
        s.ref = ref;
    }
}

// f(-x) against f(x) for an odd or even function
static void symmetry(const Fn &f, Stats &s, uint64_t a)
{
    uint64_t p = call(f, a, 0), q = call(f, a ^ (1ull << 39), 0);
    if (is_nan(p) && is_nan(q))
        return;
    if (f.flags & EVEN ? p != q : (p ^ (1ull << 39)) != q)
        s.sym++;
}

static void report(const Stats &s)
{
    printf("max_ulp=%.6f arg=%010llx arg2=%010llx got=%010llx ref=%.21Lg n=%llu bad=%llu "
           "bad_arg=%010llx bad_arg2=%010llx zsign=%llu mono=%llu sym=%llu tiny=%llu mp=%llu "
           "refdiff=%.3g\n",
           s.max_ulp, (unsigned long long)s.arg, (unsigned long long)s.arg2,
           (unsigned long long)s.got, s.ref, (unsigned long long)s.n, (unsigned long long)s.bad,
           (unsigned long long)s.bad_arg, (unsigned long long)s.bad_arg2,
           (unsigned long long)s.zsign, (unsigned long long)s.mono, (unsigned long long)s.sym,
           (unsigned long long)s.tiny, (unsigned long long)s.mp, s.refdiff);
}

// ---------------------------------------------------------------- sweeps

// f over the encodings lo, lo + step, ... below hi (unary functions). With step 1 the
// results of a monotone function must not go the wrong way between neighbours.
static void stride(const Fn &f, uint64_t lo, uint64_t hi, uint64_t step)
{
    Stats s;
    bool have = false;
    ld prev = 0;
    for (uint64_t a = lo; a < hi; a += step) {
        one(f, s, a, 0);
        if (step == 1 && (f.flags & (INC | DEC))) {
            uint64_t g = call(f, a, 0);
            // encodings rise in magnitude: a negative argument falls as the encoding rises
            bool rising = !sign(a);
            if (is_nan(g) || is_nan(a)) {
                have = false;
                continue;
            }
            ld v = is_inf(g) ? (sign(g) ? -0x1p+130L : 0x1p+130L) : value(g);
            bool inc = ((f.flags & INC) != 0) == rising;
            if (have && (inc ? v < prev : v > prev))
                s.mono++;
            prev = v;
            have = true;
        }
    }
    report(s);
}

struct Rng {
    uint64_t s;
    uint64_t next()
    {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        return s;
    }
};

// A random argument: mostly an exponent drawn from [elo, ehi] with a random significand
// (a quarter of them with few significant bits or a run of ones); one in 16 any encoding.
static uint64_t arg(Rng &g, int elo, int ehi)
{
    uint64_t r = g.next();
    if ((r & 15) == 0)
        return g.next() & f40m::MASK;
    int e = elo + (int)((r >> 8) % (uint64_t)(ehi - elo + 1));
    uint32_t frac = (uint32_t)(g.next() >> 20) & 0x7FFFFFFF;
    switch ((r >> 4) & 15) {
    case 0:
        frac &= 0x7FFF0000;
        break;
    case 1:
        frac |= 0x0000FFFF;
        break;
    case 2:
        frac = (r >> 40) & 0xFF;
        break;
    case 3:
        frac = 0x7FFFFFFF - ((r >> 40) & 0xFF);
        break;
    }
    return encode((r >> 60) & 1, e, frac);
}

// the second argument of pow for x: mostly one that keeps y log2 x inside the result range
static uint64_t pow_y(Rng &g, uint64_t x)
{
    uint64_t r = g.next();
    ld lx = fabsl(log2l(fabsl(value(x))));
    switch (r & 7) {
    case 0:
        return arg(g, -126, 127);
    case 1: { // an integer
        int n = (int)((r >> 8) % 201) - 100;
        return F40(n).b;
    }
    case 2: { // a half-integer or small rational
        int n = (int)((r >> 8) % 129) - 64;
        return (F40(n) * F40(0.25f)).b;
    }
    default: {
        if (!(lx > 0) || std::isinf(lx))
            return arg(g, -10, 10);
        // |y| up to about 140 / |log2 x|
        ld lim = 140.0L / lx;
        ld u = (ld)(g.next() >> 11) / (ld)(1ull << 53);
        ld y = lim * (r & 8 ? u : u * u * u);
        if (y > 0x1p+120L)
            y = 0x1p+120L;
        int e;
        ld m = frexpl(y, &e);
        if (y == 0 || e - 1 < -126)
            return 0;
        uint32_t q = (uint32_t)(m * 4294967296.0L);
        return encode((r >> 5) & 1, e - 1, q & 0x7FFFFFFF);
    }
    }
}

static void random_run(const Fn &f, uint64_t seed, uint64_t n)
{
    Stats s;
    Rng g{seed * 0x9E3779B97F4A7C15ull + 0x1234567};
    bool pw = !strcmp(f.name, "pow");
    for (uint64_t i = 0; i < n; i++) {
        uint64_t a = arg(g, f.elo, f.ehi), b = 0;
        if (pw) {
            uint64_t r = g.next();
            if ((r & 3) == 0) // x near 1: large exponents matter
                a = encode((r >> 2) & 1 & (r >> 3), (r >> 4) & 1 ? 0 : -1,
                           (r >> 4) & 1 ? (uint32_t)(g.next() >> 44) << ((r >> 8) % 12)
                                        : 0x7FFFFFFF - ((uint32_t)(g.next() >> 44) << ((r >> 8) % 12)));
            else if ((r & 3) == 1)
                a = arg(g, -8, 8);
            b = pow_y(g, a);
        } else if (f.f2) {
            // hypot: the exponents within 40 of each other, most of the time
            b = arg(g, f.elo, f.ehi);
            uint64_t r = g.next();
            if (r & 3) {
                int ea = (int)((a >> 31) & 0xFF) - 127;
                int eb = ea + (int)((r >> 8) % 81) - 40;
                eb = eb < -126 ? -126 : eb > 127 ? 127 : eb;
                b = (b & ~(0xFFull << 31)) | ((uint64_t)(eb + 127) << 31);
            }
        }
        one(f, s, a, b);
        if (f.f1 && (f.flags & (ODD | EVEN)) && (i & 7) == 0)
            symmetry(f, s, a);
    }
    report(s);
}

// ---------------------------------------------------------------- hard cases

static void near(const Fn &f, Stats &s, ld v, int width)
{
    if (!(fabsl(v) >= 0x1p-126L) || !(fabsl(v) < 0x1p+128L))
        return;
    int e;
    ld m = frexpl(fabsl(v), &e);
    uint64_t q = (uint64_t)(m * 4294967296.0L);
    uint64_t base = encode(v < 0, e - 1, (uint32_t)q & 0x7FFFFFFF);
    for (int d = -width; d <= width; d++) {
        uint64_t a = base + (uint64_t)(int64_t)d;
        if (!is_nan(a) && !is_inf(a) && !is_zero(a))
            one(f, s, a, 0);
    }
}

// The hard cases the harness can make itself: for the trigonometric functions the arguments
// next to every multiple of pi/2 below 2^17 (the arguments of each exponent closest to a
// multiple, from the continued fraction, come through `list`); for every function the ends
// of each binade and the neighbourhoods of the constants the functions branch on.
static void hard(const Fn &f)
{
    Stats s;
    std::string n = f.name;
    const ld pio2 = 1.57079632679489661923132169163975144L;
    if (n == "sin" || n == "cos" || n == "tan" || n == "sincos_s" || n == "sincos_c") {
        for (uint64_t k = 1; k < (1u << 17); k++)
            near(f, s, (ld)k * pio2, 1);
        for (int e = -30; e <= 127; e++)
            for (uint32_t fr = 0; fr < 64; fr++)
                one(f, s, encode(false, e, fr * 0x02108421u), 0);
    }
    if (n == "sinpi" || n == "cospi") {
        // around the integers and half-integers, and the multiples of 1/4 up to 2^31
        for (int k = 1; k < 4096; k++)
            near(f, s, (ld)k * 0.25L, 2);
        for (int e = 10; e <= 33; e++)
            for (int k = -8; k <= 8; k++)
                near(f, s, ldexpl(1.0L, e) + (ld)k * 0.25L, 2);
    }
    for (int e = f.elo; e <= f.ehi; e++) {
        for (int d = 0; d < 40; d++) {
            one(f, s, encode(false, e, d), 0);
            one(f, s, encode(true, e, d), 0);
            one(f, s, encode(false, e, 0x7FFFFFFF - d), 0);
            one(f, s, encode(true, e, 0x7FFFFFFF - d), 0);
        }
    }
    // the neighbourhoods of the constants the functions branch on
    static const ld edges[] = {0.25L, 1.0L, 2.0L, 0.5L, 0.75L, 1.5L, 0.78539816339744830962L,
                               88.7228391116729996L, -87.3365447505531430L, 128.0L, -126.0L,
                               38.5318394191601520L, -37.9297794537012580L, 23.0L, 89.0L,
                               1.41421356237309504880L, 0.70710678118654752440L, 10.0L, 1e10L,
                               12.5L, 90.0L, 89.4159862922329449L, 0x1p-17L, 0x1p+20L, 0x1p+29L,
                               0x1p+30L, 0x1p+31L, 0x1p-60L};
    for (ld v : edges)
        for (int sgn = 0; sgn < 2; sgn++)
            near(f, s, sgn ? -v : v, 300);
    report(s);
}

// ---------------------------------------------------------------- stdin modes

static void ops()
{
    char op;
    unsigned long long a, b;
    while (scanf(" %c %llx %llx", &op, &a, &b) == 3) {
        unsigned long long r;
        switch (op) {
        case '+':
            r = f40m::add(a, b);
            break;
        case '-':
            r = f40m::sub(a, b);
            break;
        case '*':
            r = f40m::mul(a, b);
            break;
        case '/':
            r = f40m::div(a, b);
            break;
        case 's':
            r = f40m::sqrt(a);
            break;
        case 'n':
            r = f40m::neg(a);
            break;
        case 'a':
            r = f40m::abs(a);
            break;
        case 't':
            r = f40m::trunc(a);
            break;
        case 'f':
            r = f40m::from_int((int32_t)(uint32_t)a);
            break;
        case 'r':
            r = f40m::rnd32(a);
            break;
        case 'c':
            r = (unsigned)(f40m::cmp(a, b) + 1);
            break;
        // a * b + b and a * a - b: the multiply and add pairs the compiler emits (two roundings)
        case 'm':
            r = f40m::add(f40m::mul(a, b), b);
            break;
        default:
            r = f40m::sub(f40m::mul(a, a), b);
            break;
        }
        printf("%llx\n", r);
    }
}

static void eval(const Fn &f, bool measure)
{
    char line[128];
    Stats s;
    while (fgets(line, sizeof line, stdin)) {
        unsigned long long a = 0, b = 0;
        if (sscanf(line, "%llx %llx", &a, &b) < 1)
            continue;
        if (measure)
            one(f, s, a, b);
        else
            printf("%010llx\n", (unsigned long long)call(f, a, b));
    }
    if (measure)
        report(s);
}

int main(int argc, char **argv)
{
    if (argc >= 2 && !strcmp(argv[1], "ops")) {
        ops();
        return 0;
    }
    if (argc >= 2 && !strcmp(argv[1], "mpfr")) {
#ifdef LIBM40_MPFR
        puts("yes");
#else
        puts("no");
#endif
        return 0;
    }
    if (argc < 3)
        return 2;
    const Fn &f = *find(argv[2]);
    std::string mode = argv[1];
    if (mode == "eval" || mode == "list")
        eval(f, mode == "list");
    else if (mode == "stride" && argc == 6)
        stride(f, strtoull(argv[3], 0, 0), strtoull(argv[4], 0, 0), strtoull(argv[5], 0, 0));
    else if (mode == "random" && argc == 5)
        random_run(f, strtoull(argv[3], 0, 0), strtoull(argv[4], 0, 0));
    else if (mode == "hard")
        hard(f);
    else
        return 2;
    return 0;
}
