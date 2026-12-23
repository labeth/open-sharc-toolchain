// ENGMODEL-OWNER-UNIT: FU-TC-RT
/* Host test harness for libsharc-rt's libm (docs/libm.md). Built by tests/libmhost/mod.rs with
 * the system cc together with the libm C sources, with SSE arithmetic, no contraction and
 * MXCSR FTZ|DAZ in every thread, so the libm code computes the bits sharc-cc's code computes
 * on the SHARC (round to nearest, flush to zero).
 *
 *   harness sweep NAME LO HI STEP THREADS   unary NAME over the encodings LO..HI (hex)
 *   harness pairs NAME N SEED THREADS       binary NAME over N structured random pairs
 *   harness eval NAME                       stdin: hex argument words; stdout: hex results
 *   harness arith                           stdin: "op a b" (hex); stdout: SSE result
 *
 * sweep and pairs print one line of key=value fields: the largest error in ulps against a
 * binary64 reference read as a real number (glibc), where and how many results were wrong in
 * class (NaN, infinity, zero sign), and the monotonicity and symmetry violations. Under the
 * flush-to-zero convention an exact value below 2^-126 may give 0 or +-2^-126. */
#define _GNU_SOURCE
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <xmmintrin.h>

/* The libm under test defines the same names as glibc's float functions and is linked
 * first; the references are glibc's binary64 functions. */

static void ftz(void)
{
    _mm_setcsr(_mm_getcsr() | 0x8040); /* FTZ (bit 15) | DAZ (bit 6) */
}

static float asf(uint32_t u)
{
    float f;
    memcpy(&f, &u, 4);
    return f;
}
static uint32_t asu(float f)
{
    uint32_t u;
    memcpy(&u, &f, 4);
    return u;
}
/* the hardware reads a subnormal operand as a zero of its sign */
static float daz(float x)
{
    uint32_t u = asu(x);
    return (u & 0x7f800000u) == 0 ? asf(u & 0x80000000u) : x;
}

/* ---- wrappers: every function as float f(float) or float f(float, float) ---- */
static float w_modff_frac(float x) { float i; return modff(x, &i); }
static float w_modff_int(float x) { float i; modff(x, &i); return i; }
static float w_frexpf_m(float x) { int e; return frexpf(x, &e); }
static float w_frexpf_e(float x) { int e; frexpf(x, &e); return (float)e; }
static float w_ilogbf(float x) { return (float)ilogbf(x); }
static float w_lrintf(float x) { return (float)(int)lrintf(x); }
static float w_lroundf(float x) { return (float)(int)lroundf(x); }
static float w_ldexpf(float x, float n) { return ldexpf(x, (int)n); }
static float w_scalbnf(float x, float n) { return scalbnf(x, (int)n); }
/* sqrtf two encodings up: the sweep must report about 2 ulps (tests/libm_host.rs) */
static float w_inject(float x) { uint32_t u = asu(sqrtf(x)); return asf(u + 2); }
static float w_sinf_sc(float x) { float s, c; sincosf(x, &s, &c); return s; }
static float w_cosf_sc(float x) { float s, c; sincosf(x, &s, &c); return c; }

/* ---- references in binary64 ---- */
/* an integer result as the wrapper returns it: saturated to int, as float, zero unsigned */
static double clampl(double r)
{
    if (r != r || r >= 2147483648.0)
        r = 2147483647.0;
    if (r < -2147483648.0)
        r = -2147483648.0;
    return (double)(float)r + 0.0;
}
static double r_modf_frac(double x) { double i; double f = modf(x, &i); return isinf(x) ? copysign(0.0, x) : f; }
static double r_modf_int(double x) { double i; modf(x, &i); return i; }
static double r_frexp_m(double x) { int e; return frexp(x, &e); }
static double r_frexp_e(double x) { int e; frexp(x, &e); return isfinite(x) ? e : 0; }
static double r_ilogb(double x)
{
    if (x == 0 || x != x)
        return -2147483648.0;
    if (isinf(x))
        return 2147483648.0; /* INT_MAX as float */
    return ilogb(x);
}
static double r_lrint(double x) { return clampl(rint(x)); }
static double r_lround(double x) { return clampl(x != x ? x : round(x)); }
static double r_ldexp(double x, double n) { return ldexp(x, (int)n); }
/* zeros ordered: -0 below +0 (fminmax.c) */
static double r_fmin(double x, double y) { return x == 0 && y == 0 ? (signbit(x) ? x : y) : fmin(x, y); }
static double r_fmax(double x, double y) { return x == 0 && y == 0 ? (signbit(x) ? y : x) : fmax(x, y); }
static double r_nextafterf(double x, double y)
{
    /* the flush-to-zero format's neighbours (nextafterf.c) */
    float fx = (float)x, fy = (float)y;
    if (fx != fx || fy != fy)
        return NAN;
    if (fx == fy)
        return fy;
    if (fx == 0)
        return fy > 0 ? 0x1p-126 : -0x1p-126;
    float n = nextafterf(fx, fy); /* glibc, may give a subnormal */
    return fabsf(n) < 0x1p-126f ? copysign(0.0, fx) : n;
}
static double r_rint(double x) { return rint(x); }

/* sin(pi x), cos(pi x) in binary64 with an exact reduction (x mod 2 is exact) */
static double r_sinpi(double x)
{
    double r = fmod(x, 2.0); /* exact */
    if (r == 0)
        return copysign(0.0, x);
    double v = sin(M_PI * r);
    if (r == 1 || r == -1)
        return copysign(0.0, x);
    return v;
}
static double r_cospi(double x)
{
    double r = fmod(fabs(x), 2.0);
    if (r == 0.5 || r == 1.5)
        return 0.0;
    return cos(M_PI * r);
}
/* the C23 functions, declared here for a glibc without them */
float sinpif(float);
float cospif(float);

#ifdef LIBM_FAST
/* the fast tier (<sharc_math.h>, written next to this file by mod.rs); gcc's
 * __builtin_fmin/fmax are the binary64 ones, exact on float arguments */
#include "sharc_math.h"
static double r_sin2pi(double p) { return sin(2 * M_PI * p); }
static double r_cos2pi(double p) { return cos(2 * M_PI * p); }
static double r_recip(double d) { return 1 / d; }
static double r_rsqrt(double d) { return 1 / sqrt(d); }
static double r_softclip(double x)
{
    x = x > 3 ? 3 : x < -3 ? -3 : x;
    return x * (27 + x * x) / (27 + 9 * x * x);
}
static double r_db(double d) { return pow(10, d / 20); }
static double r_g2db(double g) { return 20 * log10(g); }
static double r_mtof(double n) { return 440 * exp2((n - 69) / 12); }
#endif

typedef struct {
    const char *name;
    float (*f1)(float);
    double (*r1)(double);
    float (*f2)(float, float);
    double (*r2)(double, double);
    int sym; /* 1 odd, 2 even */
    int mono; /* 1 increasing, -1 decreasing (over the encodings swept) */
} fn_t;

static const fn_t FNS[] = {
    {"fabsf", fabsf, fabs, 0, 0, 2, 0},
    {"copysignf", 0, 0, copysignf, copysign, 0, 0},
    {"truncf", truncf, trunc, 0, 0, 1, 1},
    {"floorf", floorf, floor, 0, 0, 0, 1},
    {"ceilf", ceilf, ceil, 0, 0, 0, 1},
    {"roundf", roundf, round, 0, 0, 1, 1},
    {"rintf", rintf, r_rint, 0, 0, 1, 1},
    {"nearbyintf", nearbyintf, r_rint, 0, 0, 1, 1},
    {"lrintf", w_lrintf, r_lrint, 0, 0, 0, 1},
    {"lroundf", w_lroundf, r_lround, 0, 0, 0, 1},
    {"modff_frac", w_modff_frac, r_modf_frac, 0, 0, 1, 0},
    {"modff_int", w_modff_int, r_modf_int, 0, 0, 1, 1},
    {"frexpf_m", w_frexpf_m, r_frexp_m, 0, 0, 1, 0},
    {"frexpf_e", w_frexpf_e, r_frexp_e, 0, 0, 2, 0},
    {"logbf", logbf, logb, 0, 0, 2, 0},
    {"ilogbf", w_ilogbf, r_ilogb, 0, 0, 0, 0},
    {"sqrtf", sqrtf, sqrt, 0, 0, 0, 1},
    {"inject_2ulp", w_inject, sqrt, 0, 0, 0, 0},
    {"ldexpf", 0, 0, w_ldexpf, r_ldexp, 0, 0},
    {"scalbnf", 0, 0, w_scalbnf, r_ldexp, 0, 0},
    {"fmodf", 0, 0, fmodf, fmod, 0, 0},
    {"remainderf", 0, 0, remainderf, remainder, 0, 0},
    {"fminf", 0, 0, fminf, r_fmin, 0, 0},
    {"fmaxf", 0, 0, fmaxf, r_fmax, 0, 0},
    {"fdimf", 0, 0, fdimf, fdim, 0, 0},
    {"nextafterf", 0, 0, nextafterf, r_nextafterf, 0, 0},
#ifdef LIBM_FAST
    {"exp2f_fast", exp2f_fast, exp2, 0, 0, 0, 1},
    {"log2f_fast", log2f_fast, log2, 0, 0, 0, 1},
    {"sin2pif_fast", sin2pif_fast, r_sin2pi, 0, 0, 1, 0},
    {"cos2pif_fast", cos2pif_fast, r_cos2pi, 0, 0, 0, 0},
    {"recipf_fast", recipf_fast, r_recip, 0, 0, 1, 0},
    {"rsqrtf_fast", rsqrtf_fast, r_rsqrt, 0, 0, 0, 0},
    {"tanhf_fast", tanhf_fast, tanh, 0, 0, 1, 1},
    {"softclipf_fast", softclipf_fast, r_softclip, 0, 0, 1, 1},
    {"db_to_gainf", db_to_gainf, r_db, 0, 0, 0, 1},
    {"gain_to_dbf", gain_to_dbf, r_g2db, 0, 0, 0, 1},
    {"mtof_fast", mtof_fast, r_mtof, 0, 0, 0, 1},
#endif
#ifdef LIBM_EXP
    {"expf", expf, exp, 0, 0, 0, 1},
    {"exp2f", exp2f, exp2, 0, 0, 0, 1},
    {"exp10f", exp10f, exp10, 0, 0, 0, 1},
    {"expm1f", expm1f, expm1, 0, 0, 0, 1},
#endif
#ifdef LIBM_LOG
    {"logf", logf, log, 0, 0, 0, 1},
    {"log2f", log2f, log2, 0, 0, 0, 1},
    {"log10f", log10f, log10, 0, 0, 0, 1},
    {"log1pf", log1pf, log1p, 0, 0, 0, 1},
#endif
#ifdef LIBM_TRIG
    {"sinf", sinf, sin, 0, 0, 1, 0},
    {"cosf", cosf, cos, 0, 0, 2, 0},
    {"tanf", tanf, tan, 0, 0, 1, 0},
    {"sinpif", sinpif, r_sinpi, 0, 0, 1, 0},
    {"cospif", cospif, r_cospi, 0, 0, 2, 0},
    {"sincosf_sin", w_sinf_sc, sin, 0, 0, 1, 0},
    {"sincosf_cos", w_cosf_sc, cos, 0, 0, 2, 0},
#endif
#ifdef LIBM_INVTRIG
    {"atanf", atanf, atan, 0, 0, 1, 1},
    {"asinf", asinf, asin, 0, 0, 1, 1},
    {"acosf", acosf, acos, 0, 0, 0, -1},
    {"atan2f", 0, 0, atan2f, atan2, 0, 0},
#endif
#ifdef LIBM_HYP
    {"sinhf", sinhf, sinh, 0, 0, 1, 1},
    {"coshf", coshf, cosh, 0, 0, 2, 0},
    {"tanhf", tanhf, tanh, 0, 0, 1, 1},
#endif
#ifdef LIBM_INVHYP
    {"asinhf", asinhf, asinh, 0, 0, 1, 1},
    {"acoshf", acoshf, acosh, 0, 0, 0, 1},
    {"atanhf", atanhf, atanh, 0, 0, 1, 1},
#endif
#ifdef LIBM_POW
    {"powf", 0, 0, powf, pow, 0, 0},
    {"hypotf", 0, 0, hypotf, hypot, 0, 0},
    {"cbrtf", cbrtf, cbrt, 0, 0, 1, 1},
#endif
};

static const fn_t *find(const char *n)
{
    for (size_t i = 0; i < sizeof FNS / sizeof FNS[0]; i++)
        if (!strcmp(FNS[i].name, n))
            return &FNS[i];
    fprintf(stderr, "unknown function %s\n", n);
    exit(2);
}

/* Error of y against the real number r, in ulps of r's binade; HUGE_VAL for a wrong class.
 * Sets *zsign when both are zero with different signs. */
static double ulp_err(float y, double r, int *zsign)
{
    y = daz(y); /* a subnormal result reads as zero too */
    if (r != r)
        return y != y ? 0 : HUGE_VAL;
    if (y != y)
        return HUGE_VAL;
    double a = fabs(r);
    if (a < 0x1p-126) {
        if (y == 0 && r == 0 && !signbit(y) != !signbit(r))
            *zsign = 1;
        if (y == 0 || (fabsf(y) == 0x1p-126f && (r == 0 || !signbit(y) == !signbit(r))))
            return 0;
        return HUGE_VAL;
    }
    if (isinf(y)) {
        /* round to nearest overflows from FLT_MAX + half an ulp */
        return (!signbit(y) == !signbit(r) && a >= 0x1.ffffffp127) ? 0 : HUGE_VAL;
    }
    if (!signbit(y) != !signbit(r) && y != 0)
        return HUGE_VAL;
    if (isinf(r))
        return HUGE_VAL;
    int e;
    frexp(a, &e);
    if (e > 128)
        e = 128;
    return fabs((double)y - r) / ldexp(1.0, e - 24);
}

typedef struct {
    const fn_t *f;
    uint64_t lo, hi, step; /* sweep: encodings; pairs: index range */
    uint64_t seed;
    double max, maxabs, maxrel;
    uint32_t arg, arg2, got;
    double ref;
    uint64_t n, bad, zsign, mono, sym;
} job_t;

static void note(job_t *j, float x, float x2, float y, double r)
{
    int zs = 0;
    double e = ulp_err(y, r, &zs);
    j->n++;
    if (y == y && r == r && !isinf(r) && !isinf(y)) {
        double ae = fabs((double)y - r);
        if (ae > j->maxabs)
            j->maxabs = ae;
        if (r != 0 && ae / fabs(r) > j->maxrel)
            j->maxrel = ae / fabs(r);
    }
    if (zs)
        j->zsign++;
    if (e == HUGE_VAL)
        j->bad++;
    if (e > j->max || (j->max == 0 && j->n == 1)) {
        j->max = e;
        j->arg = asu(x);
        j->arg2 = asu(x2);
        j->got = asu(y);
        j->ref = r;
    }
}

static void *sweep_thread(void *p)
{
    job_t *j = p;
    ftz();
    const fn_t *f = j->f;
    float prev = 0, yprev = 0;
    int have_prev = 0;
    for (uint64_t k = j->lo; k <= j->hi; k += j->step) {
        float xr = asf((uint32_t)k), x = daz(xr);
        float y = daz(f->f1(xr)); /* the function sees the raw encoding, as on the SHARC */
        double r = f->r1((double)x);
        note(j, x, 0, y, r);
        /* monotone along increasing encodings of one sign (decreasing values if negative) */
        if (f->mono && y == y && x == x) {
            if (have_prev && (asu(x) >> 31) == (asu(prev) >> 31)) {
                float yp = yprev;
                int up = (asu(x) >> 31) == 0;
                int dir = up ? f->mono : -f->mono;
                /* the fast tier is monotone up to 2^-21 absolute (rounding noise where the slope is ~0) */
                double tol = strstr(f->name, "_fast") ? 0x1p-21 : 0;
                if (dir > 0 ? y < yp - tol : y > yp + tol)
                    j->mono++;
            }
            prev = x;
            yprev = y;
            have_prev = 1;
        }
        if (f->sym && (asu(x) >> 31) == 0 && x == x) {
            float ym = daz(f->f1(-xr));
            uint32_t want = f->sym == 1 ? asu(y) ^ 0x80000000u : asu(y);
            /* the fast tier is odd up to the sign of a zero result */
            if (y == y && asu(ym) != want && !(y == 0 && ym == 0 && strstr(f->name, "_fast")))
                j->sym++;
        }
        if (k + j->step < k)
            break;
    }
    return 0;
}

static uint64_t rng(uint64_t *s)
{
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    return *s;
}

/* a structured random float: any encoding, a small integer, a value near +-1, or special */
static float rnd_float(uint64_t *s, int intlike)
{
    uint64_t r = rng(s);
    static const float sp[] = {0.0f, -0.0f, 1.0f, -1.0f, INFINITY, -INFINITY, NAN, 0x1p-126f,
                               -0x1p-126f, 0x1.fffffep127f, 2.0f, 0.5f, 3.0f, 1e-30f, 1e30f};
    if (intlike)
        return (float)((int)(r % 601) - 300);
    switch (r % 8) {
    case 0:
        return sp[(r >> 8) % (sizeof sp / sizeof sp[0])];
    case 1:
        return (float)((int)((r >> 8) % 2001) - 1000) * 0.25f;
    case 2:
        return asf((uint32_t)(r >> 16) & 0xbfffffffu) ; /* |x| < 2 binades around 1 */
    default:
        return asf((uint32_t)(r >> 20));
    }
}

static void *pairs_thread(void *p)
{
    job_t *j = p;
    ftz();
    const fn_t *f = j->f;
    uint64_t s = j->seed * 0x9e3779b97f4a7c15ull + j->lo + 1;
    int intlike = !strcmp(f->name, "ldexpf") || !strcmp(f->name, "scalbnf");
    for (uint64_t k = j->lo; k < j->hi; k++) {
        float x = daz(rnd_float(&s, 0));
        float y2 = daz(rnd_float(&s, intlike));
        if (rng(&s) % 4 == 0 && !intlike) /* close arguments */
            y2 = daz(asf(asu(x) + (uint32_t)(rng(&s) % 64) - 32));
        float y = f->f2(x, y2);
        double r = f->r2((double)x, (double)y2);
        note(j, x, y2, y, r);
    }
    return 0;
}

static void report(job_t *js, int nt)
{
    job_t t = js[0];
    for (int i = 1; i < nt; i++) {
        if (js[i].max > t.max) {
            t.max = js[i].max;
            t.arg = js[i].arg;
            t.arg2 = js[i].arg2;
            t.got = js[i].got;
            t.ref = js[i].ref;
        }
        if (js[i].maxabs > t.maxabs)
            t.maxabs = js[i].maxabs;
        if (js[i].maxrel > t.maxrel)
            t.maxrel = js[i].maxrel;
        t.n += js[i].n;
        t.bad += js[i].bad;
        t.zsign += js[i].zsign;
        t.mono += js[i].mono;
        t.sym += js[i].sym;
    }
    printf("max_ulp=%.6f arg=0x%08x arg2=0x%08x got=0x%08x ref=%.17g n=%llu bad=%llu zsign=%llu "
           "mono=%llu sym=%llu abs=%.3e rel=%.3e\n",
           t.max == HUGE_VAL ? 1e30 : t.max, t.arg, t.arg2, t.got, t.ref, (unsigned long long)t.n,
           (unsigned long long)t.bad, (unsigned long long)t.zsign, (unsigned long long)t.mono,
           (unsigned long long)t.sym, t.maxabs, t.maxrel);
}

int main(int argc, char **argv)
{
    ftz();
    if (argc >= 7 && !strcmp(argv[1], "sweep")) {
        const fn_t *f = find(argv[2]);
        uint64_t lo = strtoull(argv[3], 0, 16), hi = strtoull(argv[4], 0, 16);
        uint64_t step = strtoull(argv[5], 0, 0);
        int nt = atoi(argv[6]);
        if (!f->f1 || nt < 1 || nt > 64 || step == 0)
            return 2;
        uint64_t cnt = (hi - lo) / step + 1, per = (cnt + nt - 1) / nt;
        job_t js[64];
        pthread_t th[64];
        int used = 0;
        for (int i = 0; i < nt; i++) {
            uint64_t a = i * per;
            if (a >= cnt)
                break;
            uint64_t b = a + per - 1 < cnt - 1 ? a + per - 1 : cnt - 1;
            memset(&js[i], 0, sizeof js[i]);
            js[i].f = f;
            js[i].lo = lo + a * step;
            js[i].hi = lo + b * step;
            js[i].step = step;
            pthread_create(&th[i], 0, sweep_thread, &js[i]);
            used++;
        }
        for (int i = 0; i < used; i++)
            pthread_join(th[i], 0);
        report(js, used);
        return 0;
    }
    if (argc >= 6 && !strcmp(argv[1], "pairs")) {
        const fn_t *f = find(argv[2]);
        uint64_t n = strtoull(argv[3], 0, 0), seed = strtoull(argv[4], 0, 0);
        int nt = atoi(argv[5]);
        if (!f->f2 || nt < 1 || nt > 64)
            return 2;
        job_t js[64];
        pthread_t th[64];
        for (int i = 0; i < nt; i++) {
            memset(&js[i], 0, sizeof js[i]);
            js[i].f = f;
            js[i].lo = n * i / nt;
            js[i].hi = n * (i + 1) / nt;
            js[i].seed = seed;
            pthread_create(&th[i], 0, pairs_thread, &js[i]);
        }
        for (int i = 0; i < nt; i++)
            pthread_join(th[i], 0);
        report(js, nt);
        return 0;
    }
    if (argc >= 3 && !strcmp(argv[1], "eval")) {
        const fn_t *f = find(argv[2]);
        unsigned a, b;
        char line[128];
        while (fgets(line, sizeof line, stdin)) {
            int k = sscanf(line, "%x %x", &a, &b);
            if (k < 1)
                continue;
            float y = f->f1 ? f->f1(asf(a)) : f->f2(asf(a), asf(b));
            printf("%08x\n", asu(y));
        }
        return 0;
    }
    if (argc >= 2 && !strcmp(argv[1], "arith")) {
        char op[16];
        unsigned a, b;
        while (scanf("%15s %x %x", op, &a, &b) == 3) {
            __m128 x = _mm_set_ss(asf(a)), y = _mm_set_ss(asf(b));
            __m128 v = op[0] == '+'   ? _mm_add_ss(x, y)
                       : op[0] == '-' ? _mm_sub_ss(x, y)
                       : op[0] == '*' ? _mm_mul_ss(x, y)
                       : op[0] == '/' ? _mm_div_ss(x, y)
                                      : _mm_sqrt_ss(x);
            float r = _mm_cvtss_f32(v);
            printf("%08x\n", asu(r));
        }
        return 0;
    }
    fprintf(stderr, "usage: see harness.c\n");
    return 2;
}
