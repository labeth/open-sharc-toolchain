#!/usr/bin/env python3
# ENGMODEL-OWNER-UNIT: FU-TC-RT
"""Generates the tables and polynomial coefficients of the 40-bit libm
(crates/libsharc-rt/src/libm/f40_*.c, the __sharc_<name>40 functions).

Standard library only. Values are computed with `decimal` at 80 digits and rounded once to
the 40-bit format (32 significant bits, round to nearest, ties to even) or to binary32.
Polynomials are minimax fits by the Remez exchange algorithm (E. Remez, 1934; see J.-M.
Muller, "Elementary Functions", 3rd ed., chapter 3) run at that precision on a dense grid,
with the coefficients rounded one at a time from the lowest degree and the rest fitted
again after each rounding, so the stated error is the error of the rounded polynomial.
Usage:

    python3 scripts/libm/gen_f40.py exp    # 2^(j/32) hi + lo, reduction constants, e^r, 2^r, 10^r
    python3 scripts/libm/gen_f40.py expm1  # e^x - 1 near zero
    python3 scripts/libm/gen_f40.py log    # log cells: 1/c (8 bits), log c hi + lo; log1p polynomial
    python3 scripts/libm/gen_f40.py trig   # sin and cos polynomials, pi/2 parts, 2/pi words
    python3 scripts/libm/gen_f40.py cbrt   # x^(-1/3) seed polynomial, 2^(-i/3)
    python3 scripts/libm/gen_f40.py hyp    # sinh and tanh near zero
    python3 scripts/libm/gen_f40.py trigworst  # arguments closest to multiples of pi/2 (tests)
    python3 scripts/libm/gen_f40.py all

The output is pasted into the C sources, which name this script and the argument. Each
polynomial is printed with its error bound (log2 of the largest weighted error found on the
grid).
"""
import collections
import decimal
import itertools
import sys
from decimal import Decimal as D
from fractions import Fraction as F

decimal.getcontext().prec = 80


# TRLC-LINKS: REQ-TC-1489
def _normalise(a):
    """a > 0 (Fraction) as (m, e) with a = m 2^e and 1 <= m < 2."""
    e = a.numerator.bit_length() - a.denominator.bit_length()
    m = a / F(2) ** e
    if m < 1:
        m *= 2
        e -= 1
    elif m >= 2:
        m /= 2
        e += 1
    return m, e


# TRLC-LINKS: REQ-TC-1489
def _round_even(m):
    """The Fraction m rounded to the nearest integer, ties to even."""
    q, r = divmod(m.numerator, m.denominator)
    rem = F(r, m.denominator)
    if rem > F(1, 2) or (rem == F(1, 2) and q % 2 == 1):
        q += 1
    return q


# TRLC-LINKS: REQ-TC-1489
def rnd(x, bits):
    """x rounded to `bits` significant bits, nearest even; as a Fraction."""
    x = F(x)
    if x == 0:
        return F(0)
    s = -1 if x < 0 else 1
    a, e = _normalise(abs(x))
    q = _round_even(a * 2 ** (bits - 1))
    return s * F(q) * F(2) ** (e - bits + 1)


# TRLC-LINKS: REQ-TC-1489
def grid(x, k):
    """x rounded to a multiple of 2^-k, nearest even; as a Fraction."""
    return F(_round_even(F(x) * 2**k), 2**k)


# TRLC-LINKS: REQ-TC-1489
def hexf(x, bits, suffix):
    """The C hexadecimal constant of x, which must be exact in `bits` significant bits."""
    x = F(x)
    if x == 0:
        return "0.0" + suffix
    if rnd(x, bits) != x:
        raise ValueError("not exact")
    s = "-" if x < 0 else ""
    m, e = _normalise(abs(x))
    frac = (m - 1) * 2 ** (bits - 1)
    if frac.denominator != 1:
        raise ValueError("not exact")
    digits = -(-(bits - 1) // 4)
    q = frac.numerator << (4 * digits - (bits - 1))
    h = ("%0*x" % (digits, q)).rstrip("0")
    return "%s0x1%sp%+d%s" % (s, "." + h if h else "", e, suffix)


# TRLC-LINKS: REQ-TC-1489
def w(x):
    """x rounded to the 40-bit format, as a C constant with the w suffix."""
    return hexf(rnd(x, 32), 32, "w")


# TRLC-LINKS: REQ-TC-1489
def f(x):
    """x rounded to binary32, as a C float constant."""
    return hexf(rnd(x, 24), 24, "f")


# TRLC-LINKS: REQ-TC-1489
def pi():
    """pi to the context precision (Machin's formula in integers)."""
    prec = decimal.getcontext().prec + 10
    one = 10**prec

    # TRLC-LINKS: REQ-TC-1489
    def atan_inv(n):
        t = one // n
        s, k, sign = t, 1, 1
        while t:
            t //= n * n
            k += 2
            sign = -sign
            s += sign * (t // k)
        return s

    return D(4 * (4 * atan_inv(5) - atan_inv(239))) / D(one)


# TRLC-LINKS: REQ-TC-1489
def series(x, term):
    """sum of term(n) x^n over n >= 0 until the terms vanish at the context precision."""
    x = D(x)
    s, p, n = D(0), D(1), 0
    eps = D(10) ** -(decimal.getcontext().prec - 5)
    while True:
        t = term(n)
        if t is None:
            return s
        a = D(t.numerator) / D(t.denominator) * p
        s += a
        if n > 4 and abs(a) <= eps * abs(s):
            return s
        p *= x
        n += 1


# TRLC-LINKS: REQ-TC-1489
def fact(n):
    r = 1
    for k in range(2, n + 1):
        r *= k
    return r


# TRLC-LINKS: REQ-TC-1489
def eliminate(m, c):
    """One step of Gaussian elimination with partial pivoting on the augmented matrix m:
    clears column c below the diagonal."""
    n = len(m)
    p = max(range(c, n), key=lambda r: abs(m[r][c]))
    m[c], m[p] = m[p], m[c]
    for r in range(c + 1, n):
        q = m[r][c] / m[c][c]
        m[r] = [m[r][k] - q * m[c][k] for k in range(n + 1)]


# TRLC-LINKS: REQ-TC-1489
def solve(a, b):
    """The solution of the linear system a x = b (lists of Decimal), Gaussian elimination
    with partial pivoting."""
    n = len(b)
    m = [[*row, b[i]] for i, row in enumerate(a)]
    for c in range(n):
        eliminate(m, c)
    x = [D(0)] * n
    for r in range(n - 1, -1, -1):
        x[r] = (m[r][n] - sum(m[r][k] * x[k] for k in range(r + 1, n))) / m[r][r]
    return x


# TRLC-LINKS: REQ-TC-1489
def horner(c, x):
    r = D(0)
    for a in reversed(c):
        r = r * x + a
    return r


# TRLC-LINKS: REQ-TC-1489
def cheb_grid(lo, hi, n):
    """n points of [lo, hi], denser at the ends, without zero."""
    half, mid = (D(hi) - D(lo)) / 2, (D(hi) + D(lo)) / 2
    p = pi()
    pts = []
    for k in range(n):
        # cos via the series (decimal has no cosine)
        t = p * D(2 * k + 1) / D(2 * n)
        c = series(t * t, lambda j: F((-1) ** j, fact(2 * j)))
        x = mid - half * c
        if x != 0:
            pts.append(x)
    return pts


# A function g to fit on [lo, hi] under the weight wt, and its values on a grid.
Curve = collections.namedtuple("Curve", "g wt lo hi")
Samples = collections.namedtuple("Samples", "pts g wt")


# TRLC-LINKS: REQ-TC-1489
def extrema(err):
    """The index of one extremum per run of constant sign of err."""
    ext, cur = [], 0
    for i in range(1, len(err)):
        if (err[i] >= 0) != (err[cur] >= 0):
            ext.append(max(range(cur, i), key=lambda j: abs(err[j])))
            cur = i
    ext.append(max(range(cur, len(err)), key=lambda j: abs(err[j])))
    return ext


# TRLC-LINKS: REQ-TC-1489
def best_window(ext, err, n):
    """The n + 1 consecutive extrema with the largest smallest error."""
    if len(ext) <= n + 1:
        return ext
    s = max(range(len(ext) - n), key=lambda s: min(abs(err[j]) for j in ext[s:s + n + 1]))
    return ext[s:s + n + 1]


# TRLC-LINKS: REQ-TC-1489
def levelled(smp, ref, n):
    """The polynomial of n coefficients whose weighted error alternates with one size on
    the reference points, and its weighted error on every point."""
    a = [[smp.pts[i] ** j for j in range(n)] + [D((-1) ** k) / smp.wt[i]] for k, i in enumerate(ref)]
    c = solve(a, [smp.g[i] for i in ref])[:n]
    err = [smp.wt[i] * (smp.g[i] - horner(c, smp.pts[i])) for i in range(len(smp.pts))]
    return c, err


# TRLC-LINKS: REQ-TC-1489
def remez(smp, n):
    """Coefficients c[0..n-1] of the polynomial p minimising max wt(x) |g(x) - p(x)| over
    the points of the samples, and that maximum."""
    npts = len(smp.pts)
    ref = [round((npts - 1) * k / n) for k in range(n + 1)]
    found = []
    for _ in range(40):
        c, err = levelled(smp, ref, n)
        emax = max(abs(e) for e in err)
        found.append((emax, len(found), c))
        ext = extrema(err)
        if len(ext) < n + 1:
            break
        ext = best_window(ext, err, n)
        if ext == ref or emax <= min(abs(err[i]) for i in ext) * D("1.0001"):
            break
        ref = ext
    emax, _, c = min(found)
    return c, emax


# TRLC-LINKS: REQ-TC-1489
def deflate(smp, c):
    """The samples of (g - c) / x, with the weight times |x|."""
    g = [(v - c) / x for v, x in zip(smp.g, smp.pts, strict=True)]
    return Samples(smp.pts, g, [w * abs(x) for w, x in zip(smp.wt, smp.pts, strict=True)])


# TRLC-LINKS: REQ-TC-1489
def fit(name, curve, n):
    """The polynomial of n coefficients for the curve's g on [lo, hi] under its weight, the
    coefficients rounded to 32 significant bits one at a time from the lowest degree with
    the rest fitted again. Prints and returns the rounded coefficients (Fractions)."""
    pts = cheb_grid(curve.lo, curve.hi, 1200)
    smp = Samples(pts, [curve.g(x) for x in pts], [curve.wt(x) for x in pts])
    done, rest = [], smp
    for k in range(n):
        c, _ = remez(rest, n - k)
        done.append(rnd(F(c[0]), 32))
        rest = deflate(rest, dec(done[-1]))
    cs = [dec(c) for c in done]
    emax = max(w * abs(g - horner(cs, x)) for x, g, w in zip(*smp, strict=True))
    ideal = remez(smp, n)[1]
    print("/* %s: weighted error 2^%.2f (unrounded minimax 2^%.2f), %d coefficients on [%s, %s] */"
          % (name, log2(emax), log2(ideal), n, short(curve.lo), short(curve.hi)))
    for k, c in enumerate(done):
        print("#define %s%d %s" % (name, k, hexf(c, 32, "w")))
    return done


# TRLC-LINKS: REQ-TC-1489
def log2(x):
    x = D(x)
    if x == 0:
        return float("-inf")
    return float(abs(x).ln() / D(2).ln())


# TRLC-LINKS: REQ-TC-1489
def short(x):
    return "%.6g" % float(x)


LN2 = D(2).ln()
LN10 = D(10).ln()


# TRLC-LINKS: REQ-TC-1489
def gen_exp():
    """Tables and polynomials of f40_exp.c."""
    print("/* 2^(j/32) = T_HI[j] + T_LO[j], T_HI rounded to the 40-bit format, T_LO a float */")
    his, los = [], []
    for j in range(32):
        t = (LN2 * D(j) / D(32)).exp()
        hi = rnd(F(t), 32)
        his.append(hi)
        los.append(rnd(F(t) - hi, 24))
    print("static const __f40 T_HI[32] = {")
    for h in his:
        print("    %s," % hexf(h, 32, "w"))
    print("};")
    print("static const float T_LO[32] = {")
    for lo in los:
        print("    %s," % hexf(lo, 24, "f"))
    print("};")
    # k = rint(x INV), r = (x - k C1) - k C2: C1 has 19 bits (k up to 2^13: k C1 is exact)
    for name, c in (("E", LN2 / 32), ("E10", (LN2 / LN10) / 32)):
        c1 = rnd(F(c), 19)
        c2 = rnd(F(c) - c1, 32)
        print("#define %s_INV %s /* 1 / C */" % (name, w(1 / c)))
        print("#define %s_C1 %s /* C to 19 bits */" % (name, hexf(c1, 32, "w")))
        print("#define %s_C2 %s /* C - C1 */" % (name, hexf(c2, 32, "w")))
    r = LN2 / 64 * D("1.001")
    # e^r - 1 - r = r^2 P(r)
    fit("EP", Curve(lambda x: series(x, lambda n: F(1, fact(n + 2))), lambda x: x * x, -r, r), 4)
    # 2^r - 1 = r P(r), |r| <= 1/64
    e2 = Curve(lambda x: series(x * LN2, lambda n: F(1, fact(n + 1))) * LN2, abs, -D(1) / 64, D(1) / 64)
    fit("E2P", e2, 5)
    # 10^r - 1 = r P(r), |r| <= log10(2)/64
    r10 = LN2 / LN10 / 64 * D("1.001")
    e10 = Curve(lambda x: series(x * LN10, lambda n: F(1, fact(n + 1))) * LN10, abs, -r10, r10)
    fit("E10P", e10, 5)


# TRLC-LINKS: REQ-TC-1489
def gen_expm1():
    """e^x - 1 = x + x^2/2 + x^3 Q(x) for |x| <= 1/4 (f40_exp.c), error relative to x."""
    q = D(1) / 4
    fit("EM", Curve(lambda x: series(x, lambda n: F(1, fact(n + 3))), lambda x: x * x, -q, q), 7)


# TRLC-LINKS: REQ-TC-1489
def log_cells():
    """The 64 cells of the significand m in [1, 2): (k, up, lo, hi) per cell j with 1/c =
    k/256 the 8-bit reciprocal nearest the cell's centre (1 in the first cell, 1/2 in the
    last, so z = m/c - 1 is m - 1 and m/2 - 1 there), up = 1 when the cell lies above
    sqrt 2 (then the logarithm's exponent is one more and c is halved), and [lo, hi] the
    range of z in the cell."""
    cells = []
    for j in range(64):
        mid = 1 + F(2 * j + 1, 128)
        k = _round_even(256 / mid)
        if j == 0:
            k = 256
        if j == 63:
            k = 128
        up = 1 if mid * mid > 2 else 0
        lo = (1 + F(j, 64)) * F(k, 256) - 1
        hi = (1 + F(j + 1, 64)) * F(k, 256) - 1
        cells.append((k, up, lo, hi))
    return cells


# TRLC-LINKS: REQ-TC-1489
def dec(x):
    x = F(x)
    return D(x.numerator) / D(x.denominator)


# TRLC-LINKS: REQ-TC-1489
def split_const(name, v, note):
    """v as HI (32 bits) + LO (32 bits)."""
    hi = rnd(F(v), 32)
    print("#define %s_HI %s /* %s */" % (name, hexf(hi, 32, "w"), note))
    print("#define %s_LO %s" % (name, w(F(v) - hi)))


# TRLC-LINKS: REQ-TC-1489
def gen_log():
    """Table and polynomial of f40_log.c."""
    cells = log_cells()
    print("/* cell j of the significand (its top 6 fraction bits): 1/c = INVC[j] (8 bits), and")
    print(" * -log(INVC[j]) (minus ln 2 from cell 27 on, where the exponent is one more) =")
    print(" * LOGC_HI[j] (a multiple of 2^-24) + LOGC_LO[j] */")
    print("static const float INVC[64] = {")
    for k, _, _, _ in cells:
        print("    %s," % hexf(F(k, 256), 24, "f"))
    print("};")
    his, los = [], []
    for k, up, _, _ in cells:
        lc = -(dec(F(k, 256) * (2 if up else 1))).ln()
        hi = grid(F(lc), 24)
        his.append(hi)
        los.append(rnd(F(lc) - hi, 32))
    print("static const float LOGC_HI[64] = {")
    for h in his:
        print("    %s," % hexf(h, 24, "f"))
    print("};")
    print("static const __f40 LOGC_LO[64] = {")
    for lo in los:
        print("    %s," % hexf(lo, 32, "w"))
    print("};")
    print("#define LOG_UP %d /* the first cell above sqrt 2 */" % [c[1] for c in cells].index(1))
    hi = grid(F(LN2), 24)
    print("#define LN2_HI %s /* ln 2 to a multiple of 2^-24 */" % hexf(hi, 32, "w"))
    print("#define LN2_LO %s" % w(F(LN2) - hi))
    split_const("INVLN2", 1 / LN2, "1 / ln 2")
    split_const("INVLN10", 1 / LN10, "1 / ln 10")
    zlo = min(c[2] for c in cells)
    zhi = max(c[3] for c in cells)
    # log1p(z) = z - z^2/2 + z^3 P(z), error relative to z
    lp = Curve(lambda x: series(x, lambda n: F((-1) ** n, n + 3)), lambda x: x * x,
               dec(zlo) * D("1.001"), dec(zhi) * D("1.001"))
    fit("LP", lp, 5)


# TRLC-LINKS: REQ-TC-1489
# TRLC-LINKS: REQ-TC-1489
def big_pi(digits):
    """pi as a Fraction good to `digits` decimal digits."""
    old = decimal.getcontext().prec
    decimal.getcontext().prec = digits
    v = F(pi())
    decimal.getcontext().prec = old
    return v


# TRLC-LINKS: REQ-TC-1489
def convergent_denominators(alpha, limit):
    """The denominators below limit of the continued fraction's convergents of alpha."""
    qs, a, q0, q1 = [], alpha, 0, 1
    while q1 < limit:
        qs.append(q1)
        fr = a - (a.numerator // a.denominator)
        if fr == 0:
            break
        a = 1 / fr
        q0, q1 = q1, (a.numerator // a.denominator) * q1 + q0
    return qs


# TRLC-LINKS: REQ-TC-1489
def worst_trig(alpha, keep):
    """The `keep` 32-bit significands M (2^31 <= M < 2^32) for which M 2^(e-31) lies closest
    to a multiple of pi/2, with the distance in quarter turns: |M alpha - n| is smallest
    among the combinations a q_i + b q_(i-1) of the continued fraction's convergent
    denominators of alpha = 2^(e-31) / (pi/2) (the best approximations with a bounded
    denominator are of that form; Muller, "Elementary Functions", section 11.3)."""
    qs = convergent_denominators(alpha, 2**34)
    combos = itertools.product(range(1, len(qs)), range(65), range(-64, 65))
    cands = {x * qs[i] + y * qs[i - 1] for i, x, y in combos}
    near = [(m, _round_even(m * alpha)) for m in cands if 2**31 <= m < 2**32]
    return sorted((abs(m * alpha - n), m, n) for m, n in near)[:keep]


# TRLC-LINKS: REQ-TC-1489
def gen_trigworst():
    """The arguments of every exponent closest to a multiple of pi/2, as a Rust table for
    tests/libm40_host.rs, and the closest of all (it sizes the reduction)."""
    pi_f = big_pi(260)
    found = [(e, *w) for e in range(128) for w in worst_trig(F(2) ** (e - 30) / pi_f, 3)]
    rows = [((e + 127) << 31) | (m & 0x7FFFFFFF) for e, _, m, _ in found]
    # the reduced argument in quarter turns is 2^-lost
    lost, e, m, n = max((-log2(dec(d)), e, m, n) for e, d, m, n in found)
    print("// scripts/libm/gen_f40.py trigworst: closest to a multiple of pi/2 is %#x 2^%d"
          % (m, e - 31))
    print("// (n mod 4 = %d): it is 2^-%.2f of a quarter turn from the multiple" % (n % 4, lost))
    print("const TRIG_WORST: [u64; %d] = [" % len(rows))
    for k in range(0, len(rows), 6):
        print("    " + " ".join("%#012x," % b for b in rows[k:k + 6]))
    print("];")


# TRLC-LINKS: REQ-TC-1489
def grid_gap(v):
    """The distance from v to the nearest 40-bit number."""
    m, e = _normalise(v)
    q = m * 2**31
    lo = q.numerator // q.denominator
    return min(abs(F(near) * F(2) ** (e - 31) - v) for near in (lo, lo + 1))


# TRLC-LINKS: REQ-TC-1489
def gen_trig():
    """Polynomials and constants of f40_trig.c."""
    p = pi()
    lim = (p / 4 * D("1.01")) ** 2
    tiny = D(10) ** -30
    # sin x = x + x^3 S(z), z = x^2: error relative to x
    sine = Curve(lambda z: series(z, lambda n: F((-1) ** (n + 1), fact(2 * n + 3))), lambda z: z, tiny, lim)
    fit("SP", sine, 5)
    # cos x = 1 - z/2 + z^2 C(z): absolute error
    cosine = Curve(lambda z: series(z, lambda n: F((-1) ** n, fact(2 * n + 4))), lambda z: z * z, tiny, lim)
    fit("CP", cosine, 5)
    pio2 = F(p) / 2
    print("#define PIO4 %s /* pi/4 rounded down */" % hexf(rnd(pio2 / 2 * (1 - F(1, 2**33)), 32), 32, "w"))
    print("#define INVPIO2 %s /* 2/pi */" % w(1 / pio2))
    # Cody-Waite parts of pi/2: three of 22 bits (n < 2^10 times each is exact) and the rest
    rest, parts = pio2, []
    for k in range(3):
        part = rnd(rest, 22)
        parts.append(part)
        rest -= part
        print("#define PIO2_%d %s" % (k + 1, hexf(part, 32, "w")))
    p4 = rnd(rest, 32)
    print("#define PIO2_4 %s" % hexf(p4, 32, "w"))
    print("/* pi/2 - (PIO2_1 + ... + PIO2_4) = 2^%.1f */" % log2(dec(rest - p4)))
    # the closest a multiple n pi/2, n < 2^10 + 8, comes to a 40-bit number
    worst = min((grid_gap(n * pio2), n) for n in range(1, 1032))
    print("/* for n < 2^10 the reduced argument is at least 2^%.2f (n = %d) */"
          % (log2(dec(worst[0])), worst[1]))
    split_const("PIO2", pio2, "pi/2")
    split_const("PI", F(p), "pi (sinpi, cospi)")
    # 2/pi from the weight 2^63 down: two zero words, then 256 fraction bits
    bits = (F(2**256) / F(p) * 2)
    v = bits.numerator // bits.denominator
    words = [0, 0] + [(v >> (32 * (7 - k))) & 0xFFFFFFFF for k in range(8)]
    print("static const unsigned TWO_OVER_PI[10] = {")
    print("    " + ", ".join("0x%08xu" % x for x in words[:5]) + ",")
    print("    " + ", ".join("0x%08xu" % x for x in words[5:]) + ",")
    print("};")


# TRLC-LINKS: REQ-TC-1489
def gen_cbrt():
    """Seed of f40_root.c's cbrt: m^(-1/3) on [1, 2] (relative error), and 2^(-i/3)."""
    fit("RP", Curve(lambda x: (-(x.ln()) / 3).exp(), lambda x: (x.ln() / 3).exp(), D(1), D(2)), 4)
    print("static const __f40 RK[3] = {%s, %s, %s}; /* 2^(-i/3) */"
          % tuple(w((-LN2 * i / 3).exp()) for i in range(3)))
    print("#define THIRD %s" % w(F(1, 3)))
    print("#define TWO_NINTHS %s" % w(F(2, 9)))


# TRLC-LINKS: REQ-TC-1489
def gen_hyp():
    """Polynomials of f40_hyp.c for |x| <= 1/4, in z = x^2, errors relative to x."""
    tiny = D(10) ** -30
    lim = (D(1) / 4 * D("1.01")) ** 2
    # sinh x = x + x^3 S(z)
    fit("SHP", Curve(lambda z: series(z, lambda n: F(1, fact(2 * n + 3))), lambda z: z, tiny, lim), 4)

    # tanh x = x + x^3 T(z)
    # TRLC-LINKS: REQ-TC-1489
    def t_of(z):
        x = z.sqrt()
        e = (2 * x).exp()
        return ((e - 1) / (e + 1) - x) / (x * z)
    fit("THP", Curve(t_of, lambda z: z, tiny, lim), 6)


# TRLC-LINKS: REQ-TC-1489
def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    gens = {"exp": gen_exp, "expm1": gen_expm1, "log": gen_log, "trig": gen_trig, "trigworst": gen_trigworst, "cbrt": gen_cbrt, "hyp": gen_hyp}
    if which != "all" and which not in gens:
        sys.exit(__doc__)
    names = [k for k in gens if k != "trigworst"] if which == "all" else [which]
    for k in names:
        gens[k]()


if __name__ == "__main__":
    main()
