#!/usr/bin/env python3
# ENGMODEL-OWNER-UNIT: FU-TC-RT
"""Generates the constant tables of libsharc-rt's libm (crates/libsharc-rt/src/libm/*.c).

Standard library only: the values are computed with `decimal` at 60 digits and rounded to
binary32 with round to nearest, ties to even. Usage:

    python3 scripts/libm/gen_tables.py exp     # 2^(j/32), j = 0..31, as hi + lo
    python3 scripts/libm/gen_tables.py log     # log bins: 1/c (9 bits), log(c) hi (2^-16 grid) + lo
    python3 scripts/libm/gen_tables.py twoopi  # bits of 2/pi as 32-bit words
    python3 scripts/libm/gen_tables.py consts  # split constants (ln2, pi/2, log2(10), ...)

The output is pasted into the C sources, which name this script and the argument.
"""
import decimal
import struct
import sys
from decimal import Decimal as D
from fractions import Fraction as F

decimal.getcontext().prec = 80


# TRLC-LINKS: REQ-TC-062
def _normalise(a):
    """a > 0 as (m, e) with a = m 2^e and 1 <= m < 2."""
    e = 0
    while a >= 2:
        a /= 2
        e += 1
    while a < 1:
        a *= 2
        e -= 1
    return a, e


# TRLC-LINKS: REQ-TC-062
def _round_even(m):
    """The Fraction m rounded to the nearest integer, ties to even."""
    q, r = divmod(m.numerator, m.denominator)
    rem = F(r, m.denominator)
    if rem > F(1, 2) or (rem == F(1, 2) and q % 2 == 1):
        q += 1
    return q


# TRLC-LINKS: REQ-TC-062
def f32(x):
    """x (Fraction or Decimal) rounded to the nearest binary32, ties to even; as a Fraction."""
    x = F(x)
    if x == 0:
        return F(0)
    s = -1 if x < 0 else 1
    a, e = _normalise(abs(x))
    q = _round_even(a * 2**23)
    return s * F(q) * F(2) ** (e - 23)


# TRLC-LINKS: REQ-TC-062
def round_bits(x, bits):
    """x rounded to `bits` significant bits (nearest)."""
    x = F(x)
    a = abs(x)
    e = 0
    while a >= 2:
        a /= 2
        e += 1
    while a < 1:
        a *= 2
        e -= 1
    m = a * 2 ** (bits - 1)
    q = round(m)
    return (1 if x > 0 else -1) * F(q) * F(2) ** (e - bits + 1)


# TRLC-LINKS: REQ-TC-062
def round_grid(x, step):
    return F(round(F(x) / step)) * step


# TRLC-LINKS: REQ-TC-062
def hexf(x):
    """C hex float literal of a binary32 value (exact)."""
    x = F(x)
    if x == 0:
        return "0.0f"
    v = float(x)
    if F(struct.unpack("<f", struct.pack("<f", v))[0]) != x:
        raise ValueError("not a binary32 value: %r" % x)
    mant, exp = float.hex(v).split("p")
    mant = mant.rstrip("0").rstrip(".")
    return "%sp%sf" % (mant, exp)


# TRLC-LINKS: REQ-TC-062
def pi():
    # Machin: pi = 16 atan(1/5) - 4 atan(1/239)
    # TRLC-LINKS: REQ-TC-062
    def atan_inv(n):
        x = D(1) / n
        x2 = x * x
        s, t, k = D(0), x, 1
        while True:
            term = t / k
            if abs(term) < D(10) ** -75:
                break
            s += term if (k // 2) % 2 == 0 else -term
            t *= x2
            k += 2
        return s

    return 16 * atan_inv(5) - 4 * atan_inv(239)


# TRLC-LINKS: REQ-TC-062
def ln(x):
    return D(x).ln()


# TRLC-LINKS: REQ-TC-062
def exp_table():
    print("/* 2^(j/32) = T_HI[j] + T_LO[j] (scripts/libm/gen_tables.py exp) */")
    hi, lo = [], []
    for j in range(32):
        v = (D(2) ** (D(j) / 32))
        h = f32(F(v))
        hi.append(h)
        lo.append(f32(F(v) - h))
    print("static const float EXP_T_HI[32] = {")
    print(",\n".join("    " + hexf(h) for h in hi) + ",\n};")
    print("static const float EXP_T_LO[32] = {")
    print(",\n".join("    " + hexf(l) for l in lo) + ",\n};")


# TRLC-LINKS: REQ-TC-062
def log_table():
    print("/* log bins (scripts/libm/gen_tables.py log): bin i holds z in [0.703125, 1.40625)")
    print(" * with (bits(z) - 0x3f340000) >> 17 == i; LOG_INVC[i] is 1/c for the bin's centre c")
    print(" * rounded to 9 bits (exactly 1 for the two bins next to 1), LOG_HI[i] + LOG_LO[i]")
    print(" * is -log(LOG_INVC[i]) with LOG_HI on the 2^-16 grid. */")
    inv, his, los = [], [], []
    for i in range(64):
        lo_bits = 0x3F340000 + (i << 17)
        hi_bits = lo_bits + (1 << 17)
        a = F(struct.unpack("<f", struct.pack("<I", lo_bits))[0])
        b = F(struct.unpack("<f", struct.pack("<I", hi_bits))[0])
        c = (a + b) / 2
        invc = F(1) if i in (37, 38) else round_bits(1 / c, 9)
        L = -D(invc.numerator).ln() + D(invc.denominator).ln() if invc != 1 else D(0)
        Lf = F(L)
        h = round_grid(Lf, F(1, 2**16))
        inv.append(invc)
        his.append(h)
        los.append(f32(Lf - h))
    for name, vals in (("LOG_INVC", inv), ("LOG_HI", his), ("LOG_LO", los)):
        print("static const float %s[64] = {" % name)
        print(",\n".join("    " + hexf(v) for v in vals) + ",\n};")


# TRLC-LINKS: REQ-TC-062
def twoopi_words(nwords=8):
    decimal.getcontext().prec = 140
    p = pi()
    v = D(2) / p
    words = []
    for _ in range(nwords):
        v *= 2**32
        w = int(v)
        words.append(w)
        v -= w
    print("/* 2/pi = sum TWO_OVER_PI[i] * 2^(-32 (i + 1)) (scripts/libm/gen_tables.py twoopi) */")
    print("static const unsigned TWO_OVER_PI[%d] = {" % nwords)
    print(",\n".join("    0x%08xu" % w for w in words) + ",\n};")


# TRLC-LINKS: REQ-TC-062
def consts():
    decimal.getcontext().prec = 80
    p = F(pi())
    ln2 = F(ln(2))
    ln10 = F(ln(10))
    out = []
    l1 = round_grid(ln2, F(1, 2**16))
    out.append(("LN2_HI (2^-16 grid)", l1))
    out.append(("LN2_LO", f32(ln2 - l1)))
    out.append(("1/ln2 hi (12 bits)", round_bits(1 / ln2, 12)))
    out.append(("1/ln2 lo", f32(1 / ln2 - round_bits(1 / ln2, 12))))
    lg = ln2 / ln10
    out.append(("log10(e) hi (12 bits)", round_bits(1 / ln10, 12)))
    out.append(("log10(e) lo", f32(1 / ln10 - round_bits(1 / ln10, 12))))
    e32 = ln2 / 32
    a = round_grid(e32, F(1, 2**16))
    out.append(("ln2/32 hi (2^-16 grid)", a))
    out.append(("ln2/32 lo", f32(e32 - a)))
    out.append(("32/ln2", f32(32 / ln2)))
    l10 = lg / 32
    a = round_grid(l10, F(1, 2**18))
    out.append(("log10(2)/32 hi (2^-18 grid)", a))
    out.append(("log10(2)/32 lo", f32(l10 - a)))
    out.append(("32 log2(10)", f32(32 / lg)))
    out.append(("ln10", f32(ln10)))
    for k in range(2, 6):
        out.append(("ln2^%d/%d!" % (k, k), f32(ln2**k / F(fact(k)))))
        out.append(("ln10^%d/%d!" % (k, k), f32(ln10**k / F(fact(k)))))
    pio2 = p / 2
    rest = pio2
    for k in range(4):
        part = round_bits(rest, 16) if k < 3 else f32(rest)
        out.append(("pi/2 part %d" % k, part))
        rest -= part
    out.append(("2/pi", f32(2 / p)))
    r = pio2
    for k in range(3):
        part = round_bits(r, 12) if k < 2 else f32(r)
        out.append(("pi/2 12-bit part %d" % k, part))
        r -= part
    for name, v in out:
        print("%-28s %s  /* %.12e */" % (name, hexf(v), float(v)))


# TRLC-LINKS: REQ-TC-062
def fact(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else ""
    if what == "exp":
        exp_table()
    elif what == "log":
        log_table()
    elif what == "twoopi":
        twoopi_words(int(sys.argv[2]) if len(sys.argv) > 2 else 8)
    elif what == "consts":
        consts()
    else:
        raise SystemExit(__doc__)
