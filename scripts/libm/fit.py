#!/usr/bin/env python3
# ENGMODEL-OWNER-UNIT: FU-TC-RT
"""Minimax polynomial coefficients for the fast tier (<sharc_math.h>, docs/libm.md).

Lawson's algorithm (iteratively reweighted least squares on a dense grid, which converges to
the minimax solution; Lawson 1961, see also Rice & Usow 1968), in binary64 with numpy, then
the coefficients are rounded to binary32 and the error of the Horner evaluation in binary32
(as the C evaluates it) is printed. Usage:

    python3 scripts/libm/fit.py exp2    # 2^f on [-1/2, 1/2], degree 5, relative error
    python3 scripts/libm/fit.py log2    # log2(1 + u), u in [2^-0.5 - 1, 2^0.5 - 1], degree 8, absolute
    python3 scripts/libm/fit.py sinpi   # sin(pi t) = t P(t^2), t in [0, 1/2], degree 9, absolute
    python3 scripts/libm/fit.py atan N  # x + x^3 P(x^2), P of degree N (also asin, tanh, sinh,
                                        # asinh, atanh)
    python3 scripts/libm/fit.py acosh1 N  # acosh(1 + t) = sqrt(2t) (1 + t Q(t)), t in [0, 1/4]
"""
import sys

import numpy as np

LAWSON_ITERS = 200


# TRLC-LINKS: REQ-TC-062
def lawson(samples, basis, weight):
    """Coefficients c minimising max |weight (target - sum c_k basis_k)| over samples = (xs, target)."""
    xs, target = samples
    A = np.stack([b(xs) for b in basis], axis=1) * weight[:, None]
    y = target * weight
    w = np.ones_like(xs) / len(xs)
    c = None
    for _ in range(LAWSON_ITERS):
        sw = np.sqrt(w)
        c, *_ = np.linalg.lstsq(A * sw[:, None], y * sw, rcond=None)
        r = np.abs(A @ c - y)
        w = w * r
        s = w.sum()
        if s == 0:
            break
        w /= s
    return c


# TRLC-LINKS: REQ-TC-062
def horner32(cs, x):
    """sum cs[k] x^k evaluated in binary32 as the C does: c0 + x (c1 + x (c2 + ...))."""
    x = x.astype(np.float32)
    acc = np.float32(cs[-1]) * np.ones_like(x)
    for c in reversed(cs[:-1]):
        acc = (np.float32(c) + x * acc).astype(np.float32)
    return acc


# TRLC-LINKS: REQ-TC-062
def show(name, cs):
    print(name)
    for k, c in enumerate(cs):
        h = float.hex(float(np.float32(c))).split("p"); print("  c%d = %sp%sf  /* %.9e */" % (k, h[0].rstrip("0").rstrip("."), h[1], float(np.float32(c))))


def fit_exp2():
    xs = np.linspace(-0.5, 0.5, 4001)
    t = np.exp2(xs)
    basis = [lambda x, k=k: x**k for k in range(6)]
    # 2^f = 1 + f q(f): fix c0 = 1 by fitting (2^f - 1) with x^1..x^5
    c = lawson((xs, t - 1), basis[1:], 1 / t)
    cs = [1.0, *list(c)]
    cs32 = [np.float32(v) for v in cs]
    xg = np.linspace(-0.5, 0.5, 400001).astype(np.float32)
    y = horner32(cs32, xg).astype(np.float64)
    err = np.max(np.abs(y / np.exp2(xg.astype(np.float64)) - 1))
    show("exp2 degree 5 (relative error %.3e = 2^%.2f)" % (err, np.log2(err)), cs32)


def fit_log2():
    lo, hi = 2**-0.5 - 1, 2**0.5 - 1
    xs = np.linspace(lo, hi, 4001)
    t = np.log2(1 + xs)
    deg = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    basis = [lambda x, k=k: x**k for k in range(1, deg + 1)]
    c = lawson((xs, t), basis, np.ones_like(xs))
    cs32 = [np.float32(0.0)] + [np.float32(v) for v in c]
    xg = np.linspace(lo, hi, 400001).astype(np.float32)
    y = horner32(cs32, xg).astype(np.float64)
    err = np.max(np.abs(y - np.log2(1 + xg.astype(np.float64))))
    show("log2(1+u) degree %d (absolute error %.3e = 2^%.2f)" % (deg, err, np.log2(err)), cs32)


def fit_sinpi():
    xs = np.linspace(1e-6, 0.5, 4001)
    t = np.sin(np.pi * xs)
    basis = [lambda x, k=k: x ** (2 * k + 1) for k in range(5)]
    c = lawson((xs, t), basis, np.ones_like(xs))
    cs32 = [np.float32(v) for v in c]
    xg = np.linspace(0, 0.5, 400001).astype(np.float32)
    z = (xg * xg).astype(np.float32)
    p = horner32(cs32, z)
    y = (xg * p).astype(np.float32).astype(np.float64)
    err = np.max(np.abs(y - np.sin(np.pi * xg.astype(np.float64))))
    show("sin(pi t) = t P(t^2), P degree 4 (absolute error %.3e = 2^%.2f)" % (err, np.log2(err)), cs32)


# TRLC-LINKS: REQ-TC-062
def fit_odd(name, deg):
    """f(x) = x + x^3 P(x^2) on [0, hi] (f and hi from ODD), P of degree deg, relative error of f."""
    f, hi = ODD[name]
    xs = np.linspace(hi / 4000, hi, 4001)
    t = f(xs)
    target = (t - xs) / xs**3
    basis = [lambda x, k=k: x ** (2 * k) for k in range(deg + 1)]
    c = lawson((xs, target), basis, xs**3 / np.abs(t))
    cs32 = [np.float32(v) for v in c]
    xg = np.linspace(hi / 400000, hi, 400001).astype(np.float32)
    z = (xg * xg).astype(np.float32)
    p = horner32(cs32, z)
    y = (xg + (xg * z).astype(np.float32) * p).astype(np.float32).astype(np.float64)
    ref = f(xg.astype(np.float64))
    err = np.max(np.abs(y / ref - 1))
    show("%s = x + x^3 P(x^2) on [0, %g], P degree %d (relative error %.3e = 2^%.2f)"
         % (name, hi, deg, err, np.log2(err)), cs32)


ODD = {
    "atan": (np.arctan, 0.4375),
    "asin": (np.arcsin, 0.5),
    "tanh": (np.tanh, 0.55),
    "sinh": (np.sinh, 1.0),
    "asinh": (np.arcsinh, 0.25),
    "atanh": (np.arctanh, 0.25),
}


# TRLC-LINKS: REQ-TC-1585
def fit_acosh1(deg):
    """acosh(1 + t) = sqrt(2t) (1 + t Q(t)) on [0, 1/4], Q of degree deg, relative error."""
    hi = 0.25

    def target(t):
        # log1p keeps the small arguments accurate (acosh(1 + t) itself cancels in 1 + t)
        return (np.log1p(t + np.sqrt(t * (t + 2))) / np.sqrt(2 * t) - 1) / t

    xs = np.linspace(hi / 400, hi, 4001)
    basis = [lambda x, k=k: x**k for k in range(deg + 1)]
    c = lawson((xs, target(xs)), basis, xs)
    cs32 = [np.float32(v) for v in c]
    xg = np.linspace(hi / 400, hi, 400001).astype(np.float32)
    q = horner32(cs32, xg).astype(np.float64)
    t = xg.astype(np.float64)
    err = np.max(np.abs((1 + t * q) / (1 + t * target(t)) - 1))
    show("acosh(1 + t) = sqrt(2t) (1 + t Q(t)) on [0, %g], Q degree %d (relative error %.3e = 2^%.2f)"
         % (hi, deg, err, np.log2(err)), cs32)


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] in ODD:
        fit_odd(sys.argv[1], int(sys.argv[2]))
        sys.exit(0)
    if len(sys.argv) > 2 and sys.argv[1] == "acosh1":
        fit_acosh1(int(sys.argv[2]))
        sys.exit(0)
    what = sys.argv[1] if len(sys.argv) > 1 else ""
    {"exp2": fit_exp2, "log2": fit_log2, "sinpi": fit_sinpi}.get(what, lambda: print(__doc__))()
