#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-CC
"""SHARC+ compile time against the ADSP-2146x time (REQ-TC-260).

    python3 scripts/faust/compile_ratio.py TIMES... [--factor 3] [--plus 2] [--top N]

Each TIMES file has one line per compile: `NAME CPU SET rc=N WALL USER` (CPU adsp-2156x or
adsp-2146x, USER the user CPU seconds; later files override earlier ones for the same
compile). Every SHARC+ compile whose ADSP-2146x twin (same NAME and SET) is listed is checked
against FACTOR times the twin's user time plus PLUS seconds. Prints the largest ratios to the
bound and the compiles over it; exits 1 if there is one.
"""
import argparse
import sys


# TRLC-LINKS: REQ-TC-260
def load(paths):
    """(name, cpu, set) -> (rc, user seconds) from the times files (a later file wins)."""
    out = {}
    for path in paths:
        with open(path) as f:
            rows = [line.split() for line in f]
        out.update({(p[0], p[1], p[2]): (p[3], float(p[5])) for p in rows if len(p) >= 6})
    return out


# TRLC-LINKS: REQ-TC-260
def pairs(times, factor, plus):
    """(ratio to the bound, name, set, SHARC+ s, ADSP-2146x s) of every SHARC+ compile with a twin."""
    rows = []
    for (name, cpu, opt), (_, user) in times.items():
        twin = times.get((name, "adsp-2146x", opt))
        if cpu == "adsp-2156x" and twin:
            rows.append((user / (factor * twin[1] + plus), name, opt, user, twin[1]))
    return sorted(rows, reverse=True)


# TRLC-LINKS: REQ-TC-260
def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("times", nargs="+")
    ap.add_argument("--factor", type=float, default=3.0)
    ap.add_argument("--plus", type=float, default=2.0)
    ap.add_argument("--top", type=int, default=10)
    a = ap.parse_args()
    rows = pairs(load(a.times), a.factor, a.plus)
    for r in rows[: a.top]:
        print("%.2f %-48s %-5s SHARC+ %7.1f s  ADSP-2146x %7.1f s" % r)
    over = [r for r in rows if r[0] > 1]
    print("compiles %d, over %g x + %g s: %d" % (len(rows), a.factor, a.plus, len(over)))
    return 1 if over else 0


if __name__ == "__main__":
    sys.exit(main())
