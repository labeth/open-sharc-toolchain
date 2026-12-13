#!/usr/bin/env python3
# ENGMODEL-OWNER-UNIT: FU-TC-BENCH
# SPDX-License-Identifier: GPL-3.0-or-later
"""Random DSP-style loop programs for the bug hunt (README.md): the loop shapes the SHARC
back end transforms most (hardware loops, modulo scheduling, SIMD pairs, loop versioning for
aliasing pointers, reductions, if-converted bodies, downward streams), which Csmith rarely
writes.

Well defined by construction: integer arithmetic is unsigned (wraps), shifts by constants
0..31, every index stays inside its array (each array has PAD spare words on both sides of
the largest trip count), float values stay far from overflow and from subnormals (inputs are
multiples of 1/16 in [-2, 2], products are scaled down, at most a few chained kernels).

Usage: dspgen.py SEED OUT.c
"""

import random
import sys

N = 64  # largest trip count
PAD = 8  # spare words before and after (offsets up to 2, inner-loop steps up to 3)
SIZE = N + 2 * PAD
TRIPS = [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 33, 61, 64]
INTS = ["ia", "ib", "ic", "id"]
FLTS = ["fa", "fb", "fc", "fd"]

# Integer operators: format strings over the operands a, b, c (unsigned expressions) and a
# shift amount n.
IOPS = [
    "(%(a)s + %(b)s)",
    "(%(a)s - %(b)s)",
    "(%(a)s * %(b)s)",
    "(%(a)s & %(b)s)",
    "(%(a)s | %(b)s)",
    "(%(a)s ^ %(b)s)",
    "(%(a)s << %(n)du)",
    "(%(a)s >> %(n)du)",
    "((%(a)s) < (%(b)s) ? (%(a)s) : (%(b)s))",
    "((int32_t)(%(a)s) > (int32_t)(%(b)s) ? (%(a)s) : (%(b)s))",
    "((%(a)s) & 1u ? (%(b)s) : (%(c)s))",
    "(uint32_t)((int32_t)(%(a)s) < (int32_t)(%(b)s))",
    "(uint32_t)((%(a)s) == (%(b)s))",
    "(%(a)s / (%(b)s | 1u))",
    "(%(a)s %% (%(b)s | 1u))",
    "(%(a)s / %(d)du)",
    "(%(a)s %% %(d)du)",
]

# Float operators of bounded growth over the operands a and b.
FOPS = [
    "((%(a)s) + (%(b)s) * 0.5f)",
    "((%(a)s) - (%(b)s) * 0.5f)",
    "((%(a)s) * (%(b)s) * 0.25f)",
    "((%(a)s) < (%(b)s) ? (%(a)s) : (%(b)s))",
    "((%(a)s) > (%(b)s) ? (%(a)s) : (%(b)s))",
    "((%(a)s) < 0.0f ? -(%(a)s) : (%(a)s))",
    "(-(%(a)s))",
    "((float)(int32_t)((%(a)s) * 4.0f) * 0.25f)",
]


class Gen:
    # TRLC-LINKS: REQ-TC-052
    def __init__(self, seed):
        self.r = random.Random(seed)

    # TRLC-LINKS: REQ-TC-052
    def c(self, xs):
        return self.r.choice(xs)

    # TRLC-LINKS: REQ-TC-052
    def leaf(self, flt, srcs):
        r = self.r
        if flt:
            return self.c(
                [*srcs, "fs", "%d.0f / 16.0f" % r.randint(-32, 32), "fring[(r + 3u) & 15u]"]
            )
        return self.c([*srcs, "i", "s", "k", "%du" % r.randint(0, 9), "ring[(r + 3u) & 15u]"])

    # TRLC-LINKS: REQ-TC-052
    def expr(self, flt, srcs, depth):
        """A random expression (float if flt, else unsigned) over the loads srcs."""
        if depth <= 0 or self.r.random() < 0.3:
            return self.leaf(flt, srcs)
        sub = {x: self.expr(flt, srcs, depth - 1) for x in "abc"}
        sub["n"] = self.r.randint(0, 31)
        sub["d"] = self.c([3, 5, 7, 10, 16, 100, 1000])
        return self.c(FOPS if flt else IOPS) % sub

    # TRLC-LINKS: REQ-TC-052
    def loads(self, ps):
        offs = ["", " + 1", " - 1", " + 2"]
        return ["%s[i%s]" % (self.c(ps), self.c(offs)) for _ in range(self.r.randint(1, 3))]

    # TRLC-LINKS: REQ-TC-052
    def branch(self, flt, ps, srcs):
        """An if/else: a store on one side, a reduction on the other."""
        cond = "(%s) > 0.0f" if flt else "((%s) & 5u) != 0"
        return [
            "if (" + cond % self.expr(flt, srcs, 1) + ")",
            "    %s[i] = %s;" % (self.c(ps), self.expr(flt, srcs, 3)),
            "else",
            "    acc = acc + (%s);" % self.expr(flt, srcs, 1),
        ]

    # TRLC-LINKS: REQ-TC-052
    def statement(self, flt, ps):
        """One loop-body statement: a store, a reduction, an if/else, an early exit, a
        ring-buffer write, a 64-bit accumulation or a short inner loop."""
        srcs = self.loads(ps)
        e = self.expr(flt, srcs, 3)
        kind = self.c(
            ["store"] * 4 + ["reduce"] * 3 + ["branch"] * 2 + ["exit", "ring", "wide", "inner"]
        )
        return getattr(self, "st_" + kind)((flt, ps, srcs, e))

    # TRLC-LINKS: REQ-TC-052
    def st_store(self, ctx):
        _flt, ps, _srcs, e = ctx
        return ["%s[i%s] = %s;" % (self.c(ps), self.c(["", "", " + 1", " - 1"]), e)]

    # TRLC-LINKS: REQ-TC-052
    def st_reduce(self, ctx):
        flt, _ps, _srcs, e = ctx
        ops = ["+", "-"] if flt else ["+", "-", "^", "|"]
        return ["acc = acc %s (%s);" % (self.c(ops), e)]

    # TRLC-LINKS: REQ-TC-052
    def st_branch(self, ctx):
        flt, ps, srcs, _e = ctx
        return self.branch(flt, ps, srcs)

    # TRLC-LINKS: REQ-TC-052
    def st_exit(self, ctx):
        flt, _ps, _srcs, e = ctx
        test = "(%s) > 1.5f" if flt else "((%s) & 15u) == 3u"
        return ["if (" + test % e + ") " + self.c(["break;", "continue;"])]

    # TRLC-LINKS: REQ-TC-052
    def st_ring(self, ctx):
        flt, _ps, _srcs, e = ctx
        """A write to the 16-entry ring buffer and one of the index-advance idioms."""
        adv = self.c(["r = (r + 1u) & 15u;", "if (++r == 16u) r = 0u;", "r = (r + 1u) % 16u;"])
        return ["%s[r] = %s;" % ("fring" if flt else "ring", e), adv]

    # TRLC-LINKS: REQ-TC-052
    def st_wide(self, ctx):
        flt, _ps, _srcs, e = ctx
        """A 64-bit accumulation (integer kernels; float ones reduce instead)."""
        if flt:
            return self.st_reduce(ctx)
        return [
            "w = w * %du + (%s);" % (self.r.randint(2, 9), e),
            "acc = acc ^ (uint32_t)(w >> %d);" % self.r.randint(1, 40),
        ]

    # TRLC-LINKS: REQ-TC-052
    def st_inner(self, ctx):
        _flt, ps, _srcs, _e = ctx
        """A short inner loop over the next few elements."""
        p = self.c(ps)
        return [
            "for (j = 0; j < %d; j++)" % self.r.randint(1, 4),
            "    acc = acc %s %s[i + j];" % (self.c(["+", "-"]), p),
        ]

    # TRLC-LINKS: REQ-TC-052
    def kernel(self, k):
        """Kernel k: one loop over pointer parameters (which the caller may make overlap)."""
        r = self.r
        flt = r.random() < 0.4
        ty = "float" if flt else "uint32_t"
        ps = ["p%d" % j for j in range(r.randint(1, 3))]
        params = ", ".join(["%s *%s" % (ty, p) for p in ps] + ["int n", "uint32_t s", "float fs"])
        attr = self.c(["", "", "__attribute__((noinline)) "])
        head = self.c(["for (i = 0; i < n; i++)"] * 3 + ["for (i = n - 1; i >= 0; i--)"])
        body = [ln for _ in range(r.randint(1, 4)) for ln in self.statement(flt, ps)]
        lines = [
            "static %s%s kernel%d(%s)" % (attr, ty, k, params),
            "{",
            "    %s acc = %s;" % (ty, "0.0f" if flt else "s"),
            "    uint32_t k = s * 3u, r = s & 15u;",
            "    uint64_t w = s;",
            "    int i, j;",
            "    (void)k; (void)fs; (void)s; (void)r; (void)w; (void)j;",
            "    " + head + " {",
            *["        " + ln for ln in body],
            "    }",
            "    return acc;",
            "}",
        ]
        return (k, flt, len(ps)), lines

    # TRLC-LINKS: REQ-TC-052
    def array(self, name, flt):
        r = self.r
        if flt:
            vals = ["%d.0f / 16.0f" % r.randint(-32, 32) for _ in range(SIZE)]
        else:
            vals = ["%du" % r.getrandbits(32) for _ in range(SIZE)]
        return "static %s %s[%d] = {%s};" % (
            "float" if flt else "uint32_t",
            name,
            SIZE,
            ", ".join(vals),
        )

    # TRLC-LINKS: REQ-TC-052
    def call(self, kern):
        """A call of kernel kern = (number, float?, pointers) folded into ires or fres."""
        k, flt, nptr = kern
        r = self.r
        arrs = FLTS if flt else INTS
        # The same array at nearby offsets (aliasing) or another array.
        args = ["%s + %d" % (self.c(arrs[:2]), PAD + r.randint(-2, 2)) for _ in range(nptr)]
        args += [str(self.c(TRIPS)), "%du" % r.getrandbits(32), "%d.0f / 8.0f" % r.randint(-16, 16)]
        fold = "fres = fres * 0.5f" if flt else "ires = ires * 31u"
        return "    %s + kernel%d(%s);" % (fold, k, ", ".join(args))

    # TRLC-LINKS: REQ-TC-052
    def program(self):
        o = ['#include "csmith.h"', ""]
        o += [self.array(a, False) for a in INTS] + [self.array(a, True) for a in FLTS]
        o += ["static uint32_t ires;", "static float fres;"]
        o += ["static uint32_t ring[16];", "static float fring[16];"]
        kernels = []
        for k in range(self.r.randint(2, 5)):
            kern, lines = self.kernel(k)
            kernels.append(kern)
            o += lines
        return o, kernels

    # TRLC-LINKS: REQ-TC-052
    def main(self):
        """The whole program: kernels, calls, and the checksum of every array."""
        o, kernels = self.program()
        o += [
            "static uint32_t fbits(float f) { union { float f; uint32_t u; } x; x.f = f; return x.u; }",
            "int main(void)",
            "{",
            "    int j;",
            "    platform_main_begin();",
            "    crc32_gentab();",
        ]
        o += [self.call(self.c(kernels)) for _ in range(self.r.randint(3, 8))]
        o.append("    for (j = 0; j < %d; j++) {" % SIZE)
        o += ['        transparent_crc(%s[j], "%s", 0);' % (a, a) for a in INTS]
        o += ['        transparent_crc(fbits(%s[j]), "%s", 0);' % (a, a) for a in FLTS]
        o += [
            '        if (j < 16) { transparent_crc(ring[j], "r", 0); transparent_crc(fbits(fring[j]), "f", 0); }'
        ]
        o += [
            "    }",
            '    transparent_crc(ires, "ires", 0);',
            '    transparent_crc(fbits(fres), "fres", 0);',
            "    platform_main_end(crc32_context ^ 0xFFFFFFFFUL, 0);",
            "    return 0;",
            "}",
        ]
        return "\n".join(o) + "\n"


# TRLC-LINKS: REQ-TC-052
def main():
    seed, out = int(sys.argv[1]), sys.argv[2]
    with open(out, "w") as f:
        f.write(Gen(seed).main())


if __name__ == "__main__":
    main()
