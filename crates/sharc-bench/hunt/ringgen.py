#!/usr/bin/env python3
# ENGMODEL-OWNER-UNIT: FU-TC-BENCH
# SPDX-License-Identifier: GPL-3.0-or-later
"""Random loops over ring buffers for the bug hunt (README.md): delay lines with several taps,
words worked on in place and fields beside the ring, of sizes that are and are not powers of two.
The compiler keeps such positions in index registers that wrap (B and L registers), also without
-fcircbuf.

Well defined by construction: every position stays inside its ring, integers are unsigned, and
what goes back into a float ring is a quarter of an expression over values in [-2, 2] plus a
constant that is not zero, so it stays in that range and a value fed back through the ring does
not become subnormal. Each ring has a second one and single fields around it
in one struct, and the checksum covers them all.

Usage: ringgen.py SEED OUT.c
"""

import sys

from dspgen import Gen

SIZES = [2, 3, 4, 5, 7, 8, 12, 16, 17, 24, 31, 32]
TRIPS = [0, 1, 2, 3, 5, 8, 9, 16, 31, 40, 64]
N = 64  # largest trip count


class RingGen(Gen):
    # TRLC-LINKS: REQ-TC-052
    def leaf(self, flt, srcs):
        const = "%d.0f / 16.0f" % self.r.randint(-32, 32) if flt else "%du" % self.r.randint(0, 9)
        return self.c([*srcs, *srcs, const])

    # TRLC-LINKS: REQ-TC-052
    def back(self, flt, srcs):
        """A value that may go into the ring."""
        e = self.expr(flt, srcs, self.r.randint(1, 2))
        return "(%s) * 0.25f + %d.0f / 16.0f" % (e, self.c([-12, -7, 5, 9])) if flt else e

    # TRLC-LINKS: REQ-TC-052
    def tap(self, size, n):
        """The position t words behind (or ahead of) p, by one of the usual idioms."""
        t = self.r.randint(0, size - 1)
        ways = [
            "(p + %s - %d) %% %s" % (n, t, n),
            "(p >= %d ? p - %d : p - %d + %s)" % (t, t, t, n),
            "(p + %d < %s ? p + %d : p + %d - %s)" % (t, n, t, t, n),
        ]
        if size & (size - 1) == 0:
            ways += ["(p - %d) & %d" % (t, size - 1)] * 2
        return self.c(ways)

    # TRLC-LINKS: REQ-TC-052
    def advance(self, size, n):
        """The step of the position, up or down."""
        ways = [
            *["if (++p >= %s) p = 0;" % n] * 3,
            "p++; if (p == %s) p = 0;" % n,
            "p = (p + 1) %% %s;" % n,
            *["p = p == 0 ? %s - 1 : p - 1;" % n] * 2,
        ]
        if size & (size - 1) == 0:
            ways += ["p = (p + 1) & %d;" % (size - 1), "p = (p - 1) & %d;" % (size - 1)]
        return self.c(ways)

    # TRLC-LINKS: REQ-TC-052
    def reads(self, size, n):
        """The loads of an iteration: the input, and of the word at the position, taps of both
        rings and a field beside them, some."""
        pool = ["b[p]", "c[p]", "b[%s]", "b[%s]", "c[%s]", "d->low", "d->g", "d->h"]
        picks = ["b[p]"] * self.r.randint(0, 1) + [self.c(pool) for _ in range(self.r.randint(0, 3))]
        return ["x[i]"] + [s % self.tap(size, n) if "%s" in s else s for s in picks]

    # TRLC-LINKS: REQ-TC-052
    def writes(self, flt, srcs):
        """The stores of an iteration: the word at the position, and others some of the time."""
        places = ["b[p]"] + [
            w for w in ["c[p]", "d->low", "d->h", "y[i]", "x[i]"] if self.r.random() < 0.3
        ]
        self.r.shuffle(places)
        return ["%s = %s;" % (w, self.back(flt, srcs)) for w in places]

    # TRLC-LINKS: REQ-TC-052
    def body(self, flt, size, n):
        """One iteration: loads, stores (one may come before the last load), a sum, the step."""
        ty = "float" if flt else "uint32_t"
        reads = self.reads(size, n)
        srcs = ["v%d" % k for k in range(len(reads))]
        loads = ["%s %s = %s;" % (ty, v, e) for v, e in zip(srcs, reads, strict=True)]
        stores = self.writes(flt, srcs)
        total = "acc = acc %s;" % ("* 0.5f + " + self.c(srcs) if flt else "* 31u + " + self.c(srcs))
        late = ["acc = acc + b[%s];" % self.tap(size, n)] if self.r.random() < 0.3 else []
        return [*loads, *stores, *late, total, self.advance(size, n)]

    # TRLC-LINKS: REQ-TC-052
    def kernel(self, k):
        """Kernel k: one loop over the ring of its struct; its size known or a parameter."""
        flt = self.r.random() < 0.6
        size = self.c(SIZES)
        ty = "float" if flt else "uint32_t"
        n = self.c([str(size), "len"])
        own = self.c(["", "restrict "])
        # an input that is volatile keeps the loop from being pipelined: another way through
        # the back end
        seen = self.c(["", "volatile "])
        attr = self.c(["", *["__attribute__((noinline)) "] * 3])
        lines = [
            "typedef struct { %s g, b[%d], h, c[%d], low; int p; } ring%d;" % (ty, size, size, k),
            "static ring%d q%d;" % (k, k),
            "static %s%s kernel%d(ring%d *d, %s%s *%sx, %s *%sy, int n, int len)"
            % (attr, ty, k, k, seen, ty, own, ty, own),
            "{",
            "    %s acc = 0, *b = d->b, *c = d->c;" % ty,
            "    int i, p = d->p;",
            "    (void)c; (void)y; (void)len;",
            "    for (i = 0; i < n; i++) {",
            *["        " + ln for ln in self.body(flt, size, n)],
            "    }",
            "    d->p = p;",
            "    return acc;",
            "}",
        ]
        return (k, flt, size), lines

    # TRLC-LINKS: REQ-TC-052
    def start(self, kern):
        """The first contents of kernel kern's struct."""
        k, flt, size = kern
        val = "(float)((j * 7 + %d) %% 65 - 32) * 0.0625f" if flt else "(uint32_t)j * 2654435761u + %du"
        a, b = (val % self.r.randint(0, 64) for _ in range(2))
        return [
            "    for (j = 0; j < %d; j++) { q%d.b[j] = %s; q%d.c[j] = %s; }" % (size, k, a, k, b),
            "    q%d.g = 1; q%d.h = 2; q%d.low = 1; q%d.p = %d;"
            % (k, k, k, k, self.r.randint(0, size - 1)),
        ]

    # TRLC-LINKS: REQ-TC-052
    def call(self, kern):
        """A call of kernel kern, which goes on at the position the last one left."""
        k, flt, size = kern
        t = "f" if flt else "i"
        fold = "fres = fres * 0.5f" if flt else "ires = ires * 31u"
        return "    %s + kernel%d(&q%d, %sin, %sout, %d, %d);" % (
            fold, k, k, t, t, self.c(TRIPS), size,
        )

    # TRLC-LINKS: REQ-TC-052
    def sums(self, kern):
        """The checksum of kernel kern's struct."""
        k, flt, size = kern
        word = "fbits(q%d.%s)" if flt else "q%d.%s"
        crc = ['transparent_crc(%s, "%s", 0);' % (word % (k, f), f) for f in ("b[j]", "c[j]")]
        one = ['transparent_crc(%s, "%s", 0);' % (word % (k, f), f) for f in ("g", "h", "low")]
        return [
            "    for (j = 0; j < %d; j++) { %s }" % (size, " ".join(crc)),
            '    %s transparent_crc((uint32_t)q%d.p, "p", 0);' % (" ".join(one), k),
        ]

    # TRLC-LINKS: REQ-TC-052
    def main(self):
        """The whole program: kernels, their rings, calls, and the checksum of every word."""
        made = [self.kernel(k) for k in range(self.r.randint(1, 3))]
        kernels = [kern for kern, _ in made]
        calls = [*kernels, *(self.c(kernels) for _ in range(self.r.randint(0, 2)))]
        o = [
            '#include "csmith.h"',
            "",
            "static uint32_t words[%d], moved[%d], ires;" % (N, N),
            "static float fin[%d], fout[%d], fres;" % (N, N),
            *[ln for _, lines in made for ln in lines],
            "static uint32_t fbits(float f) { union { float f; uint32_t u; } x; x.f = f; return x.u; }",
            "int main(void)",
            "{",
            "    int j;",
            "    platform_main_begin();",
            "    crc32_gentab();",
            "    for (j = 0; j < %d; j++) {" % N,
            "        words[j] = (uint32_t)j * 1103515245u + 12345u;",
            "        fin[j] = (float)((j * 29) % 65 - 32) * 0.0625f;",
            "    }",
            *[ln for kern in kernels for ln in self.start(kern)],
            *[self.call(kern) for kern in calls],
            *[ln for kern in kernels for ln in self.sums(kern)],
            "    for (j = 0; j < %d; j++) {" % N,
            '        transparent_crc(words[j], "words", 0); transparent_crc(moved[j], "moved", 0);',
            '        transparent_crc(fbits(fin[j]), "fin", 0); transparent_crc(fbits(fout[j]), "fout", 0);',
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
        f.write(RingGen(seed).main())


if __name__ == "__main__":
    main()
