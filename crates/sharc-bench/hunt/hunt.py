#!/usr/bin/env python3
# ENGMODEL-OWNER-UNIT: FU-TC-BENCH
# SPDX-License-Identifier: GPL-3.0-or-later
"""Random-program bug hunt for sharc-cc (README.md in this directory).

Each seed: a Csmith program (or an EMI variant of one), its x86 oracle (gcc -m32, -O0 and
-O2 must agree), the sir interpreter (unoptimised and optimised IR) and every sharc-cc
configuration run in the simulator; all checksums must agree. Results append to
OUT/results.jsonl (one line per program; finished programs are skipped on a rerun), failing
programs are kept under OUT/fail/<name>/.
"""

import argparse
import contextlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent

CSMITH_OPTS = [
    "--no-int8",
    "--no-uint8",
    "--no-packed-struct",
    "--no-argc",
]

# --gen -> the generator beside this file
OWN = {"dsp": "dspgen.py", "rings": "ringgen.py"}

# name -> sharc-cc options (the program and -I/-o are added). "tv" runs sharc-cc-tv.
CONFIGS = {
    "O0": ["-O0"],
    "O2": [],
    "Os": ["-Os"],
    "fast": ["-ffast-math"],
    "wp": ["--whole-program"],
    "ipara": ["-fipa-ra"],
    "circ": ["-fcircbuf"],
    "plus": ["-mcpu=adsp-2156x"],
    "tv": ["-fvalidate"],
}



# TRLC-LINKS: REQ-TC-052
def config(name):
    """The options of configuration `name`, `NAME@CPU` for another processor (Os@adsp-21489)."""
    base, at, cpu = name.partition("@")
    return CONFIGS[base] + ([f"-mcpu={cpu}"] if at else [])


# SSE arithmetic: x87 excess precision would differ from IEEE single precision.
GCC = [
    "gcc",
    "-m32",
    "-msse2",
    "-mfpmath=sse",
    "-ffreestanding",
    "-nostdlib",
    "-static",
    "-w",
    "-DBH_HOST",
]


# TRLC-LINKS: REQ-TC-052
def sh(cmd, timeout, cwd=None):
    """Runs cmd; returns (returncode or 'timeout', stdout+stderr text)."""
    try:
        p = subprocess.run(
            cmd,
            cwd=cwd,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return "timeout", ""
    return p.returncode, p.stdout.decode("utf-8", "replace")


# TRLC-LINKS: REQ-TC-052
def nice():
    """Lower this process's priority (the campaign shares the machine)."""
    with contextlib.suppress(OSError):
        os.nice(10)


class Hunt:
    # TRLC-LINKS: REQ-TC-052
    def __init__(self, a):
        self.a = a
        self.out = Path(a.out)
        self.bins = Path(a.bins)
        self.configs = {k: config(k) for k in a.configs.split(",")}
        self.out.mkdir(parents=True, exist_ok=True)
        self.rt = prepare_rt(self.out, a.csmith_include if a.gen == "csmith" else None)
        self.done = load_done(self.out / "results.jsonl")
        self.lock = threading.Lock()

    # TRLC-LINKS: REQ-TC-052
    def gen(self, seed, d):
        """The program of seed in d/p.c: Csmith's, or that of our own generator --gen names."""
        c = d / "p.c"
        if self.a.gen in OWN:
            cmd = [sys.executable, str(HERE / OWN[self.a.gen]), str(seed), str(c)]
        else:
            cmd = [
                "csmith",
                "--seed",
                str(seed),
                *CSMITH_OPTS,
                *self.a.csmith.split(),
                "-o",
                str(c),
            ]
        code, text = sh(cmd, 60)
        if code != 0:
            raise RuntimeError("generator: " + text)
        return c

    # TRLC-LINKS: REQ-TC-052
    def oracle(self, c, d):
        """The x86 checksum, or (None, reason) when the program is unusable."""
        res = []
        for lvl in ["-O0", "-O2"]:
            exe = d / ("x86" + lvl)
            code, text = sh(
                [
                    *GCC,
                    lvl,
                    "-I",
                    str(self.rt),
                    str(c),
                    str(self.rt / "host_rt.c"),
                    *(["-lgcc"] if self.a.gen == "csmith" else []),
                    "-o",
                    str(exe),
                ],
                120,
            )
            if code != 0:
                return None, "gcc " + lvl + ": " + text[-400:]
            code, text = sh([str(exe)], self.a.host_timeout)
            if code != 0:
                return None, "x86 run " + lvl + ": " + str(code)
            res.append(text.strip())
        if res[0] != res[1]:
            return None, "x86 -O0/-O2 disagree (undefined behaviour?)"
        return res[0], None

    # TRLC-LINKS: REQ-TC-052
    def ours(self, cfg, c, d):
        """One sharc-cc configuration cfg = (name, options): (checksum or None, failure
        class, detail)."""
        name, opts = cfg
        exe = d / (name + ".elf")
        cc = self.bins / ("sharc-cc-tv" if name == "tv" else "sharc-cc")
        code, text = sh(
            [str(cc), *opts, "-I", str(self.rt), str(c), "-o", str(exe)],
            # translation validation checks every pass: more time
            self.a.cc_timeout * (4 if name == "tv" else 1),
        )
        if code != 0:
            cls = "cc-timeout" if code == "timeout" else "cc-error"
            if "panicked" in text:
                cls = "cc-panic"
            return None, cls, text[-2000:]
        code, text = sh(
            [str(self.bins / "sharc-hunt"), "sim", str(exe), "--steps", str(self.a.steps)],
            self.a.sim_timeout,
        )
        return parse_run(text, code)

    # TRLC-LINKS: REQ-TC-052
    def interp(self, opt, c):
        args = [str(self.bins / "sharc-hunt"), "interp", str(c), "-I", str(self.rt)]
        if opt:
            args.append("--opt")
        code, text = sh(args, self.a.sim_timeout)
        return parse_run(text, code)

    # TRLC-LINKS: REQ-TC-052
    def runs(self, c, d):
        """Every configuration and the interpreter on program c: name -> (checksum, class,
        detail), and the configuration whose compilation timed out (or None)."""
        runs = {}
        slow = None
        for k, opts in self.configs.items():
            runs[k] = self.ours((k, opts), c, d)
            if runs[k][1] == "cc-timeout":
                # Compile time is its own category (a performance problem, not a wrong
                # result); the later configurations would mostly time out too.
                slow = k
                break
        if self.a.interp:
            runs["interp"] = self.interp(False, c)
            runs["interp-opt"] = self.interp(True, c)
        return runs, slow

    # TRLC-LINKS: REQ-TC-052
    def check(self, name, c, d):
        """All oracles of program c (in d): the result record."""
        t0 = time.time()
        r = {"name": name}
        want, why = self.oracle(c, d)
        if want is None:
            r.update(status="skip", why=why)
            return r
        r["want"] = want
        runs, slow = self.runs(c, d)
        bad, inconclusive = classify(runs, want)
        r["status"] = "fail" if bad else "cc-timeout" if slow else "pass"
        for key, v in (("bad", bad), ("inconclusive", inconclusive), ("slow", slow)):
            if v:
                r[key] = v
        r["secs"] = round(time.time() - t0, 1)
        return r

    # TRLC-LINKS: REQ-TC-052
    def record(self, r, p):
        """Appends result r of program p; keeps p of a failure under OUT/fail."""
        if r["status"] == "fail":
            f = self.out / "fail" / r["name"]
            f.mkdir(parents=True, exist_ok=True)
            shutil.copy(p, f / "p.c")
            (f / "result.json").write_text(json.dumps(r, indent=1))
        with self.lock:
            with (self.out / "results.jsonl").open("a") as f:
                f.write(json.dumps(r) + "\n")
            print(r["name"], r["status"], ",".join(r.get("bad", {})), flush=True)

    # TRLC-LINKS: REQ-TC-052
    def work(self, seed):
        """Seed's program and its EMI variants, each checked unless already recorded."""
        name = "s%d" % seed
        names = [name] + ["%s-emi%d" % (name, j) for j in range(self.a.emi)]
        if all(n in self.done for n in names):
            return
        d = self.out / "work" / name
        shutil.rmtree(d, ignore_errors=True)
        d.mkdir(parents=True)
        try:
            c = self.gen(seed, d)
        except RuntimeError as e:
            self.record({"name": name, "status": "skip", "why": str(e)[:300]}, None)
            return
        progs = [(name, c)]
        if self.a.emi:
            variants = emi_variants(self.rt, c, (d, self.a.emi, random.Random(seed)))
            progs += [("%s-emi%d" % (name, j), v) for j, v in enumerate(variants)]
        for n, p in progs:
            if n not in self.done:
                self.record(self.check(n, p, d), p)
        shutil.rmtree(d, ignore_errors=True)


# TRLC-LINKS: REQ-TC-052
def verdict(run, want):
    """("bad", record), ("inconclusive", text) or (None, None) for one run against want."""
    got, cls, det = run
    if got is not None:
        return (
            ("bad", {"class": "wrong", "got": got, "want": want}) if got != want else (None, None)
        )
    if inconclusive(cls, det):
        return "inconclusive", cls + ": " + det[:300]
    if cls == "cc-timeout":
        return None, None
    return "bad", {"class": cls, "detail": det}


# TRLC-LINKS: REQ-TC-052
def classify(runs, want):
    """Failures (wrong results, crashes, internal errors) and inconclusive runs (time-outs,
    diagnosed unsupported constructs) of runs against the oracle's checksum want."""
    out = {"bad": {}, "inconclusive": {}}
    for k, run in runs.items():
        kind, v = verdict(run, want)
        if kind:
            out[kind][k] = v
    return out["bad"], out["inconclusive"]


# TRLC-LINKS: REQ-TC-052
def inconclusive(cls, detail):
    """A run that says nothing about the compiler: a time-out, a diagnosed unsupported
    construct or a known open problem."""
    diagnosed = cls == "cc-error" and unsupported(detail)
    return any([cls == "timeout", diagnosed, known(cls, detail)])


# TRLC-LINKS: REQ-TC-052
def known(cls, detail):
    """A failure with an open report: SHARC+ code beyond ISA 0x92AAA does not load (sharc-ld
    and the simulator map 48-bit addresses of block 0 differently)."""
    return cls == "load" and "0x92aaa" in detail.lower().replace("600746", "0x92aaa")


# TRLC-LINKS: REQ-TC-052
def unsupported(detail):
    """A diagnosed unsupported construct (a generator/harness limitation, not a bug); an
    internal error worded as unsupported (IR that no longer verifies) is a bug."""
    if re.search(r"does not verify|internal error|panicked", detail, re.I):
        return False
    return re.search(r"not supported|unsupported|not yet", detail, re.I) is not None


# TRLC-LINKS: REQ-TC-052
def parse_run(text, code):
    if code == "timeout":
        return None, "timeout", "wall clock"
    m = re.search(r"crc=([0-9a-f]{8}) done=([0-9a-f]{8})", text)
    if m and m.group(2) == "0000600d":
        return m.group(1), None, ""
    if m:
        return None, "no-done", text.strip()
    m = re.search(r"error: (\w+): (.*)", text)
    if m:
        return None, m.group(1), m.group(2)
    return None, "crash", text[-2000:]


# TRLC-LINKS: REQ-TC-052
def unexecuted(rt, c, d):
    """Line numbers of program c that the x86-64 gcov profile shows unexecuted (empty if the
    coverage build fails), measured in a fresh directory under d."""
    w = Path(tempfile.mkdtemp(dir=d))
    shutil.copy(c, w / "p.c")
    shutil.copy(rt / "host_rt64.c", w / "host_rt64.c")
    # Compiled separately: linked in one step, gcc names the notes cov-p.gcno and gcov p.c
    # finds no data.
    cov = ["gcc", "-O0", "--coverage", "-w", "-DBH_HOST", "-I", str(rt)]
    steps = [
        ([*cov, "-c", "p.c", "-o", "p.o"], 120),
        ([*cov, "p.o", "host_rt64.c", "-o", "cov"], 120),
        (["./cov"], 10),
        (["gcov", "p.c"], 60),
    ]
    if any(sh(cmd, t, cwd=w)[0] != 0 for cmd, t in steps) or not (w / "p.c.gcov").exists():
        return set()
    dead = set()
    for ln in (w / "p.c.gcov").read_text().splitlines():
        parts = ln.split(":", 2)
        if len(parts) == 3 and parts[0].strip() == "#####":
            dead.add(int(parts[1]))
    return dead


# TRLC-LINKS: REQ-TC-052
def candidates(lines, dead):
    """Indices of the lines that are unexecuted (1-based numbers in dead) and deletable."""
    return [i for i, s in enumerate(lines) if i + 1 in dead and deletable(s)]


# TRLC-LINKS: REQ-TC-052
def emi_variants(rt, c, how):
    """Up to k EMI variants of program c (how = (directory, k, random generator)): plain
    expression statements the profile shows unexecuted deleted at random. Coverage only steers
    the mutation; every variant gets its own oracle, so an imprecise profile costs nothing."""
    d, k, rnd = how
    lines = Path(c).read_text().splitlines()
    cand = candidates(lines, unexecuted(rt, c, d))
    out = []
    for j in range(k if cand else 0):
        p = rnd.choice([0.2, 0.5, 0.9])
        drop = {i for i in cand if rnd.random() < p}
        if drop:
            out.append(d / ("emi%d.c" % j))
            out[-1].write_text(
                "\n".join("" if i in drop else s for i, s in enumerate(lines)) + "\n"
            )
    return out


STMT = re.compile(r"^\s*[^{}]*;\s*(/\*.*\*/)?\s*$")
DECL = re.compile(
    r"^\s*(static|const|volatile|struct|union|u?int\d+_t|int|unsigned|long|char|return|break|continue|goto)\b"
)


# TRLC-LINKS: REQ-TC-052
def deletable(s):
    """A one-line expression statement (no declaration, jump or brace)."""
    return (
        STMT.match(s) is not None
        and DECL.match(s) is None
        and ":" not in s.split("/*")[0].replace("::", "")
    )


# TRLC-LINKS: REQ-TC-052
def prepare_rt(out, csmith_include):
    """OUT/rt: this directory's rt/ files and Csmith's safe_math.h without its float and double
    helpers (they need <float.h> and <math.h>; the programs use no floating point). None: an
    empty one, for programs that are not Csmith's."""
    rt = out / "rt"
    rt.mkdir(parents=True, exist_ok=True)
    for f in (HERE / "rt").iterdir():
        shutil.copy(f, rt / f.name)
    if csmith_include is None:
        (rt / "safe_math.h").write_text("")
        return rt
    text = (Path(csmith_include) / "safe_math.h").read_text()
    cut = text.index("#ifdef __STDC__\nfloat fabsf(float);")
    (rt / "safe_math.h").write_text(text[:cut] + "\n#endif\n")
    return rt


# TRLC-LINKS: REQ-TC-052
def load_done(results):
    done = set()
    if results.exists():
        for ln in results.read_text().splitlines():
            with contextlib.suppress(ValueError, KeyError):
                done.add(json.loads(ln)["name"])
    return done


# TRLC-LINKS: REQ-TC-052
def parse_args():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", required=True)
    ap.add_argument("--bins", required=True, help="directory of sharc-cc, sharc-cc-tv, sharc-hunt")
    ap.add_argument("--seeds", default="1:100", help="FIRST:COUNT")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument(
        "--configs",
        default=",".join(CONFIGS),
        help="sharc-cc configurations, each with @CPU for another processor (fast reassociates float sums: not for --gen dsp or rings)",
    )
    ap.add_argument("--gen", choices=["csmith", *OWN], default="csmith")
    ap.add_argument("--csmith", default="", help="extra csmith options")
    ap.add_argument(
        "--csmith-include",
        default=os.path.expanduser("~/.local/opt/csmith/usr/include"),
        help="directory of Csmith's safe_math.h",
    )
    ap.add_argument("--emi", type=int, default=0, help="EMI variants per program")
    ap.add_argument("--no-interp", dest="interp", action="store_false")
    ap.add_argument("--steps", type=int, default=200_000_000)
    ap.add_argument("--host-timeout", type=int, default=5)
    ap.add_argument("--cc-timeout", type=int, default=120)
    ap.add_argument("--sim-timeout", type=int, default=600)
    return ap.parse_args()


# TRLC-LINKS: REQ-TC-052
def main():
    a = parse_args()
    nice()
    h = Hunt(a)
    first, count = (int(x) for x in a.seeds.split(":"))
    with ThreadPoolExecutor(a.jobs) as ex:
        list(ex.map(h.work, range(first, first + count)))


if __name__ == "__main__":
    sys.exit(main())
