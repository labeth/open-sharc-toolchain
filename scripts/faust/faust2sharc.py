#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-BENCH
"""Faust front end: a Faust .dsp file -> C (Faust's C backend) -> one C file sharc-cc compiles.

    python3 scripts/faust/faust2sharc.py NAME DSP -o OUT.c [--bench] [--faust faust]
            [--sharc-cc BIN [--exact] [-S]] [--sir FAUST_SIR]

Faust is run as `faust -lang c -single -cn NAME` (binary32 throughout, the class named NAME).
Its output is made self-contained for sharc-cc:

- `#include <stdlib.h>` is dropped and so are `newNAME()` / `deleteNAME()`, the only users of
  calloc/free: libsharc-rt has no heap, and a program places the DSP struct itself (static);
- the UI and metadata glue types the generated code refers to (`UIGlue`, `MetaGlue`, normally
  supplied by a Faust architecture file) are declared here from the calls the code makes, and
  so are the integer `max` and `min` the code calls (also an architecture file's);
- with `--bench`, a sharc-bench harness is appended: `bench_init()` fills the inputs with
  deterministic noise and runs `initNAME(dsp, 48000)`, `bench_run()` computes 8 blocks of 32
  frames, and `out[]` holds every output channel, frame-major.

`--sir FAUST_SIR` also writes the program through Faust's SIR backend (tools/faust-sir):
OUT.sir (the module, `FAUST_SIR -lang sir -single -cn NAME`) and OUT_h.c (the prelude, the
module's functions declared, and the harness with --bench). `sharc-bench OUT.c --sim
OUT_h.c,OUT.sir` runs it against the x86 build of OUT.c. The same licence gate applies to the
module's metadata.

Licence gate: the generated C carries the licences of the Faust library functions it was built
from (their `declare ... license` metadata, which Faust copies into the C). A library that
emits no metadata for a function (delays.lib's de.delay, for example) is not seen here, so the
.dsp sources also name every library function they use and its licence (reviewed by hand). Only code under the
licences in ALLOWED (permissive, or the LGPL with the Faust exception, which frees the compiled
code) is written; anything else, or a library function in UNDECLARED that is not listed there,
stops the script. `--sharc-cc` also compiles the result with sharc-cc -O2 -ffast-math, to an
object or with `-S` to assembly; `--exact` leaves out -ffast-math (division correctly rounded,
fminf/fmaxf with C's NaN rules, docs/libm.md). Fast math is the default for Faust code: the
282 runnable programs of the Faust differential test stay within its tolerance with it
(docs/faust.md), and it lets fminf/fmaxf be single MIN/MAX instructions and division a
reciprocal and two Newton steps.
"""
import argparse
import os
import re
import subprocess
import sys
import tempfile

# Licence strings Faust copies from the libraries' metadata that may enter this repository.
ALLOWED = {
    "MIT-style STK-4.3 license",
    "LGPL with exception",
}

# Library functions without their own `license` declaration whose licence was checked by hand
# in the library source: the section header that covers them.
UNDECLARED = {
    "reverbs.lib/jcrev": "MIT-style STK-4.3 license (reverbs.lib, J. O. Smith's section header)",
    "filters.lib/lowpass0_highpass1":
        "MIT-style STK-4.3 license (declared without the license key in filters.lib)",
}

# PRELUDE and HARNESS are pasted into the generated C, so they are MIT (LICENSES/MIT.txt), not
# under the script's GPL: a program built with the toolchain is never bound by the GPL (README).
PRELUDE = r"""
/* ---- faust2sharc prelude (MIT, this repository) ---- */
#define FAUSTFLOAT float
/* The UI and metadata interfaces of Faust's C output, declared from the calls it makes. */
typedef struct {
    void *uiInterface;
    void (*openTabBox)(void *ui, const char *label);
    void (*openHorizontalBox)(void *ui, const char *label);
    void (*openVerticalBox)(void *ui, const char *label);
    void (*closeBox)(void *ui);
    void (*addButton)(void *ui, const char *label, FAUSTFLOAT *zone);
    void (*addCheckButton)(void *ui, const char *label, FAUSTFLOAT *zone);
    void (*addVerticalSlider)(void *ui, const char *label, FAUSTFLOAT *zone, FAUSTFLOAT init,
                              FAUSTFLOAT min, FAUSTFLOAT max, FAUSTFLOAT step);
    void (*addHorizontalSlider)(void *ui, const char *label, FAUSTFLOAT *zone, FAUSTFLOAT init,
                                FAUSTFLOAT min, FAUSTFLOAT max, FAUSTFLOAT step);
    void (*addNumEntry)(void *ui, const char *label, FAUSTFLOAT *zone, FAUSTFLOAT init,
                        FAUSTFLOAT min, FAUSTFLOAT max, FAUSTFLOAT step);
    void (*addHorizontalBargraph)(void *ui, const char *label, FAUSTFLOAT *zone, FAUSTFLOAT min,
                                  FAUSTFLOAT max);
    void (*addVerticalBargraph)(void *ui, const char *label, FAUSTFLOAT *zone, FAUSTFLOAT min,
                                FAUSTFLOAT max);
    void (*declare)(void *ui, FAUSTFLOAT *zone, const char *key, const char *value);
} UIGlue;
typedef struct {
    void *metaInterface;
    void (*declare)(void *meta, const char *key, const char *value);
} MetaGlue;
/* Integer max and min, which Faust's C output calls and its architecture files define. */
static inline int max(int a, int b) { return a < b ? b : a; }
static inline int min(int a, int b) { return a < b ? a : b; }
/* ---- Faust output ---- */
"""

HARNESS = r"""
/* ---- sharc-bench harness (MIT, this repository) ---- */
#define BENCH_B 32
#define BENCH_NBLK 8
#define BENCH_NIN {nin}
#define BENCH_NOUT {nout}
static {name} bench_dsp;
static float bench_in[BENCH_NIN > 0 ? BENCH_NIN : 1][BENCH_B * BENCH_NBLK];
static float bench_buf[BENCH_NOUT][BENCH_B];
float out[BENCH_B * BENCH_NBLK * BENCH_NOUT];
static unsigned bench_rng = 12345u;
static float bench_rnd(void)
{{
    bench_rng = bench_rng * 1664525u + 1013904223u;
    return (float)(int)(bench_rng >> 9) * (1.0f / 4194304.0f) - 1.0f;
}}

void bench_init(void)
{{
    for (int c = 0; c < BENCH_NIN; c++)
        for (int i = 0; i < BENCH_B * BENCH_NBLK; i++)
            bench_in[c][i] = 0.5f * bench_rnd();
    init{name}(&bench_dsp, 48000);
}}

void bench_run(void)
{{
    float *ins[BENCH_NIN > 0 ? BENCH_NIN : 1];
    float *outs[BENCH_NOUT];
    for (int c = 0; c < BENCH_NOUT; c++)
        outs[c] = bench_buf[c];
    for (int b = 0; b < BENCH_NBLK; b++) {{
        for (int c = 0; c < BENCH_NIN; c++)
            ins[c] = &bench_in[c][b * BENCH_B];
        compute{name}(&bench_dsp, BENCH_B, ins, outs);
        for (int i = 0; i < BENCH_B; i++)
            for (int c = 0; c < BENCH_NOUT; c++)
                out[(b * BENCH_B + i) * BENCH_NOUT + c] = bench_buf[c][i];
    }}
}}
"""


# ENGMODEL-LINKS: DO-TC-FAUST-PROGRAM
def run_faust(faust, name, dsp):
    with tempfile.TemporaryDirectory() as t:
        c = os.path.join(t, name + ".c")
        r = subprocess.run([faust, "-lang", "c", "-single", "-cn", name, dsp, "-o", c],
                           check=False)
        if r.returncode != 0:
            sys.exit("faust2sharc: faust failed on %s" % dsp)
        with open(c) as f:
            return f.read()


def library_metadata(code):
    """(licences by metadata key, library functions used) from the generated metadata."""
    meta = re.findall(r'declare\(m->metaInterface, "([^"]*)", "([^"]*)"\)', code)
    licences = {k: v for k, v in meta if k.endswith("license")}
    used = sorted({k.split(":")[0] for k, _ in meta if re.match(r"[a-z]+\.lib/[a-z_0-9]+:", k)})
    return licences, used


def undeclared(fn, licences):
    """Whether a library function has neither its own nor its library's licence declared."""
    lib = fn.split("/")[0]
    return fn + ":license" not in licences and lib + "/license" not in licences


def check_licences(code):
    """The licences of the library code in `code`; exits on one that may not enter the
    repository."""
    licences, used = library_metadata(code)
    bad = {k: v for k, v in licences.items() if v not in ALLOWED}
    missing = [fn for fn in used if undeclared(fn, licences) and fn not in UNDECLARED]
    bad.update(dict.fromkeys(missing, "no licence declared and not checked by hand (UNDECLARED)"))
    for k, v in sorted(bad.items()):
        print("faust2sharc: licence not allowed in this repository: %s: %s" % (k, v),
              file=sys.stderr)
    if bad:
        sys.exit(1)
    notes = sorted(set(licences.items()))
    return notes + [(fn, UNDECLARED[fn]) for fn in used if fn in UNDECLARED]


def adapt(code, name):
    """Faust's C output without its heap and stdlib.h use."""
    code = code.replace("#include <stdlib.h>\n", "")
    for pat in (r"\n%s\* new%s\(\) \{.*?\n\}\n" % (name, name),
                r"\nvoid delete%s\(%s\* dsp\) \{.*?\n\}\n" % (name, name)):
        code, n = re.subn(pat, "\n", code, flags=re.S)
        if n != 1:
            sys.exit("faust2sharc: unexpected Faust output (allocation function not found)")
    return code


MEMBER = re.compile(r"^\s+[A-Za-z_][\w ]*?\b(\w+)(?:\[(\d+)\])?;\s*$")


def scalars_first(code, name):
    """The DSP struct's members reordered: scalars first, most used in compute first, then
    the arrays, smallest first (Faust's C names members only through the struct, so their
    order is free). Hot scalars then sit within the 6-bit offset of the struct pointer,
    where loads and stores pack beside computations (research note packing D3)."""
    end = code.find("\n} %s;\n" % name)
    start = code.rfind("typedef struct {\n", 0, end)
    if end < 0 or start < 0:
        sys.exit("faust2sharc: unexpected Faust output (struct %s not found)" % name)
    start += len("typedef struct {\n")
    lines = code[start:end].split("\n")
    members = [MEMBER.match(l) for l in lines]
    if not all(members):
        return code
    body = re.search(r"\nvoid compute%s\(.*?\n\}\n" % re.escape(name), code, flags=re.S)
    text = body.group(0) if body else ""
    uses = {mm.group(1): len(re.findall(r"\b%s\b" % mm.group(1), text)) for mm in members}
    order = sorted(range(len(lines)), key=lambda k: (
        int(members[k].group(2) or 1) > 1, int(members[k].group(2) or 1),
        -uses[members[k].group(1)], k))
    new = "\n".join(lines[k] for k in order)
    return code[:start] + new + code[end:]


def channels(code, name, what):
    m = re.search(r"int getNum%s%s\([^)]*\) \{\s*return (\d+);" % (what, name), code)
    if not m:
        sys.exit("faust2sharc: no getNum%s in the Faust output" % what)
    return int(m.group(1))


SIR_DECLS = r"""
#include <math.h>
typedef struct {{ float w[{words}]; }} {name};
void metadata{name}(MetaGlue* m);
int getSampleRate{name}({name}* dsp);
int getNumInputs{name}({name}* dsp);
int getNumOutputs{name}({name}* dsp);
void classInit{name}(int sample_rate);
void instanceResetUserInterface{name}({name}* dsp);
void instanceClear{name}({name}* dsp);
void instanceConstants{name}({name}* dsp, int sample_rate);
void instanceInit{name}({name}* dsp, int sample_rate);
void init{name}({name}* dsp, int sample_rate);
void buildUserInterface{name}({name}* dsp, UIGlue* ui_interface);
void compute{name}({name}* dsp, int count, FAUSTFLOAT** inputs, FAUSTFLOAT** outputs);
"""


# TRLC-LINKS: REQ-TC-055
# ENGMODEL-LINKS: FLOW-TC-FAUST-SIR, IF-TC-FAUST-SIR, DO-TC-FAUST-PROGRAM, DO-TC-SIR-MODULE
def run_faust_sir(faust, name, dsp):
    r = subprocess.run([faust, "-lang", "sir", "-single", "-cn", name, dsp],
                       capture_output=True, text=True, check=False)
    if r.returncode != 0:
        sys.exit("faust2sharc: faust -lang sir failed on %s: %s" % (dsp, r.stderr.strip()))
    return r.stdout


# TRLC-LINKS: REQ-TC-055
def sir_header(text, name):
    """(struct words, inputs, outputs) from the module's class comment."""
    m = re.search(r"^; faust-sir class %s words (\d+) inputs (\d+) outputs (\d+)$" % name, text,
                  re.M)
    if not m:
        sys.exit("faust2sharc: no faust-sir class line in the SIR output")
    return int(m.group(1)), int(m.group(2)), int(m.group(3))


# TRLC-LINKS: REQ-TC-055
def write_sir(a, notes):
    """OUT.sir and OUT_h.c (`--sir`)."""
    text = run_faust_sir(a.sir, a.name, a.dsp)
    meta = re.findall(r'^; faust-sir declare\("((?:[^"\\]|\\.)*)", "((?:[^"\\]|\\.)*)"\)$',
                      text, re.M)
    check_licences("\n".join('declare(m->metaInterface, "%s", "%s")' % kv for kv in meta))
    words, nin, nout = sir_header(text, a.name)
    base = os.path.splitext(a.out)[0]
    lines = [re.sub(r"^(/\*| \*/?)\s?", "", x).replace(" */", "")
             for x in header(a, notes).splitlines()]
    with open(base + ".sir", "w") as f:
        f.write("".join("; %s\n" % x for x in lines) + text)
    h = header(a, notes) + PRELUDE + SIR_DECLS.format(words=max(1, words), name=a.name)
    if a.bench:
        h += HARNESS.format(name=a.name, nin=nin, nout=nout)
    with open(base + "_h.c", "w") as f:
        f.write(h)


def parse_args():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("name")
    ap.add_argument("dsp")
    ap.add_argument("-o", "--out", required=True)
    ap.add_argument("--bench", action="store_true", help="append the sharc-bench harness")
    ap.add_argument("--faust", default="faust")
    ap.add_argument("--sharc-cc", help="also compile with this sharc-cc binary")
    ap.add_argument("--exact", action="store_true",
                    help="with --sharc-cc: no -ffast-math (the default is -O2 -ffast-math)")
    ap.add_argument("--fast", action="store_true",
                    help="with --sharc-cc: -ffast-math (the default; kept for old command lines)")
    ap.add_argument("-S", action="store_true", help="with --sharc-cc: assembly, not an object")
    ap.add_argument("--sir", metavar="FAUST_SIR",
                    help="also write OUT.sir and OUT_h.c through this faust's SIR backend")
    ap.add_argument("--scalars-first", action="store_true",
                    help="reorder the DSP struct: scalars (most used first), then arrays "
                         "(smallest first)")
    return ap.parse_args()


def header(a, notes):
    head = ["/* Generated by scripts/faust/faust2sharc.py (docs/faust.md), Faust 2.79.3:",
            " *   python3 scripts/faust/faust2sharc.py %s %s -o %s%s"
            % (a.name, a.dsp, a.out, " --bench" if a.bench else ""),
            " * Faust's C output of that source; licences of the Faust library code in it"
            " (docs/third-party.md):"]
    head += [" *   %s: %s" % kv for kv in notes] or [" *   none: the source uses no library code"]
    head.append(" * The prelude and harness are this repository's own code (MIT). */")
    return "\n".join(head) + "\n"


def compile_with(a):
    if a.exact and a.fast:
        sys.exit("faust2sharc: --exact and --fast exclude each other")
    flags = ["-O2"] + ([] if a.exact else ["-ffast-math"])
    mode = "-S" if a.S else "-c"
    dst = os.path.splitext(a.out)[0] + (".s" if a.S else ".o")
    subprocess.run([a.sharc_cc, mode, *flags, a.out, "-o", dst], check=True)


def main():
    a = parse_args()
    code = run_faust(a.faust, a.name, a.dsp)
    notes = check_licences(code)
    code = adapt(code, a.name)
    if a.scalars_first:
        code = scalars_first(code, a.name)
    text = header(a, notes) + PRELUDE + code
    if a.bench:
        text += HARNESS.format(name=a.name, nin=channels(code, a.name, "Inputs"),
                               nout=channels(code, a.name, "Outputs"))
    with open(a.out, "w") as f:
        f.write(text)
    if a.sir:
        write_sir(a, notes)
    if a.sharc_cc:
        compile_with(a)


if __name__ == "__main__":
    main()
