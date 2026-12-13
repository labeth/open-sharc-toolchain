#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-BENCH
"""Differential test of sharc-cc on Faust programs: the simulator against x86 builds.

    python3 scripts/faust/difftest.py DSP... --work DIR [--sets O2,Os,fast] [--frames L]
            [--settings N] [--jobs 2] [--timeout S] [--wav DIR] [--json FILE]
            [--resume FILE.jsonl] [--via c|sir|both --faust-sir FAUST]
            [--cpus 2146x,2156x]

For each Faust program the C is generated once (`faust -lang c -single`, made
self-contained as in faust2sharc.py) and a test harness is appended. The harness feeds
deterministic signals to every input channel, one after another, each from a cleared DSP
state: an impulse, a logarithmic sine sweep (20 Hz to 20 kHz), uniform noise and a
Karplus-Strong pluck (110 Hz). It runs them under N parameter settings: the defaults, then
N-1 settings drawn uniformly from each slider's range by a fixed generator. Buttons and check
boxes are pressed for the first half of each signal. The output of every channel lands in
`out[]`.

Each program is then run
- in the simulator, compiled by sharc-cc in each flag set (`sharc-bench FILE --json
  --host-words`; `fast` is `-O2 -ffast-math`);
- on x86, built by sharc-bench's x86 oracle: the same C, binary32 SSE arithmetic, no
  contraction, FTZ/DAZ, and this toolchain's libm compiled for x86. `O2` and `Os` must equal it
  bit for bit (NaNs of either sign or payload count as equal);
- on x86 against glibc's libm (`$CC -O2 -ffp-contract=off`, FTZ/DAZ), for information: the
  distance between the two libms, not a verdict; and the same with `-ffast-math -mrecip=all`
  (reciprocal-estimate division, as sharc-cc's fast math divides), and Faust's binary64
  output. The distances of the last two from the first measure the program's sensitivity to
  rounding: `fast` is `close` within 1e-4 of the peak or within 10 times the larger one.

Differences are reported as the largest absolute error and that error relative to the peak of
the reference output. Programs that need what the target cannot have are skipped with the
reason: soundfiles, foreign C functions (a header of their own), a Faust compile error.
`--wav DIR` also writes the simulator output of each flag set, the x86 output and their
difference as 32-bit float WAV files.

The DSP state, Faust's tables and the outputs are placed in DDR2, and so is the code other than
`compute`, so that large programs fit the 21469 (docs/abi.md).

`--via sir` compiles the program with Faust's SIR backend instead (tools/faust-sir,
`FAUST -lang sir`): the simulator runs the same harness linked with the `.sir` module, the x86
build is still Faust's C output, so the verdicts mean the same. `--via both` runs both paths and
also compares their simulator words (`sir_vs_c`, which must be 0 differences in every set,
fast math included) and cycles.

`--cpus` lists the processors to run on (default `2146x`): `2156x` compiles each path with
`-mcpu=adsp-2156x` and runs it on the simulator's SHARC+ core (`sharc-bench --cpu`), with the
same verdicts and `sir_vs_c`. The first processor's results are `sets`, each other's
`targets[cpu]`, whose sets also compare their words with the first processor's (`vs_cpu`): in
`O2` and `Os` they must be identical (`TARGET-DIFFERS` otherwise), in `fast` the distance is
information.

A run that fetches outside the program's code (a return to a bad address, a jump through a
clobbered register), stops in the simulator or exits with another code is `CRASH`, with
sharc-bench's report of where it came from; past `--max-steps` instructions or `--timeout`
seconds it is `TIMEOUT`, any other failure `FAIL`. With `--via both` a failure of the C path
alone is `C-CRASH`, `C-TIMEOUT` or `C-FAIL`.

GPL or unlicensed Faust code may be tested this way, but the generated C stays in `--work`,
outside the repository.
"""
import argparse
import concurrent.futures
import json
import math
import os
import re
import struct
import subprocess
import sys

sys.dont_write_bytecode = True  # no __pycache__ in the repository
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import faust2sharc  # noqa: E402

NAME = "fd"
RATE = 48000
SIGNALS = ("impulse", "sweep", "noise", "pluck")
SET_FLAGS = {"O2": [], "Os": ["--os"], "fast": ["--fast"]}
EXACT_SETS = {"O2", "Os"}
# Verdicts of a run whose words were compared without a failure (`differs`: fast math, beyond
# `close`).
PASSING = ("exact", "close", "differs")
CPUS = {"2146x": "adsp-2146x", "2156x": "adsp-2156x"}
ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../.."))

# Faust's table sub-containers (`newNAMESIG0()` in classInit) allocate with calloc, which the
# target lacks (docs/faust.md); the harness supplies a bump allocator under other names.
# ALLOC and HARNESS are pasted into the generated test programs, so they are MIT
# (LICENSES/MIT.txt), not under the script's GPL (README, Licences).
ALLOC = r"""
/* ---- faust difftest allocator (MIT, this repository; scripts/faust/difftest.py) ---- */
#define calloc dt_calloc
#define free dt_free
static float dt_heap[1 << 16] __attribute__((section(".ext2")));
static unsigned long dt_hp;
static void *dt_calloc(unsigned long n, unsigned long size)
{
    unsigned long words = (n * size + sizeof(float) - 1) / sizeof(float);
    if (dt_hp + words > sizeof dt_heap / sizeof dt_heap[0])
        return 0;
    void *p = &dt_heap[dt_hp];
    dt_hp += words;
    return p;
}
static void dt_free(void *p) { (void)p; }
"""

HARNESS = r"""
/* ---- faust difftest harness (MIT, this repository; scripts/faust/difftest.py) ---- */
#define DT_B 32
#define DT_L {frames}
#define DT_NSIG 4
#define DT_NSET {nset}
#define DT_NIN {nin}
#define DT_NOUT {nout}
#define DT_MAXZ 128
#define DT_P 436
static {name} dt_dsp __attribute__((section(".ext2")));
float out[DT_NSET * DT_NSIG * DT_L * DT_NOUT] __attribute__((section(".ext2")));
static float dt_ibuf[DT_NIN > 0 ? DT_NIN : 1][DT_B];
static float dt_obuf[DT_NOUT][DT_B];
static float dt_pl[DT_NIN > 0 ? DT_NIN : 1][DT_P];
struct dt_zone {{ float *z; float init, lo, hi; int button; }};
static struct dt_zone dt_zones[DT_MAXZ];
static int dt_nz;
static unsigned dt_rng;
static float dt_u(void)
{{
    dt_rng = dt_rng * 1664525u + 1013904223u;
    return (float)(int)(dt_rng >> 8) * (1.0f / 16777216.0f);
}}
static void dt_add(float *z, float init, float lo, float hi, int button)
{{
    if (dt_nz < DT_MAXZ) {{
        dt_zones[dt_nz].z = z;
        dt_zones[dt_nz].init = init;
        dt_zones[dt_nz].lo = lo;
        dt_zones[dt_nz].hi = hi;
        dt_zones[dt_nz].button = button;
        dt_nz++;
    }}
}}
static void dt_box(void *ui, const char *l) {{ (void)ui; (void)l; }}
static void dt_close(void *ui) {{ (void)ui; }}
static void dt_button(void *ui, const char *l, float *z) {{ (void)ui; (void)l; dt_add(z, 0.0f, 0.0f, 1.0f, 1); }}
static void dt_slider(void *ui, const char *l, float *z, float init, float lo, float hi, float st)
{{
    (void)ui; (void)l; (void)st;
    dt_add(z, init, lo, hi, 0);
}}
static void dt_bar(void *ui, const char *l, float *z, float lo, float hi)
{{
    (void)ui; (void)l; (void)z; (void)lo; (void)hi;
}}
static void dt_decl(void *ui, float *z, const char *k, const char *v) {{ (void)ui; (void)z; (void)k; (void)v; }}

/* Setting 0: the defaults; setting s > 0: every slider uniform in its range. */
static void dt_params(int s)
{{
    for (int k = 0; k < dt_nz; k++) {{
        if (dt_zones[k].button)
            continue;
        float v = dt_zones[k].init;
        if (s > 0)
            v = dt_zones[k].lo + dt_u() * (dt_zones[k].hi - dt_zones[k].lo);
        *dt_zones[k].z = v;
    }}
}}
static void dt_buttons(float v)
{{
    for (int k = 0; k < dt_nz; k++)
        if (dt_zones[k].button)
            *dt_zones[k].z = v;
}}

/* Sine of pi * p for p in [-1, 1): a parabola, + - * and fabsf only. */
static float dt_sin(float p) {{ return 4.0f * p * (1.0f - fabsf(p)); }}

static float dt_ph[DT_NIN > 0 ? DT_NIN : 1], dt_inc;
static void dt_start(int g)
{{
    dt_inc = 2.0f * 20.0f / {rate}.0f;
    for (int c = 0; c < DT_NIN; c++) {{
        dt_ph[c] = 0.0f;
        for (int k = 0; k < DT_P; k++)
            dt_pl[c][k] = g == 3 ? dt_u() - 0.5f : 0.0f;
    }}
}}
/* Frame i of signal g on input channel c. */
static float dt_sig(int g, int c, int i)
{{
    float a = 1.0f - 0.125f * (float)c;
    if (g == 0)
        return i == c ? 1.0f : 0.0f;
    if (g == 1) {{
        float p = dt_ph[c] + dt_inc;
        if (p >= 1.0f)
            p = p - 2.0f;
        dt_ph[c] = p;
        return 0.5f * a * dt_sin(p);
    }}
    if (g == 2)
        return a * (dt_u() - 0.5f);
    int k = i % DT_P;
    int k1 = k + 1 == DT_P ? 0 : k + 1;
    float y = dt_pl[c][k];
    dt_pl[c][k] = 0.498f * (y + dt_pl[c][k1]);
    return a * y;
}}

static UIGlue dt_ui = {{0, dt_box, dt_box, dt_box, dt_close, dt_button, dt_button, dt_slider,
                       dt_slider, dt_slider, dt_bar, dt_bar, dt_decl}};

void bench_init(void)
{{
    dt_rng = 12345u;
    init{name}(&dt_dsp, {rate});
    buildUserInterface{name}(&dt_dsp, &dt_ui);
}}

static void dt_block(int base, int g, int i0)
{{
    float *ins[DT_NIN > 0 ? DT_NIN : 1];
    float *outs[DT_NOUT];
    for (int c = 0; c < DT_NIN; c++) {{
        ins[c] = dt_ibuf[c];
        for (int i = 0; i < DT_B; i++)
            dt_ibuf[c][i] = dt_sig(g, c, i0 + i);
    }}
    for (int c = 0; c < DT_NOUT; c++)
        outs[c] = dt_obuf[c];
    dt_buttons(i0 < DT_L / 2 ? 1.0f : 0.0f);
    compute{name}(&dt_dsp, DT_B, ins, outs);
    for (int i = 0; i < DT_B; i++)
        for (int c = 0; c < DT_NOUT; c++)
            out[(base + i0 + i) * DT_NOUT + c] = dt_obuf[c][i];
}}

void bench_run(void)
{{
    for (int s = 0; s < DT_NSET; s++)
        for (int g = 0; g < DT_NSIG; g++) {{
            dt_params(s);
            instanceClear{name}(&dt_dsp);
            dt_start(g);
            for (int i0 = 0; i0 < DT_L; i0 += DT_B) {{
                dt_inc = dt_inc * {ratio}f;
                dt_block((s * DT_NSIG + g) * DT_L, g, i0);
            }}
        }}
}}
"""

# The harness of the SIR path: the prelude, the DSP struct as a block of its size, the
# functions the harness calls, then the same harness text as the C path.
SIR_DECLS = r"""
#include <math.h>
typedef struct {{ float w[{words}]; }} {name};
void init{name}({name}* dsp, int sample_rate);
void instanceClear{name}({name}* dsp);
void buildUserInterface{name}({name}* dsp, UIGlue* ui_interface);
void compute{name}({name}* dsp, int count, FAUSTFLOAT** inputs, FAUSTFLOAT** outputs);
"""

HOST_MAIN = os.path.join(ROOT, "crates/sharc-bench/host/host_main.c")
# The C library headers Faust's C output includes; any other header is a foreign function's.
C_HEADERS = {"math.h", "stdint.h", "stdlib.h", "string.h"}


class Skip(Exception):
    """A program the toolchain cannot have, with the reason."""


# TRLC-LINKS: REQ-TC-070
def faust_c(dsp, faust, precision="-single"):
    """Faust's C output of `dsp` (class NAME), run from the program's directory."""
    r = subprocess.run([faust, "-lang", "c", precision, "-cn", NAME, os.path.basename(dsp)],
                       cwd=os.path.dirname(os.path.abspath(dsp)), capture_output=True,
                       text=True, timeout=300, check=False)
    if r.returncode != 0:
        raise Skip("faust: " + (r.stderr.strip().splitlines() or ["failed"])[-1][:120])
    return r.stdout


# TRLC-LINKS: REQ-TC-070
def unsupported(code):
    """The reason the target cannot run this Faust output, or None."""
    if "Soundfile" in code:
        return "soundfile (needs files and a loader)"
    own = re.findall(r'#include "([^"]+)"', code)
    # Headers other than the C library's that Faust includes itself (`<bass.h>`: an STK
    # instrument's foreign functions, ffunction in the .dsp).
    own += [h for h in re.findall(r"#include <([^>]+)>", code) if h not in C_HEADERS]
    if own:
        return "foreign C function (%s)" % ", ".join(own)
    return None


# Placement for the 21469 (docs/abi.md): the DSP state, tables and outputs go to DDR2
# (`.ext2`, the large data region), and the code that runs once per signal or less (everything
# but compute) to DDR2 code, so that large programs fit; compute stays in internal memory.
EXT_DATA = '__attribute__((section(".ext2"))) '
EXT_CODE = '__attribute__((section(".exttext"))) '


# TRLC-LINKS: REQ-TC-070
def place(code):
    """Faust's C output with its file-scope tables and cold functions in DDR2."""
    code = re.sub(r"(?m)^(static (?:float|int) \w+\[\d+\];)", EXT_DATA + r"\1", code)
    cold = r"(?m)^((?:static )?(?:void|int|%s\*?) (?!compute%s\b)\w+\()" % (NAME, NAME)
    return re.sub(cold, EXT_CODE + r"\1", code)


# TRLC-LINKS: REQ-TC-070
def program_c(code, frames, nset):
    """The generated C with the prelude and the harness: (text, inputs, outputs)."""
    why = unsupported(code)
    if why:
        raise Skip(why)
    try:
        code = faust2sharc.adapt(code, NAME)
    except SystemExit as e:
        raise Skip(str(e)) from e
    nin = faust2sharc.channels(code, NAME, "Inputs")
    nout = faust2sharc.channels(code, NAME, "Outputs")
    if nout == 0:
        raise Skip("no outputs")
    ratio = (1000.0 ** (1.0 / frames)) ** 32
    alloc = ALLOC if "calloc(" in code else ""
    text = faust2sharc.PRELUDE + alloc + place(code) + HARNESS.format(
        name=NAME, frames=frames, nset=nset, nin=nin, nout=nout, rate=RATE,
        ratio=repr(float(struct.unpack("f", struct.pack("f", ratio))[0])))
    return text, nin, nout


# TRLC-LINKS: REQ-TC-151
def faust_sir(dsp, faust):
    """Faust's SIR output of `dsp` (class NAME), run from the program's directory."""
    r = subprocess.run([faust, "-lang", "sir", "-single", "-cn", NAME, os.path.basename(dsp)],
                       cwd=os.path.dirname(os.path.abspath(dsp)), capture_output=True,
                       text=True, timeout=300, check=False)
    if r.returncode != 0:
        raise Skip("faust -lang sir: " + (r.stderr.strip().splitlines() or ["failed"])[-1][:120])
    return r.stdout


# TRLC-LINKS: REQ-TC-151
def place_sir(text):
    """The SIR placement of place(): every function but compute in DDR2 code, the tables
    (zero-initialised globals) in DDR2 data."""
    out = []
    for line in text.splitlines():
        placed = line
        if line.startswith("func @") and not line.startswith("func @_compute%s(" % NAME):
            placed = line[:-2] + " section @.exttext {"
        elif line.startswith("global @_") and " = [" not in line:
            placed = line + " section @.ext2"
        out.append(placed)
    return "\n".join(out) + "\n"


# TRLC-LINKS: REQ-TC-151
def sir_program(res, a):
    """Writes the SIR module and its harness next to the C program (`sim`: their paths)."""
    text = faust_sir(res["dsp"], a.faust_sir)
    m = re.search(r"^; faust-sir class %s words (\d+) inputs (\d+) outputs (\d+)$" % NAME,
                  text, re.M)
    if not m:
        raise Skip("faust -lang sir: no class header")
    if (int(m.group(2)), int(m.group(3))) != (res["nin"], res["nout"]):
        raise RuntimeError("SIR and C channel counts differ")
    base = res["path"][:-2]
    with open(base + "_k.sir", "w") as f:
        f.write(place_sir(text))
    with open(res["path"]) as f:
        harness = f.read().split("/* ---- faust difftest harness", 1)[1]
    decls = SIR_DECLS.format(words=max(1, int(m.group(1))), name=NAME)
    with open(base + "_h.c", "w") as f:
        f.write(faust2sharc.PRELUDE + decls + "/* ---- faust difftest harness" + harness)
    res["sim"] = [base + "_h.c", base + "_k.sir"]


# TRLC-LINKS: REQ-TC-070, REQ-TC-525
def run_sim(res, job, a):
    """(simulator words, x86-oracle words, cycles) of one flag set, or raises.
    `job`: (flag set, "c" or "sir": the path the simulator runs, processor)."""
    flagset, via, cpu = job
    path = res["path"]
    cmd = ["nice", "-n", "10", a.sharc_bench, os.path.basename(path), "--json", "--host-words",
           "--out", str(res["words"]), *SET_FLAGS[flagset]]
    if via == "sir":
        cmd += ["--sim", ",".join(res["sim"])]
    if cpu != CPUS["2146x"]:
        cmd += ["--cpu", cpu]
    env = dict(os.environ, SHARC_BENCH_MAX_STEPS=str(a.max_steps))
    r = subprocess.run(cmd, cwd=os.path.dirname(path), capture_output=True, text=True,
                       timeout=a.timeout, check=False, env=env)
    if r.returncode != 0:
        raise RuntimeError((r.stderr.strip() or "exit %d" % r.returncode)[-2000:])
    j = json.loads(r.stdout)
    return [int(w, 16) for w in j["out"]], [int(w, 16) for w in j["host"]], j["cycles"]


# The x86 builds against glibc's libm: strict (no contraction); with fast math and
# reciprocal-estimate division, as sharc-cc's -ffast-math divides (RECIPS); and Faust's
# double-precision output (`path_double`), strict.
GLIBC = {
    "strict": ("path", ["-ffp-contract=off"]),
    "fast": ("path", ["-ffast-math", "-mrecip=all"]),
    "double": ("path_double", ["-ffp-contract=off"]),
}


# TRLC-LINKS: REQ-TC-070
def run_glibc(res, a, kind):
    """The program built against the system's libm (information only)."""
    src, flags = GLIBC[kind]
    path = res[src]
    exe = res["path"][:-2] + ".glibc_" + kind
    cc = os.environ.get("CC", "cc")
    cmd = [cc, "-O2", *flags, "-msse2", "-mfpmath=sse", "-w", path, HOST_MAIN, "-lm",
           "-o", exe]
    subprocess.run(cmd, check=True, capture_output=True, timeout=300)
    r = subprocess.run([exe, str(res["words"])], capture_output=True, text=True, check=True,
                       timeout=a.timeout)
    return [int(w, 16) for w in r.stdout.split()]


# TRLC-LINKS: REQ-TC-070
def as_float(w):
    return struct.unpack("<f", struct.pack("<I", w))[0]


# TRLC-LINKS: REQ-TC-070
def is_nan(w):
    return (w & 0x7F800000) == 0x7F800000 and (w & 0x7FFFFF) != 0


# TRLC-LINKS: REQ-TC-070
def same(g, r):
    """Equal words; any two NaNs are equal."""
    return g == r or (is_nan(g) and is_nan(r))


# TRLC-LINKS: REQ-TC-070
def word_error(g, r):
    """The error of word g against reference word r (infinite if either is not finite)."""
    if same(g, r):
        return 0.0
    d = abs(as_float(g) - as_float(r))
    return d if math.isfinite(d) else math.inf


# TRLC-LINKS: REQ-TC-070
def finite_peak(words):
    return max((abs(x) for x in map(as_float, words) if math.isfinite(x)), default=0.0)


# TRLC-LINKS: REQ-TC-070
def relative(err, peak):
    if peak > 0:
        return err / peak
    return math.inf if err else 0.0


# TRLC-LINKS: REQ-TC-070
def compare(got, ref):
    """Differing words, first differing index, max abs error, its ratio to the reference peak,
    and the NaN/infinity words of each side."""
    pairs = list(zip(got, ref, strict=True))
    diffs = [k for k, (g, r) in enumerate(pairs) if not same(g, r)]
    err = max((word_error(g, r) for g, r in pairs), default=0.0)
    peak = finite_peak(ref)
    rel = relative(err, peak)
    bad = [sum(not math.isfinite(as_float(w)) for w in v) for v in (got, ref)]
    return {"diff": len(diffs), "first": diffs[0] if diffs else None, "abs": err, "rel": rel,
            "peak": peak, "nonfinite": bad}


# TRLC-LINKS: REQ-TC-070
def verdict(flagset, c, sens):
    """`exact`, or for an exact set `MISMATCH`; for `fast`, `close` when within 1e-4 of the
    peak or within 10 times the program's sensitivity to rounding (`sens`: what fast math does
    on x86, or binary32 against binary64), else `differs`."""
    if c["diff"] == 0:
        return "exact"
    if flagset in EXACT_SETS:
        return "MISMATCH"
    return "close" if c["rel"] <= max(1e-4, 10 * sens) else "differs"


# TRLC-LINKS: REQ-TC-070
def write_wav(path, samples, channels):
    """32-bit float WAV (format 3)."""
    data = struct.pack("<%df" % len(samples), *samples)
    fmt = struct.pack("<HHIIHH", 3, channels, RATE, RATE * 4 * channels, 4 * channels, 32)
    with open(path, "wb") as f:
        f.write(b"RIFF" + struct.pack("<I", 4 + 8 + len(fmt) + 8 + len(data)) + b"WAVE")
        f.write(b"fmt " + struct.pack("<I", len(fmt)) + fmt)
        f.write(b"data" + struct.pack("<I", len(data)) + data)


# TRLC-LINKS: REQ-TC-070
def clean(x):
    return x if math.isfinite(x) else 0.0


# TRLC-LINKS: REQ-TC-070
def wavs(a, res, run):
    """The simulator's words in a flag set and the x86 oracle's words (`run`: flag set,
    simulator, x86) and their difference as WAVs."""
    name, nout = res["program"], res["nout"]
    flagset, sim, host = run
    os.makedirs(a.wav, exist_ok=True)
    fs, fh = [clean(as_float(w)) for w in sim], [clean(as_float(w)) for w in host]
    diff = [x - y for x, y in zip(fs, fh, strict=True)]
    write_wav(os.path.join(a.wav, "%s_sharc_%s.wav" % (name, flagset)), fs, nout)
    write_wav(os.path.join(a.wav, "%s_x86.wav" % name), fh, nout)
    write_wav(os.path.join(a.wav, "%s_diff_%s.wav" % (name, flagset)), diff, nout)


# TRLC-LINKS: REQ-TC-070
def program_names(dsps):
    """A unique name per program: `<directory>_<file>`, then `_2`, `_3`... for repeats."""
    names, seen = {}, set()
    for dsp in dsps:
        parent = os.path.basename(os.path.dirname(os.path.abspath(dsp)))
        base = re.sub(r"\W", "_", parent + "_" + os.path.splitext(os.path.basename(dsp))[0])
        name, k = base, 1
        while name in seen:
            k += 1
            name = "%s_%d" % (base, k)
        seen.add(name)
        names[dsp] = name
    return names


# TRLC-LINKS: REQ-TC-070
def prepare(dsp, a):
    """Generates the C of one program: a result skeleton with its path and size."""
    res = {"program": a.names[dsp], "dsp": dsp, "sets": {}}
    try:
        text, nin, nout = program_c(faust_c(dsp, a.faust), a.frames, a.settings)
    except (Skip, subprocess.TimeoutExpired) as e:
        res["skip"] = str(e)
        return res
    d = os.path.join(a.work, res["program"])
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, res["program"] + ".c")
    with open(path, "w") as f:
        f.write(text)
    res.update(path=path, nin=nin, nout=nout,
               words=a.settings * len(SIGNALS) * a.frames * nout)
    if a.via != "c":
        try:
            sir_program(res, a)
        except (Skip, subprocess.TimeoutExpired) as e:
            res["skip"] = "sir: " + str(e)
    return res


# TRLC-LINKS: REQ-TC-527
def failure(err):
    """The verdict of a failed sharc-bench run from its message: CRASH (sharc-bench's crash
    detector, a simulator stop, an exit code other than main's), TIMEOUT (the simulator's
    instruction limit, sharc-bench MAX_STEPS), NOFIT (the program does not fit the
    processor's memory map: a linker region overflow) or FAIL (anything else: a compile or
    link error)."""
    if "crash: " in err or "stopped: " in err:
        return "CRASH"
    if "timeout at pc" in err:
        return "TIMEOUT"
    return "NOFIT" if re.search(r"region \w+ overflow", err) else "FAIL"


# TRLC-LINKS: REQ-TC-070, REQ-TC-527
def sim_words(res, job, a):
    """(simulator words, x86 words, cycles) or a verdict dict (CRASH, TIMEOUT, FAIL); `job`
    as in run_sim."""
    try:
        return run_sim(res, job, a)
    except subprocess.TimeoutExpired:
        return {"verdict": "TIMEOUT"}
    except (RuntimeError, ValueError, KeyError) as e:
        return {"verdict": failure(str(e)), "error": str(e)}


# TRLC-LINKS: REQ-TC-070, REQ-TC-151, REQ-TC-525
def one_set(res, job, a):
    """Runs and compares one flag set of a prepared program on one processor (`job`: flag
    set, processor; `res["refs"]`: glibc builds). With `--via both`, the verdict is the SIR
    path's and `sir_vs_c` compares the paths. The simulator words are kept in
    `res["words_of"]` for the comparison across processors (cross_target)."""
    flagset, cpu = job
    via = "sir" if a.via in ("sir", "both") else "c"
    got = sim_words(res, (flagset, via, cpu), a)
    if isinstance(got, dict):
        return {**got, **c_path_after_failure(res, job, a)}
    sim, host, cycles = got
    res["words_of"][job] = sim
    c = compare(sim, host)
    sens = max(res.get(k, {}).get("rel", 0.0) for k in ("x86_fast_vs_strict", "float_vs_double"))
    out = {"verdict": verdict(flagset, c, sens), "cycles": cycles, "vs_x86": c}
    if a.via == "both":
        with_c_path(out, c_path(res, job, a))
    out.update(extras(res, (flagset, cpu, sim, host), a))
    return out


# TRLC-LINKS: REQ-TC-151, REQ-TC-527
def c_path_after_failure(res, job, a):
    """After a failed SIR-path run of flag set `job` = (set, processor), with `--via both`:
    the C path's run (`c_path`: its verdict and error, or `ran` and its cycles), so that a
    crash shows whether it is the SIR path's alone."""
    if a.via != "both":
        return {}
    ref = sim_words(res, (job[0], "c", job[1]), a)
    return {"c_path": ref if isinstance(ref, dict) else {"verdict": "ran", "cycles": ref[2]}}


# TRLC-LINKS: REQ-TC-070, REQ-TC-525
def extras(res, run, a):
    """The WAV files (`--wav`, first processor) and the glibc distance (first flag set) of a
    run: (flag set, processor, simulator words, x86 words). Returns the result fields."""
    flagset, cpu, sim, host = run
    if a.wav and cpu == a.cpus[0]:
        wavs(a, res, (flagset, sim, host))
    if flagset == a.sets[0] and "strict" in res["refs"]:
        return {"glibc_vs_x86": compare(res["refs"]["strict"], host)}
    return {}


# TRLC-LINKS: REQ-TC-151, REQ-TC-528
def c_path(res, job, a):
    """`--via both`: the C path's run of flag set `job` = (set, processor) and its comparison
    with the SIR path's words (`res["words_of"]`): `sir_vs_c` and `c_cycles`, or `c_path`
    (the failure) and `fail` (its verdict, `C-CRASH`...)."""
    flagset, cpu = job
    ref = sim_words(res, (flagset, "c", cpu), a)
    if isinstance(ref, dict):
        return {"c_path": ref, "fail": "C-" + ref["verdict"]}
    return {"sir_vs_c": compare(res["words_of"][job], ref[0]), "c_cycles": ref[2]}


# TRLC-LINKS: REQ-TC-151, REQ-TC-528
def with_c_path(out, cp):
    """Adds the C path's fields `cp` (c_path) to the SIR path's result `out`: a failing C path
    replaces a passing verdict, differing words make it `SIR-DIFFERS`."""
    fail = cp.pop("fail", None)
    out.update(cp)
    if fail and out["verdict"] in PASSING:
        out["verdict"] = fail
    elif cp.get("sir_vs_c", {}).get("diff"):
        out["verdict"] = "SIR-DIFFERS"


# TRLC-LINKS: REQ-TC-526
def cross_target(res, job, a):
    """The comparison of the words of flag set `job` = (set, processor) with the first
    processor's, or None when either run failed."""
    first = res["words_of"].get((job[0], a.cpus[0]))
    got = res["words_of"].get(job)
    if first is None or got is None:
        return None
    return compare(got, first)


# TRLC-LINKS: REQ-TC-525, REQ-TC-526
def target_set(res, job, a):
    """one_set of flag set `job` = (set, processor) on a processor after the first, with
    `vs_cpu` (cross_target): in an exact set a difference makes a passing verdict
    `TARGET-DIFFERS`."""
    out = one_set(res, job, a)
    vs = cross_target(res, job, a)
    if vs is None:
        return out
    out["vs_cpu"] = vs
    if vs["diff"] and job[0] in EXACT_SETS and out["verdict"] in PASSING:
        out["verdict"] = "TARGET-DIFFERS"
    return out


# TRLC-LINKS: REQ-TC-070
def double_c(res, a):
    """Writes the program from Faust's double-precision output next to it (`path_double`)."""
    try:
        text, _, _ = program_c(faust_c(res["dsp"], a.faust, "-double"), a.frames, a.settings)
    except (Skip, subprocess.TimeoutExpired):
        return
    res["path_double"] = res["path"][:-2] + "_double.c"
    with open(res["path_double"], "w") as f:
        f.write(text)


# TRLC-LINKS: REQ-TC-070
def glibc_ref(res, a, kind):
    """The words of one glibc build, or None (no source, or it failed: `glibc_error`)."""
    if GLIBC[kind][0] not in res:
        return None
    try:
        return run_glibc(res, a, kind)
    except (subprocess.SubprocessError, OSError) as e:
        res["glibc_error"] = str(e)[:300]
        return None


# TRLC-LINKS: REQ-TC-070
def glibc_refs(res, a):
    """The glibc builds' words (`strict`, `fast`, `double`) and the distances that measure
    the program's sensitivity to rounding: fast math against strict on x86, and binary32
    against Faust's binary64 output."""
    double_c(res, a)
    refs = {k: w for k in GLIBC if (w := glibc_ref(res, a, k)) is not None}
    pairs = (("fast", "x86_fast_vs_strict"), ("double", "float_vs_double"))
    for kind, key in pairs if "strict" in refs else ():
        if kind in refs:
            res[key] = compare(refs["strict"], refs[kind])
    return refs


# TRLC-LINKS: REQ-TC-070
def fmt_err(c):
    if c.get("diff", 0) == 0:
        return "0"
    return "%.2g (rel %.2g, %d words)" % (c["abs"], c["rel"], c["diff"])


# TRLC-LINKS: REQ-TC-070
def set_cell(x):
    v = x.get("verdict", "?")
    if v in ("close", "differs", "MISMATCH"):
        v += " " + fmt_err(x["vs_x86"])
    if v == "SIR-DIFFERS":
        v += " " + fmt_err(x["sir_vs_c"])
    if v == "TARGET-DIFFERS":
        v += " " + fmt_err(x["vs_cpu"])
    if "c_cycles" in x and x.get("cycles"):
        v += " (%.3f of C)" % (x["cycles"] / x["c_cycles"])
    return v


# TRLC-LINKS: REQ-TC-070
def glibc_cell(r, sets):
    g = r["sets"].get(sets[0], {}).get("glibc_vs_x86", {})
    if "diff" not in g:
        return (r.get("glibc_error") or "-")[:40] + " | - | -"
    cells = [fmt_err(r[k]) if "diff" in r.get(k, {}) else "-"
             for k in ("x86_fast_vs_strict", "float_vs_double")]
    return fmt_err(g) + " | " + " | ".join(cells)


# TRLC-LINKS: REQ-TC-070, REQ-TC-525
def columns(a):
    """The report's result columns: (header, processor, flag set), the first processor's sets
    under their own names, the others' as `set@cpu`."""
    cols = []
    for k, cpu in enumerate(a.cpus):
        suffix = "" if k == 0 else "@" + cpu.removeprefix("adsp-")
        cols += [(s + suffix, cpu, s) for s in a.sets]
    return cols


# TRLC-LINKS: REQ-TC-525
def set_result(r, col, a):
    """The result of column `col` = (processor, flag set) (empty if not run)."""
    cpu, flagset = col
    sets = r["sets"] if cpu == a.cpus[0] else r.get("targets", {}).get(cpu, {})
    return sets.get(flagset, {})


# TRLC-LINKS: REQ-TC-070, REQ-TC-525
def report(results, a):
    cols = columns(a)
    print("| program | in/out | " + " | ".join(c[0] for c in cols)
          + " | glibc libm vs ours | x86 fast math vs strict | binary32 vs binary64 |")
    print("|" + "---|" * (5 + len(cols)))
    for r in results:
        if "skip" in r:
            print("| %s | - | skipped: %s |" % (r["program"], r["skip"]))
            continue
        cells = " | ".join(set_cell(set_result(r, c[1:], a)) for c in cols)
        print("| %s | %d/%d | %s | %s |" % (r["program"], r["nin"], r["nout"], cells,
                                            glibc_cell(r, a.sets)))


# TRLC-LINKS: REQ-TC-070
def parse_args():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("dsp", nargs="+")
    ap.add_argument("--work", required=True, help="directory for the generated C (not the repo)")
    ap.add_argument("--sets", default="O2,Os,fast")
    ap.add_argument("--frames", type=int, default=1024, help="frames per signal (multiple of 32)")
    ap.add_argument("--settings", type=int, default=3, help="parameter settings (1: defaults)")
    ap.add_argument("--jobs", type=int, default=2, help="programs (simulator runs) at once")
    ap.add_argument("--timeout", type=int, default=3600, help="seconds per flag set")
    ap.add_argument("--max-steps", type=int, default=2_000_000_000,
                    help="simulator instructions per program run")
    ap.add_argument("--faust", default="faust")
    ap.add_argument("--via", choices=("c", "sir", "both"), default="c",
                    help="compile through Faust's C output (default), its SIR backend, or both")
    ap.add_argument("--faust-sir", default="faust-sir",
                    help="Faust with the SIR backend (tools/faust-sir/build.sh)")
    ap.add_argument("--cpus", default="2146x",
                    help="processors to run on, the first is the reference: 2146x, 2156x")
    ap.add_argument("--sharc-bench", default=os.path.join(ROOT, "target/release/sharc-bench"))
    ap.add_argument("--wav", help="write WAV files here")
    ap.add_argument("--json", help="write the results here")
    ap.add_argument("--resume", help="results file (JSON lines): programs in it are not run "
                    "again, new results are appended")
    a = ap.parse_args()
    a.sets = a.sets.split(",")
    a.cpus = [CPUS.get(c.removeprefix("adsp-")) for c in a.cpus.split(",")]
    if None in a.cpus or len(set(a.cpus)) != len(a.cpus):
        ap.error("--cpus: a list of distinct processors out of %s" % ", ".join(CPUS))
    a.work = os.path.abspath(a.work)
    if a.frames % 32:
        ap.error("--frames must be a multiple of 32")
    return a


# TRLC-LINKS: REQ-TC-070
def done_programs(path):
    """Results already in a `--resume` file, by .dsp path."""
    if not path or not os.path.exists(path):
        return {}
    with open(path) as f:
        rows = [json.loads(line) for line in f if line.strip()]
    return {r["dsp"]: r for r in rows}


# TRLC-LINKS: REQ-TC-070, REQ-TC-525, REQ-TC-526
def test_program(dsp, a):
    """Generates, runs and compares one program in every flag set on every processor."""
    r = prepare(dsp, a)
    if "skip" in r:
        return r
    r["refs"] = glibc_refs(r, a)
    r["words_of"] = {}
    r["sets"] = {s: one_set(r, (s, a.cpus[0]), a) for s in a.sets}
    for cpu in a.cpus[1:]:
        r.setdefault("targets", {})[cpu] = {s: target_set(r, (s, cpu), a) for s in a.sets}
    del r["refs"], r["words_of"]
    return r


# TRLC-LINKS: REQ-TC-070, REQ-TC-525
def progress(r, a):
    """One program's progress line: its verdicts per processor and set, or why it was
    skipped."""
    if "skip" in r:
        return "%-28s %s" % (r["program"], r["skip"])
    v = " ".join("%s:%s" % (c[0], set_result(r, c[1:], a).get("verdict", "?"))
                 for c in columns(a))
    return "%-28s %s" % (r["program"], v)


# TRLC-LINKS: REQ-TC-070
def main():
    a = parse_args()
    a.names = program_names(a.dsp)
    done = done_programs(a.resume)
    todo = [d for d in a.dsp if d not in done]
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        futs = {ex.submit(test_program, d, a): d for d in todo}
        for fut in concurrent.futures.as_completed(futs):
            try:
                r = fut.result()
            except Exception as e:  # one program's harness error ends only that program
                d = futs[fut]
                r = {"program": a.names[d], "dsp": d, "sets": {},
                     "skip": "harness error: %s: %s" % (type(e).__name__, str(e)[:200])}
            print(progress(r, a), file=sys.stderr, flush=True)
            done[r["dsp"]] = r
            if a.resume:
                with open(a.resume, "a") as out:
                    out.write(json.dumps(r) + "\n")
    results = [done[d] for d in a.dsp]
    if a.json:
        with open(a.json, "w") as f:
            json.dump(results, f, indent=1)
    report(results, a)


if __name__ == "__main__":
    main()
