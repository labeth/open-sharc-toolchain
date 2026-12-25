# Faust front end

[Faust](https://faust.grame.fr) programs reach the SHARC through the SIR backend of
`tools/faust-sir` or through Faust's C backend. The front end is the `sharc-faust` crate
(ADR-TC-FAUST-RUST; it replaced the Python scripts of ADR-TC-FAUST-C on 2026-12-13, with
byte-identical output). Faust is an external tool, not a dependency of the workspace: generated
sources are committed, so the build and the tests do not need Faust.

## One command: a `.dsp` file as a `sharc-build` input

```text
sharc-build -o app.ldr main.c gain.dsp
```

`main.c` includes `"gain.h"` and uses the program through its struct and functions:

```c
#include "gain.h"
static gain dsp;                       /* the DSP state, placed by the program */
...
initgain(&dsp, 48000);
computegain(&dsp, 32, inputs, outputs); /* FAUSTFLOAT** of the channels */
```

For each `NAME.dsp` input sharc-build

1. runs the SIR backend (`faust-sir -lang sir -single -cn NAME`), or with `--faust-via c`
   Faust's C backend;
2. applies the licence gate (below) to the program's library code;
3. writes `NAME.h`: the prelude (`FAUSTFLOAT`, the UI and metadata glue types, integer
   `max`/`min`, under the guard `SHARC_FAUST_PRELUDE`), the `NAME` struct type (the SIR module's
   size as a block of words, or Faust's struct with `--faust-via c`) and the declarations of
   `initNAME`, `computeNAME`, `buildUserInterfaceNAME` and the other functions;
4. compiles the module with `-O2 -ffast-math` (`--exact`: `-O2`) and the C inputs with `-I` the
   header's directory, and links them.

| knob | meaning |
|---|---|
| `--faust-sir PATH` | the SIR backend; else `$FAUST_SIR`, else `target/faust-sir/bin/faust-sir` of the build sharc-build belongs to (tools/faust-sir/build.sh's default), else `faust-sir` on PATH |
| `--faust-via c` | Faust's C backend instead (any Faust 2.79.3; the compiler then sees no Faust facts) |
| `--faust PATH` | Faust for `--faust-via c`; else `$FAUST`, `target/faust-sir/bin/faust`, `faust` on PATH |
| `--faust-header DIR` | where `NAME.h` goes; else the `--keep` directory, else the directory of `-o` |
| `--exact` | the module without `-ffast-math` (fast math is the default for Faust code, below) |
| `-fwcet-safe` | every compiler run keeps the worst case of every loop: no clocked loop (docs/design/clocking.md 4.25); for firmware and factory builds |

`NAME` is the file's stem with every other character than a letter, digit or `_` made `_`.

## The generator (`sharc-faust`)

```text
sharc-faust NAME file.dsp -o NAME.c [--bench] [--sir [--reserve N [--reserve-pm N]]] [--scalars-first]
        [--faust FAUST] [--faust-sir FAUST_SIR] [--sharc-cc target/release/sharc-cc [--exact] [-fwcet-safe] [-S]]
```

writes the committed test and benchmark sources:

- Faust runs as `faust -lang c -single -cn NAME`: binary32 throughout (sharc-cc's `float`,
  docs/abi.md), the DSP struct named `NAME`.
- The output is made self-contained for sharc-cc:
  - `#include <stdlib.h>` and `newNAME()`/`deleteNAME()` are removed. They are the only users
    of `calloc`/`free`, and libsharc-rt has no heap: a program places the struct itself,
    statically.
  - The `UIGlue` and `MetaGlue` types that a Faust architecture file normally supplies are
    declared in a prelude.
- `--bench` appends a sharc-bench harness:
  - deterministic noise inputs;
  - `initNAME(&dsp, 48000)` in `bench_init`;
  - 8 blocks of 32 frames in `bench_run`;
  - every output channel in `out[]`.
- `--sir` also writes `NAME.sir` (the SIR backend's module, the header as `;` comments) and
  `NAME_h.c` (the prelude, the module's declarations and with `--bench` the harness);
  `sharc-bench NAME.c --sim NAME_h.c,NAME.sir` runs it against the x86 build of `NAME.c`.
- `--reserve N` (with `--sir`) appends N words to the DSP struct for the compiler and states
  the `reserve` fact on the methods (docs/design/clocking.md 4.16). `--reserve-pm N` gives
  each instance a second reserve of N words in program memory, a memory block other than the
  struct's (clocking.md 4.18): the struct gets one more word, which holds the block's address;
  `reservePmNAME(&dsp, block)` (in `NAME_h.c`, with the size `NAME_RESERVE_PM`) sets it and
  must run before any other call of the instance, with a block of each instance's own
  (`float __pm block[NAME_RESERVE_PM]`). The `--bench` harness does that for its instance.
- `--sharc-cc` also compiles the result with `-O2 -ffast-math`, or with `-O2` alone when
  `--exact` is given, and with `-fwcet-safe` when that is given (no clocked loop). **Fast math is the default for Faust code** (since 2026-12-04): all 282
  runnable programs of the differential test below stay within its tolerance under it (135
  of them bit-exact), and it makes `fminf`/`fmaxf` one MIN/MAX instruction each (no NaN
  argument assumed) and division a reciprocal and two Newton steps (at most 4 ulp,
  docs/libm.md). Use `--exact` for C's NaN rules of `fminf`/`fmaxf` and correctly rounded
  division.
- `--scalars-first` reorders the DSP struct: scalars first (most used in `compute` first),
  then the arrays, smallest first. Faust's C names members only through the struct, so the
  order is free; hot scalars behind large delay lines otherwise sit beyond the 6-bit offset
  that lets a load or store share an instruction with a computation (fast, cycles/sample:
  shimmer -15, rotary -9, tape_echo +5, trk and the small programs unchanged; outputs
  identical). Opt-in: the committed Faust C (ADR-TC-FAUST-C) is not regenerated with it
  until the owner decides (roadmap D9).
- Faust is `--faust`, `$FAUST`, `target/faust-sir/bin/faust` or `faust` on PATH; the SIR
  backend `--faust-sir`, `$FAUST_SIR`, `target/faust-sir/bin/faust-sir` or `faust-sir` on PATH.
  Faust 2.79.3 is expected (tools/faust-sir builds it; Fedora 43's `faust` package is the same
  release).
- `crates/sharc-faust/tests/regen.rs` regenerates every committed generated file and compares
  it byte for byte, the SIR modules too. It needs Faust 2.79.3 and the SIR backend; without
  them it names what is missing, and fails when `SHARC_TEST_REQUIRE=1`. A change of
  tools/faust-sir that changes the backend's output renews the modules in the same commit.

## Licences

The Faust compiler (LGPL-2.1-or-later) runs as a tool and nothing of it is linked. The
generated C carries the licences of the Faust code it was built from.

**Our `.dsp` sources** in `crates/sharc-bench/faust/` are GPL-3.0-or-later, like the tools (they
were MIT until 2026-12-04). **The prelude, declarations and harnesses** the front end pastes
into generated sources are MIT (`crates/sharc-faust/mit/`, each file marked
`SPDX-License-Identifier: MIT`), so they never bind the user's program (README, Licences).

**Since the relicensing to GPL-3.0-or-later (ADR-TC-LICENCE-GPL, 2026-12-04)**, Faust's GPL and
LGPL code is compatible with this repository: GPL library code may be committed here as test
or benchmark code with its provenance in docs/third-party.md, and a Faust-based front end or
backend (linking the LGPL Faust compiler) may live in the tools. The gate below stays the
default all the same: generated C is part of the user's program, and the gate keeps it free of
GPL code so that a product built with it is not GPL-bound. Admitting GPL library code would be
an explicit opt-in by the user. The earlier rule of ADR-TC-FAUST-C (no GPL library code because
the repository was MIT) is kept as history in model/decisions.yml.

**Library functions** are admitted only under two licences:

- **MIT-style STK-4.3:** J. O. Smith's filter, effect and reverb functions.
- **LGPL with the Faust exception:** for example maths.lib, delays.lib and compressors.lib.
  The exception says the compiled code may be distributed under any licence.

**The gate** (`crates/sharc-faust/src/licence.rs`; the generator, `sharc-build` and both paths):

- It reads the `license` metadata (some libraries spell it `licence`) Faust copies into the C (the SIR module's
  `; faust-sir declare` lines) and stops on anything else.
- It stops on a function that declares no licence, unless that function was checked by hand
  and listed in `UNDECLARED`.
- It caught and kept out:
  - `filters.lib` `fb_comb_common` (no licence), which `re.jcrev` and `re.satrev` use;
  - `analyzers.lib` `amp_follower_ar` (no licence), which `co.compressor_mono` and the 1176
    limiter use;
  - `compressors.lib` `FFcompressor_N_chan` (GPLv3);
  - `physmodels.lib` (no licence declarations);
  - `basics.lib` `parallelMax` (`licence`, GPL-3.0).

**What the gate cannot see:** a library that emits no metadata for a function. For that
reason each `.dsp` file names the library functions it uses and their licence.

docs/third-party.md lists the kernels.

## Kernels (sharc-bench)

| kernel | source | -O2 cycles per sample |
|---|---|---|
| `faust_schroeder.c` | Schroeder reverb, our Faust: 4 combs on `de.delay`, 2 `fi.allpass_comb` | 166 |
| `faust_eqchain.c` | `fi.resonhp`, 2 x `fi.peak_eq`, `fi.lowpass(4)`, `ve.moog_vcf_2b` | 272 |
| `faust_comp.c` | feed-forward compressor in plain Faust (`log10`, `pow` per sample) | 425 |
| `faust_string.c` | plucked-string waveguide, our Faust: `de.fdelay` and `fi.lowpass(1)` in a loop | 59 |

All four compile unchanged apart from the prelude. They are bit-identical with the x86 build
at `-O2` and `-Os`. Budgets are in `crates/sharc-bench/budgets.toml`.

## What Faust's C needs from the toolchain

Measured on the kernels above (`sharc-bench FILE --hot N`, `--asm`).

### Missing features

1. **`calloc` and `free`.**
   - libsharc-rt has no heap, and cfront's `<stdlib.h>` (docs/stdio.md) declares neither.
   - Every Faust C file includes the header and defines `newNAME()` with `calloc`.
   - The generator removes both. Declarations in `<stdlib.h>`, plus a small `calloc` or a
     link-time error that names the function, would let unmodified Faust output compile.
2. **Nothing else.**
   - cfront accepts the rest as it is: `__restrict__`, C99 `for` declarations, the UI
     glue calls through function pointers, and `fminf`/`fmaxf`/`tanf`/`expf`/`powf`/`log10f`/`floorf`
     from libm.
   - Faust's `-ftz 0` (no denormal flushing code) matches the SHARC, which flushes in
     hardware.

### Slow patterns, in order of cost

1. **DSP state in the struct is never promoted to registers.**
   - Faust keeps every filter state in `dsp->fRecN[k]` and shifts it each sample
     (`fRec0[2] = fRec0[1]; fRec0[1] = fRec0[0]`).
   - The output store `output0[i0] = …` goes through a pointer loaded from
     `FAUSTFLOAT** RESTRICT outputs`. The `restrict` qualifies the outer pointer only, so the
     store may alias the struct, and loop memory promotion (`sir::opt` `promote_loop_memory`)
     keeps every state access as a load and a store.
   - In `faust_eqchain.c` that is 14 shift copies plus their reloads per sample.
   - What would fix it:
     - versioning the loop on the address ranges of `output0[0..count)` and the struct, which
       `version_loops` does for array pairs but not for a struct base;
     - or treating a pointer loaded from a `restrict` pointer as restrict.
2. **Index-register write-then-use stalls on state accesses.**
   - Each state array gets its own base pointer, and under pressure that pointer is spilled.
   - A reload is `R2 = DM(-41, I6); I1 = R2; R2 = DM(1, I1)`. The access right after `I1 = R2`
     stalls 2 cycles
     (DAG register load stall, PGR 4-111, as sharc-cc's scheduler models it), so most state accesses in the hot loop cost 3 cycles.
   - Addressing every field from the one `dsp` base with constant offsets (`DM(off, Ibase)`)
     would need no extra pointers.
3. **dB conversions through libm calls.**
   - `faust_comp.c` takes 425 cycles per sample. Measured per sample:
     - `log10f`: 180 cycles;
     - `powf(10.0f, x)`: 147 cycles;
     - two `fmaxf` calls: 36 cycles;
     - the compressor itself: 54 cycles.
   - `powf(10.0f, x)` could fold into `exp10f(x)` (about 107 cycles, the same ≤ 1 ulp bound),
     in cfront or sir.
   - `fminf`/`fmaxf` (and `floorf`) are inline since 2026-12-04 (docs/libm.md): the library's
     results as selects at `-O2`, one `MIN`/`MAX` with `-ffast-math`.
   - Faust's own `-fm` option (fast math functions) is the other route.
4. **`-ffast-math` makes no difference here.** The kernels have no reductions to reassociate,
   and they divide only in `instanceConstants`.

Delay lines (`fVec[(IOTA - d) & mask]`, one global `IOTA`) compile to an index computation
and an access per tap, with no circular buffers. SHARC circular addressing (L registers,
`__builtin_circindex`) would save the masking, but sharc-cc does not recognise the pattern.

## The SIR path (`tools/faust-sir`)

`tools/faust-sir/build.sh` builds Faust 2.79.3 with a `-lang sir` backend (ADR-TC-FAUST-SIR). It
translates Faust's imperative IR to sir with C's meaning: binary32, the evaluation order of
the C text Faust prints (a right-nested `a + (b + c)` that Faust prints without parentheses is
computed `(a + b) + c`, as the C compiler does), and the C library through `<math.h>` wrappers
(sharc-cc `.sir` input, `crates/sharc-cc/src/sirin.rs`). It states what Faust knows as sir facts
(REQ-TC-150): `noalias` on the DSP pointer and on the two arrays of buffer pointers, `ronly` on the
fields `compute` does not write, `ring` on power-of-two delay lines, `private init_const` tables,
`init` functions.

`noalias` is a promise that the program has to keep: no interrupt handler, no DMA and no second
processor touches this memory during the call. The compiler may keep its words in registers and store
them again unchanged. Write the controls and read the meters between two calls of `compute`.

**Event regions** (REQ-TC-152). A state word that changes only when a clock is set
(`X[0] = c ? e : X[1]`, Faust's sample-and-hold) is updated inside `if (c)` together with the
temporaries only it uses, and the held values used on every sample get a cache word written at
the end of each event (faust-backend/DESIGN.md 4.2). The branch is marked rare (`cbr.p50`).
Outputs stay bit-identical; the pitch tracker `trk` runs 1094 instead of 1527 cycles/sample
(`--fast`). `FAUST_SIR_EVENTS=0` turns the rewrite off, `1` keeps the regions without caches.
The compiler keeps the event code off the common path (REQ-TC-300..303, research
asm-ref/trk/GAP2.md row G): selects whose arm loads a DSP field become conditional moves (the
`noalias` extent makes the load safe), the event blocks of the sample loop sit after its common
path (falling through costs a not-taken jump instead of a taken one), and a run of event guards
whose flags are known up front is versioned on one `or` of the flags. trk: 716 -> 605
cycles/sample (`--fast`, bench signal), outputs unchanged. `SIR_IFCONV_SPEC=0`,
`SHARC_CC_COLD_LAYOUT=0` and `SIR_EVCHAIN=0` turn the three parts off.
A part of a per-sample expression that reads only one clock's hold words, constants and held values
(a select or at least three operations, never taken out of a select's arms) becomes a held value of
its own first (REQ-TC-311, ADR-TC-BOOKKEEP-VALUES): the tracker's `1.6f * (iTemp43 ? fTemp39 :
fRec31[0])` inside the per-sample period test is computed on crossings only. Each one adds a cache
word to the DSP struct (the `; faust-sir class` line gives the size).

A compare of one value with constants whose every use is a select or a branch is recomputed in
each other block that uses it instead of living in a register as a 0/1 word (REQ-TC-313,
`crates/sir/src/cmpremat.rs`): the crossing flags of the tracker guard an event region and,
further down, the selects of the same sample.

**Value ranges** (REQ-TC-410..412). Integer fields whose every store keeps them within a range
narrower than 32 bits (Faust's state flags, counters with a reset) get a `range` fact on
`compute` (`tools/faust-sir/README.md`, Value ranges); `--check-facts` confirms it at every
load and store. sir carries the ranges through the integer arithmetic of a function
(`crates/sir/src/vrange.rs`, 32-bit wrapping intervals widened to no range after a few rounds)
and computes the products of 0/1 flags as differences (`crates/sir/src/boolrange.rs`:
`a * (1 - b)` is `a - b` when `b` is 0 or `a`).

**Lane groups** (REQ-TC-153). Channels that are computed alike and never meet (`par(i, N, f(i))`:
stereo L/R through the same strip, the bands of a filter bank) become a `lanes` fact on `compute`,
and each channel's state and own constants one block of words with the same layout
(`lanes %0 W [O1 O2 ..] in [..] out [..]`). The backend finds them in the sample loop
(`tools/faust-sir/README.md`, Lanes); outputs are unchanged. With `--check-facts` the interpreter
confirms that no value of one lane reaches another (`crates/sir/src/lanecheck.rs`).
`FAUST_SIR_LANES=0` keeps Faust's field order and states none. No pass uses the fact yet (the SLP
pass is the intended consumer).

**Mirrored delay lines** (REQ-TC-363, ADR-TC-DELAYTAP-MIRROR). A delay line whose loads come in
groups of indices that differ only by a constant (`x@d`, `x@(d+1)`, ... of an interpolation, or
fixed taps side by side, together at least three taps more than groups) gets as many guard words
after it as its widest group spans (at most `FAUST_SIR_RING_GUARD`, default 8; `0` none) and one
scratch word: the struct grows by those
words (the header line `; faust-sir mirrored lines N extra words W`; harnesses size the struct
from the `words` line). compute repeats every store into the line at `LEN + min(i, GUARD)`; the
other methods copy the guard words once before they return. The `ring` fact states the guard,
and sir's `delay_taps` (REQ-TC-361) then reads each group at constant offsets from one pointer
instead of masking every tap's index. Every masked index also loses its inner masks
(`(p - ((t + k) & m)) & m` is `((p - t) - k) & m`, REQ-TC-360), on the C path too. rotary at -O2
(compute, cycles/sample): C 1032 -> 987; SIR 1036 -> 988.

```text
sharc-faust NAME x.dsp -o NAME.c --bench --sir
sharc-bench NAME.c --fast --sim NAME_h.c,NAME.sir [--check-facts]
sharc-faust difftest DSP... --work DIR --via both
```

`--via both` also compares the two paths word for word (`sir_vs_c`, which must show no
difference in any set) and reports the SIR path's cycles as a fraction of the C path's.

## Differential test against x86 (`sharc-faust difftest`)

The test checks that a Faust program sounds the same compiled by sharc-cc as built for x86:

```text
sharc-faust difftest DSP... --work DIR [--sets O2,Os,fast] [--frames 1024]
        [--settings 3] [--jobs 2] [--timeout S] [--max-steps N] [--wav DIR] [--json FILE]
        [--resume FILE.jsonl] [--via c|sir|both] [--faust F] [--faust-sir F]
        [--cpus 2146x,2156x] [--sharc-bench BIN]
```

sharc-bench is `--sharc-bench`, else the one next to sharc-faust (the same `target/`
directory), else on PATH. The report (Markdown) goes to standard output, one progress line per
program to standard error; `--json` writes every result, `--resume` appends each to a JSON-lines
file and skips the programs already in it.

**How a program is run.**

- The C is generated once by Faust and then made self-contained as by the generator.
- A harness is appended. It feeds four signals to every input, each from a cleared DSP state:
  an impulse, a 20 Hz to 20 kHz logarithmic sweep, uniform noise and a Karplus-Strong pluck.
- The program runs under the default parameters and under two settings drawn uniformly from
  every slider's range. Buttons are pressed for the first half of each signal.
- The DSP state, Faust's tables and the outputs are placed in DDR2 with
  `__attribute__((section(".ext2")))`, and the code other than `compute` with `.exttext`. This
  lets reverbs and large programs fit the 21469.
- Faust's table sub-containers allocate with `calloc` in `classInit`. The harness supplies a
  bump allocator for them.

**What a run is compared with.**

- The simulator runs the program compiled by sharc-cc at `-O2`, `-Os` and `-O2 -ffast-math`
  (`sharc-bench FILE --json --host-words`).
- sharc-bench's x86 oracle builds the same C, with this toolchain's libm built for x86.
  `-O2` and `-Os` must equal it bit for bit.
- `fast` is judged against the program's sensitivity to rounding. Two x86 builds against glibc
  measure it: the C with `-ffast-math -mrecip=all`, and Faust's `-double` output, each compared
  with the strict build. `fast` is `close` within 1e-4 of the peak, or within ten times the
  larger of those two distances.
- `--wav DIR` writes the simulator output, the x86 output and their difference as WAV files.

**Processors and failures.**

- `--cpus 2146x,2156x` also compiles every path with `-mcpu=adsp-2156x` and runs it on the
  simulator's SHARC+ core (`sharc-bench --cpu`), with the same verdicts and `sir_vs_c`. The
  report shows its sets as `O2@2156x` and so on. At `-O2` and `-Os` its words must equal the
  first processor's (`TARGET-DIFFERS` otherwise); with fast math the distance (`vs_cpu`) is
  information only.
- `CRASH`: the program fetched outside its code (a return to a bad address, a jump through a
  clobbered register), stopped in the simulator or exited with another code. sharc-bench names
  the branch and the last instructions executed. `TIMEOUT`: past `--max-steps` instructions or
  `--timeout` seconds. `NOFIT`: the program does not fit the processor's memory map (a
  linker region overflow, e.g. a long delay line beyond the 21569's L2). `FAIL`: anything else,
  such as a compile error. With `--via both`, a failing C path under a passing SIR path is
  `C-CRASH`, `C-TIMEOUT`, `C-NOFIT` or `C-FAIL`.

GPL or unlicensed Faust examples are tested locally only. Neither the generated C nor the
`.dsp` files enter this repository.

## SHARC+ compile time (`sharc-faust compile-ratio`)

```text
sharc-faust compile-ratio TIMES... [--factor 3] [--plus 2] [--top N]
```

checks REQ-TC-260 on compile times measured over the Faust corpus: each TIMES file has one line
per compile, `NAME CPU SET rc=N WALL USER` (later files override earlier ones). Every SHARC+
compile whose ADSP-2146x twin (same NAME and SET) is listed must take at most FACTOR times the
twin's user time plus PLUS seconds; the largest ratios are printed, and the exit status is 1
when a compile is over the bound.
