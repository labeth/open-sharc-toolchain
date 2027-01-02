# open-sharc-toolchain

An open-source compiler toolchain for the **Analog Devices SHARC** family of digital signal
processors (DSPs). Write an audio program in C, [Faust](https://faust.grame.fr), C++ or assembly,
and get an image the chip can boot. It is written in Rust, from the public manuals.

![C++, C and Faust go through their front ends into one common form, which is optimised and turned
into assembly; the assembler and the linker make one program of it, and that becomes a boot image
for each of the four processor families](docs/images/toolchain.svg)

## How it works

1. **Each language has its own way in.** C is read by `cfront`. Faust comes from the Faust compiler
   itself, with what it knows about the signal flow, and skips C. C++ is read by Clang and LLVM and
   handed on as C (experimental). Assembly goes straight to the assembler.
2. **C, C++ and Faust meet in one form, `sir`.** So an improvement to the optimiser is there for every
   language. An interpreter for `sir` computes what the chip computes, and the results of optimised
   code are checked against it.
3. **The backend makes code for the chip you name.** A SHARC reads two values a cycle, calculates
   in two lanes at once and repeats loops at no cost. The compiler is built around that. One
   description of the instructions and their timing serves the compiler and the simulator, so the
   two do not drift apart.
4. **Assembler and linker make one program of it,** with the run-time library: start-up code,
   interrupts, mathematics, DSP functions.
5. **The same file runs in the simulator and becomes the boot image.** You can test, debug and
   measure it on a PC with [open-sharc-sim](https://github.com/labeth/open-sharc-sim) first.

| chip | core | `sharc-cc` option |
|---|---|---|
| ADSP-2146x (e.g. ADSP-21469) | SHARC | `-mcpu=adsp-2146x` (default) |
| ADSP-2137x (ADSP-21371, ADSP-21375) | SHARC | `-mcpu=adsp-2137x` |
| ADSP-21489 | SHARC | `-mcpu=adsp-21489` |
| ADSP-2156x (e.g. ADSP-21569) | SHARC+ | `-mcpu=adsp-2156x` |

**Everything so far was tested in the simulator. Nothing in this repository has been verified on a
real chip yet** ([Status](#status)).

> **Do not use v0.1.0 to v0.3.2.** They can turn a correct program into wrong code, at every `-O`
> setting. The thirty-seven known faults are corrected in v0.4.0 ([Known problems](#known-problems)).
> Compile your sources again: object files made with an older release keep the wrong code.
> And the SPI boot loader of every release before v0.5.0 can leave an ADSP-2146x that does not start.

## Why this exists

The SHARC is a DSP used in audio equipment such as effects processors, mixers and synthesizers.
The only compiler for it has been the vendor's own, which is proprietary. This project is an open
alternative: you can read it, run it on any machine that runs Rust, change it, and build
products with it without licence fees.

It is a compiler built for the chip, not adapted to it. The SHARC addresses memory in 32-bit
words (there are no bytes), reads two operands per cycle over two buses, runs two arithmetic
units in lock-step (SIMD), and loops in hardware without overhead. General-purpose compilers
assume none of that; this one is designed around it.

## What is in it

| you want to | tool |
|---|---|
| compile, link and package C and Faust programs in one step (classic SHARC) | `sharc-build` |
| compile C to SHARC assembly, objects or a linked executable | `sharc-cc` |
| compile C++ (experimental; needs Clang and LLVM 18 to 23) | [`sharc-cxx`](tools/sharc-cxx/README.md) |
| assemble SHARC assembly into an object file | `sharc-as` |
| link object files into an executable (ELF) | `sharc-ld` |
| turn an executable into a boot stream for the chip | `sharc-ldr` (SHARC), `sharc-romldr` (SHARC+ boot ROM) |
| look inside objects and executables | `sharc-objdump`, `sharc-nm`, `sharc-size`, `sharc-addr2line` |
| get a guaranteed worst-case execution time (ADSP-2146x) | `sharc-wcet` |
| check that an optimised build means the same as the source | `sharc-cc-tv` (translation validation) |
| check objects for hardware-loop, hazard and calling-convention mistakes | `sharc-loopcheck` |
| run the Faust front end on its own | `sharc-faust` |

The library that ends up inside your program (start-up code, interrupt handling, maths library,
DSP library) is in `crates/libsharc-rt`.

To run and debug programs on a PC you also need the simulator,
[open-sharc-sim](https://github.com/labeth/open-sharc-sim), a separate repository.

## Getting started

You need [Rust](https://rustup.rs) (stable; CI uses 1.94) and git. Check the two repositories
out side by side, because the tests run programs on the simulator:

```sh
git clone https://github.com/labeth/open-sharc-toolchain
git clone https://github.com/labeth/open-sharc-sim
cd open-sharc-toolchain
cargo build --release          # the tools land in target/release/
```

A release can be downloaded instead; take v0.5.0 or later. Each
[release](https://github.com/labeth/open-sharc-toolchain/releases) has an archive of the
tools for Linux, macOS and Windows, each for x86-64 and for ARM, and a `SHA256SUMS` file. The
tools need no other files: the run-time library, headers and memory descriptions are built into
them. C++ and the Faust compiler are built from source. On x86-64 Linux (`INSTALL` in the archive
has the other systems):

```sh
sha256sum -c --ignore-missing SHA256SUMS    # in the directory you downloaded both to
tar xzf open-sharc-toolchain-v0.5.0-x86_64-linux.tar.gz
export PATH=$PWD/open-sharc-toolchain-v0.5.0-x86_64-linux/bin:$PATH
```

Then use `sharc-build` and `sharc-cc` below without the `target/release/` prefix. What each
release contains is in `docs/releases/`.

### Your first program

Save this as `gain.c`:

```c
float buf[8] = {1, 2, 3, 4, 5, 6, 7, 8};
volatile float result;

static void gain(float *x, int n, float g) {
    for (int i = 0; i < n; i++) x[i] *= g;
}

int main(void) {
    gain(buf, 8, 0.5f);
    float s = 0;
    for (int i = 0; i < 8; i++) s += buf[i];
    result = s;                       /* 18.0 */
    return 0;
}
```

Build it:

```sh
target/release/sharc-build -o gain.ldr gain.c
```

This compiles, links with the run-time library and writes three files: `gain.ldr` (the boot
stream you would put in the chip's flash), `gain.elf` (the executable) and `gain.map` (where
everything went in memory). It also prints how full each memory block is.

To see the assembly the compiler produced:

```sh
target/release/sharc-cc -O2 -S -o gain.s gain.c
```

### Run it on the simulator

Build the simulator once (`cd ../open-sharc-sim && cargo build --release`), then run the
program in its debugger: stop at `main`, run to its end, and print `result`. The debugger takes
the chip from the ELF file, so `gain56.elf` works the same way.

```text
$ ../open-sharc-sim/target/release/sharc-dbg gain.elf
(sharc) b _main
(sharc) c
(sharc) finish
(sharc) p result
result @ 0xb2035 = 0x41900000 (fix 1099956224, flt 18)
(sharc) q
```

The debugger prints the word as hexadecimal, as an integer (`fix`) and as a float (`flt`): the
result is 18. Type `help` for the other commands (step, registers, memory, disassembly,
backtrace).

To measure instead of debug, `sharc-dbg --profile gain.elf` prints the cycle count, where the
stalls came from, and the cycles spent in each function and hardware loop.

### Build for the ADSP-21371

```sh
target/release/sharc-build -mcpu=adsp-21371 -Os -o gain.ldr gain.c
```

Use `-Os` when the speed build (`-O2`, the default) outgrows internal code memory.
The compiler uses SIMD only for accesses it can prove internal. The application brings
up SDRAM on this processor. See [the ADSP-2137x ABI](docs/abi.md#adsp-2137x--mcpuadsp-2137x).

### Build for the ADSP-21489

```sh
target/release/sharc-build -mcpu=adsp-21489 -o gain.ldr gain.c
```

This builds one DSP image. `sharc-cc` and `sharc-as` accept the same option and define
`__ADSP21489__` and `__ADSP2148X__`. The chip shares the ADSP-21469 core model, ABI and
5 Mbit SRAM layout ([ADSP-2148x data sheet](https://www.analog.com/media/en/technical-documentation/data-sheets/adsp-21483_21486_21487_21488_21489.pdf), rev I, table 5).
It has its own ELF family (4), runtime objects, [linker map](crates/sharc-ld/mem/adsp21489.mem)
and [silicon workarounds](docs/abi.md#adsp-21489--mcpuadsp-21489). Rebuild all objects for
this target. Use a matching `open-sharc-sim` checkout with `Cpu::Adsp21489` support.

For images that load into SDRAM bank 0, add `--ext-init board.init` to `sharc-build` or
`sharc-ldr build`. Use [SDRAM settings](crates/sharc-ldr/README.md#sdram-on-the-adsp-21489)
for the clock **during boot**, before `main` runs. The loader does not set the PLL.
Board clocks, audio routing and transferring the image to each DSP are up to the board
software. Boot on WING hardware has not been verified.

### Build for the ADSP-2156x

Compile and link with `sharc-cc`, then make the boot stream with `sharc-romldr`:

```sh
target/release/sharc-cc -mcpu=adsp-2156x -O2 -o gain56.elf gain.c
target/release/sharc-romldr build gain56.elf -o gain56.ldr
```

### Settings

| setting | code |
|---|---|
| none, `-O`, `-O1`, `-O2`, `-O3` | for speed |
| `-Os` | for size |
| `-O0` | without the optimiser: large and slow, to compare the results of the others with |
| `-ffast-math`, with any of them | quick division of `float`, sums in another order |

The run-time library is the same at every setting. With `-ffast-math` a quotient of two `float`
values is up to 3 units in the last place off in the simulator; with any start value the manual
allows a chip it is at most 4. And `x / 0` is
not a number. A whole quotient can therefore come out just below the whole number, and
`(int)(a / b)` or `floorf(a / b)` one lower than without it. Add half a step before you round down, or
leave the option out where that counts.

Compiling a source from somebody else? It can name any file that you may read, with `#include` or in
an `asm`. `sharc-cc --read-within=DIR` reads files in that folder and below it only; give it once for
each folder. It does not reach Faust programs: Faust opens any file and address that one names.

### Audio programs written in Faust

[Faust](https://faust.grame.fr) is a language for audio effects and synthesizers: you describe
the signal flow, and the Faust compiler generates the code. A Faust program is just one more
input to `sharc-build`, and it is compiled **directly**, without going through C.

How it works: `tools/faust-sir` adds a backend to the Faust compiler, `faust -lang sir`, that
writes this compiler's intermediate representation (sir, see below) instead of C. Faust knows
things about a program that C has no way to say, and the backend passes them on: which pointers
never overlap, which state is only read, which delay lines are ring buffers, which values change
only when an event happens. The SHARC backend uses those facts to make faster code.

1. Build the Faust compiler with the backend (once; needs cmake and g++, fetches a pinned Faust
   release):

   ```sh
   tools/faust-sir/build.sh            # writes target/faust-sir/bin/faust and faust-sir
   ```

2. Write the Faust program, `gain.dsp`:

   ```faust
   import("stdfaust.lib");
   process = _ * 0.5 : fi.lowpass(2, 1000);
   ```

3. Call it from C, `main.c`:

   ```c
   #include "gain.h"                      /* written by sharc-build */

   static gain dsp;
   static float in[32], out[32];

   int main(void) {
       float *ins[1] = {in}, *outs[1] = {out};
       initgain(&dsp, 48000);                 /* sample rate */
       for (int i = 0; i < 32; i++) in[i] = 1.0f;
       computegain(&dsp, 32, ins, outs);      /* 32 samples in, 32 out */
       return 0;
   }
   ```

4. Build both in one step:

   ```sh
   target/release/sharc-build -o app.ldr main.c gain.dsp
   ```

   `sharc-build` runs Faust, writes `gain.h` (the `gain` type and the functions `initgain`,
   `computegain`, ...) next to `app.ldr`, compiles the program and links everything.

Along the way it checks the licences of the Faust library code your program pulls in, and stops
if one would not let you ship the result. Useful options: `--faust-sir PATH` (or `$FAUST_SIR`)
if Faust is installed elsewhere; `--exact` for exact floating point (Faust code is compiled with
fast maths by default); `--faust-via c` to go through Faust's ordinary C output instead, which
works with any Faust 2.79.3 and computes the same output, word for word. `sharc-faust` is the
same front end on its own, plus the Faust differential test. See `docs/faust.md`; for Faust and the
compiler in a web page, `docs/wasm.md`.

### FIR filters

At `-O2`, when a SIMD loop broadcasts taps alongside loads from a different global
array, the compiler marks the taps for a separate SRAM block (PGR 4-110). The default
maps place explicit `__pm` data first, then fit `.data.autopm.*` sections into spare
`PMDATA`. The rest stay in DM, as do candidates when `__pm40` uses block 2. Zeroed
candidates use loadable words instead of `.bss`, so the image can grow. `-Os` skips this.

Check the link map for [`fir_cab.c`](crates/sharc-cc/tests/bench/fir_cab.c). To require
PM placement, use `float __pm h[TAPS];` as in
[`fir_cab_pm.c`](crates/sharc-cc/tests/bench/fir_cab_pm.c). Named sections keep their
placement. Custom maps can opt in with `prefer .data.autopm.* PMDATA` after `.pmdata`
and before the ordinary `.data.*` rule.

## Floating point

| C type | format |
|---|---|
| `float`, `double` (default) | 32-bit IEEE single; denormals flush to zero, as on the chip |
| `double` with `-fdouble=40`; `long double` with `-fdouble=40` or `-flong-double=40`; `__f40` always | the SHARC's native 40-bit extended float: 8-bit exponent, 31-bit fraction, about 9 decimal digits |
| `double` with `-fdouble=64` (or `-fdouble64`) | 64-bit IEEE double: in software on the ADSP-2146x; `+`, `-`, `*`, compares and conversions with the SHARC+ 64-bit float instructions on the ADSP-2156x |

One source builds in any of the three: write `double` where the extra precision matters and
choose the format with `-fdouble=32` (the default), `40` or `64`. Every object records the format
its interface uses, and `sharc-ld` refuses to link objects that disagree.

### 40-bit double

Arithmetic on 40-bit values is as fast as on 32-bit ones; what costs time is moving them to and
from memory. An ordinary `double` array works everywhere, at two memory words a value. An array
declared with `DOUBLE_DM` or `DOUBLE_PM` from `<sharc40.h>` keeps each value in one 40-bit
memory word, which is the form for the arrays a filter walks. Loops that compute more than they
move (a waveshaper, a polynomial) use both arithmetic units in either form. An example:

```c
#include <math.h>
#include <sharc40.h>

double DOUBLE_DM x[4] = {1.0, 2.0, 3.0, 4.0};          /* data memory */
const double DOUBLE_PM h[4] = {0.5, 0.25, 0.0, 0.25};  /* program memory */
volatile int result;

int main(void) {
    double s = 0;
    for (int i = 0; i < 4; i++) s += x[i] * h[i];      /* 2.0 */
    result = (int)(sqrt(s) * 1000000000.0);
    return 0;
}
```

The same file builds in both formats, and only the digits differ:

| build | `result` | |
|---|---|---|
| `sharc-build -o root.ldr root.c` | 1414213504 | 32-bit `double` |
| `sharc-build -fdouble=40 -o root.ldr root.c` | 1414213562 | 40-bit `double` |

`<math.h>`, `printf` and `strtod` follow the 40-bit format; with `-fdouble=64` they do not work
on `double` yet. `docs/double40.md` ("Using 40-bit double") has the cost of each memory form,
when to use which, and the rule for external memory. The layouts and calling conventions are in
`docs/abi.md`, the accuracy of each function in `docs/libm.md`.

## Build times and clocked loops

Most modules compile in seconds. A module with a *clocked loop* (an event-driven sample loop,
such as a pitch tracker or a gate, that the compiler runs as a kernel behind a guard that rarely
fires) can take minutes the first time. For each such loop, KSYN, the compiler's kernel engine,
searches for a modulo-scheduled kernel, and the compiler keeps that kernel only when it beats
the plain loop. The search is bounded by effort (attempts and engine steps), not by time, so
the same source gives the same code on any machine, however loaded.

- **Later compiles.** `sharc-cc` keeps each loop's search result in a cache for each user,
  `$XDG_CACHE_HOME/sharc-cc/ksyn-cache` (`~/.cache/sharc-cc/ksyn-cache` when that variable is
  unset, `~/Library/Caches` on macOS, `%LOCALAPPDATA%` on Windows). A rebuild of unchanged
  loops replays the result instead of searching again, and the code is the same.
  `-fkernel-cache=FILE` or `SIR_CLOCK_CACHE=FILE` moves the cache; `-fno-kernel-cache` or
  `SIR_CLOCK_CACHE=0` turns it off. `sharc-build` passes both options on to every compile.
- **Threads.** `SIR_CLOCK_JOBS` (default 4) is one compile's thread budget, shared by the
  search and by compiling the module's functions side by side. The output is the same at
  any count.
- **Fast builds.** `SIR_CLOCK=0` compiles without the clocking pass: plain loops, no search.
- **Firmware and factory builds.** `-fwcet-safe` (for `sharc-cc`, `sharc-build` or
  `sharc-faust`) clocks no loop, whatever the environment or a clocking profile says. A
  clocked loop is faster on average but slower when its guard fires on every sample, so a
  build whose timing budget is the worst case needs this option.

Whole-compile times of the trk and rotary benchmarks' loop modules (`sharc-cc -c -O2
-ffast-math`), measured on a loaded 8-CPU machine; an idle machine is faster. *Cold* means an
empty cache and *warm* means every kernel was already in the cache. These were measured before
the cache became the default; with it, every compile after the first is a warm one.

| build | adsp-2156x cold → warm | adsp-2146x cold → warm |
|---|---|---|
| trk | about 461 s → 134 s | about 261 s → 218 s |
| rotary | about 71 s | about 74 s |

The design is in `docs/design/clocking.md` (section 4.25 lists every setting and its default)
and `docs/design/ksyn.md` (sections 5.8 to 5.14 cover the search's time).

## The parts of the compiler

- **cfront** reads C11 with 32-bit `char` (the SHARC has no smaller unit), like the vendor's model.
  Nesting, operator chains, derived types and macro expansion are bounded far above C's
  translation limits; beyond a bound the unit is rejected with one error (`crates/cfront/src/lib.rs`).
  `double` is 32, 40 or 64 bits, by option ("Floating point" above).
- **faust-sir** is the Faust compiler with a sir backend (`tools/faust-sir`): Faust programs
  enter here, skipping C.
- **sir** is the compiler's intermediate representation: a typed SSA form with DSP operations
  (saturation, fractional multiply-accumulate, circular buffers, two-lane SIMD) and an
  interpreter that computes exactly what the chip computes. Most optimisations work here.
- **sharc-cc** selects instructions, allocates registers over the two register files, forms
  hardware loops, software-pipelines loops (modulo scheduling) and packs several operations into
  one instruction.
- **sharc-isa** describes the instruction set and the machine's timing as data. The simulator
  uses the same description, so the compiler's cost model and the simulator cannot drift apart.

The design decisions are recorded in `docs/architecture.md` and `model/decisions.yml`.

## How we know it is right

- Optimised code is checked against the unoptimised interpreter: outputs must be bit-identical.
- `sharc-cc-tv` and `sir-tv` check, per function, that the optimised program computes the same
  as the source (translation validation, `docs/translation-validation.md`).
- Kernels and whole programs run on the simulator and are compared with golden results; cycle
  counts and code sizes have budgets that the tests enforce (`docs/perf.md`).
- Parts of the compiler are proved with Kani. The assembler, the C front end, the ELF reader, the
  instruction decoder and the solver-output readers are fuzzed (`docs/static-analysis.md`).

## Repository map

| where | what |
|---|---|
| `crates/cfront` | C front end |
| `crates/sir`, `crates/sir-*` | intermediate representation, optimiser, bounds, e-graphs, SMT and translation validation |
| `crates/sharc-cc`, `crates/sharc-cc-tv` | the compiler backend and its validator |
| `crates/sharc-isa` | instruction set and machine model |
| `crates/sharc-as`, `sharc-ld`, `sharc-ldr`, `sharc-obj`, `sharc-binutils` | assembler, linker, boot streams, object format, inspection tools |
| `crates/libsharc-rt` | run-time library linked into your programs (MIT) |
| `crates/sharc-wcet` | worst-case execution time analysis |
| `crates/sharc-bench` | benchmark kernels and the performance tests |
| `crates/sharc-superopt` | superoptimiser that finds and proves peephole rules |
| `crates/sharc-faust`, `tools/faust-sir` | Faust front end and the Faust compiler's sir backend |
| `crates/sharc-ksyn` | kernel search for clocked loops |
| `docs/` | ABI, 40-bit guide, maths library, assembler syntax, object format, SHARC+ notes, performance tables, release notes |
| `model/` | requirements, architecture and decisions in machine-readable form |

## Status

Usable and tested, still young. All four processors are supported from C to boot stream. The latest
release is v0.5.0. All testing so far is on the simulator: nothing in this repository has been
verified on a real chip yet.

- The ADSP-2146x is the most complete target. Its benchmark output is held byte for byte by a
  golden test (`crates/sharc-bench/tests/golden_2146x.rs`).
- SHARC+ (ADSP-2156x) works from the assembler to the run-time library, and its compiler tuning
  continues (`docs/sharc-plus.md`).
- The ADSP-2137x was tested with one firmware, whose output on the simulator matches that of the
  vendor's compiler bit for bit for 24-bit samples; nothing ran on a chip yet. What the processor lacks, and what the
  compiler does about it, is in `docs/abi.md`, "ADSP-2137x".
- The firmware of two mixers, the Behringer X32 and WING, is built with these tools too:
  [what works and what is missing](docs/status.md).
- `sharc-wcet` works for the ADSP-2146x only.
- `double` can be 32 or 40 bits with the full library; `-fdouble=64` has the arithmetic but no
  `<math.h>` functions and no `printf` of `double`.
- Clocked loops are on by default (`docs/design/clocking.md`). The first compile of a module
  with such a loop can take minutes (see "Build times and clocked loops" above).

### Known problems

v0.1.0, v0.2.0, v0.3.0, v0.3.1 and v0.3.2 have the thirty-seven faults below: they turn a correct
program into wrong code without a message. **Each of the thirty-seven is corrected in v0.4.0.**
Upgrade, or use the way round where [`docs/known-problems.md`](docs/known-problems.md) gives one. It has a complete program for each; a test runs all of them at every setting, on
both processors. The runs were in the simulator, not on a chip. The first ten were compiled for the
ADSP-2146x at every setting; with these releases they were not run for the ADSP-2156x. The five
releases gave the same results:

| | what triggers it | what goes wrong | no option, `-O` to `-O3`, `-O0` | `-Os` |
|---|---|---|---|---|
| 1 | some nested loops over two running values, with work after the inner loop | the program stops for ever | wrong | right |
| 2 | `for (; i <= n; i++)` with a second way out, `n` the largest integer | the loop does not run | wrong | wrong |
| 3 | an array index kept from the round before, chosen by a condition on this round's value | an old value is read | wrong | wrong |
| 4 | many values loaded before a loop, one changed in the loop and not stored | the variable in memory changes | wrong | wrong |
| 5 | an inner loop with an unsigned counter that passes `0x80000000` | an old value is read | wrong | right |
| 6 | two pointers to the same word in a loop that copies one to the other | an old value is read | wrong | wrong |
| 7 | a store through a moving pointer in the test of a loop | wrong memory contents | wrong | right |
| 8 | a loop whose bound is in memory, with a store in its test that can reach the bound | wrong number of rounds | wrong | right |
| 9 | the same with an inner loop, and a store just after it | wrong number of rounds | wrong | right |
| 10 | pointers to overlapping structures or unions that move in a loop | wrong memory contents | wrong | right |

The others were compiled with the same five releases for both processors, with `-O2` and with
`-Os`. The remaining `-O` settings were not run; they mean `-O2`. Where nothing else is said, the
five releases gave the same results:

| | what triggers it | what goes wrong | 2146x `-O2` | 2146x `-Os` | 2156x `-O2` | 2156x `-Os` |
|---|---|---|---|---|---|---|
| 11 | a ring buffer beside a pointer that moves 31 words a round | wrong addresses | wrong | right | wrong | right |
| 12 | 40-bit values in a loop that also writes through a pointer another one may meet | an old value is read | wrong (v0.1.0: right) | right | wrong (v0.1.0: right) | right |
| 13 | an inner loop of no rounds, whose start is near the largest integer and whose end is near the smallest | the inner loop runs | wrong | right | right | right |
| 14 | a cascade whose sections write their output before they read their input, in place | the next section reads the wrong samples | right | right | wrong | right |
| 15 | a cascade whose loop reads a state word from memory that it stores after the loop | an old value is read | right | right | wrong | right |
| 16 | `if (c) *p += x;` in a loop, while an interrupt handler or the DMA writes `*p` | the word is written although `c` is false, so what the handler wrote is lost | wrong | wrong | wrong | wrong |
| 17 | more values loaded from memory than there are registers, in a function that also accesses `volatile` memory | the words they came from get values that the program never stores there, even `volatile` words, so what an interrupt handler wrote is lost | wrong | wrong | wrong | wrong |
| 18 | two `volatile` accesses to different addresses with no jump or call between them | the second comes first, so a "ready" flag is set before the data is there | wrong | right | wrong | wrong |
| 19 | copying a whole `volatile` structure: `m = box;` | the copy is made as if `box` were not `volatile`: a loop that waits for a new message never sees it | wrong | wrong | wrong | wrong |
| 20 | an array inside a `volatile` structure: `box.words[2]` | the word is read as if it were not `volatile`: a loop that waits for it never sees it change | wrong | wrong | wrong | wrong |
| 21 | a loop that reads a word, calls a function that changes it, and uses what it read only behind `if (a \| b)`, where `a` and `b` are products | the new value is used in place of the one read | wrong | wrong | wrong | wrong |
| 22 | an interrupt during a `float` division, 40-bit arithmetic or a sum of products, whatever its handler does; during a ring buffer or SIMD code, when the handler uses them too | the interrupted code goes on with changed registers and gives a wrong result | wrong | wrong | wrong | wrong |
| 23 | a word is read through one pointer and then written through another, for example in a delay line that reads the oldest word and puts the newest in its place | the read gets the new word | wrong | wrong | wrong | wrong |
| 24 | a loop that reads and changes the words of a ring buffer in place, with a position that goes back to 0 at its end | the word behind the buffer is read in place of the first one | wrong | right | wrong | right |
| 25 | an inner loop that forms `sum + x` in each round, and a sum that gets the last of these after it | each round adds to the result of the round before | wrong | wrong | wrong | wrong |
| 26 | the address of an array element, used after the index is stepped: `p = &table[at]; at += step; x = *p;`; also a comparison or conversion of a counter's old value | the stepped value is used | wrong | wrong | wrong | wrong |
| 27 | a variable that keeps a counter's value from before its last step | the stepped value is kept | wrong | right | wrong | right |
| 28 | a loop that stores a 40-bit value and reads one of its bytes through another pointer | an old value is read | wrong from v0.3.0 on | right | wrong from v0.3.0 on | right |
| 29 | a 40-bit value read in a loop that changes its second word through another pointer | an old value is read | wrong | wrong in v0.1.0 only | wrong | wrong in v0.1.0 only |
| 30 | an interrupt handler and the program both call a function with more constants than registers | the interrupted call goes on with the handler's values | wrong | wrong | right | right |
| 31 | a function that gets the address of a union or array and has a 64-bit store to it | the second word keeps its old value | wrong | right | wrong | right |
| 32 | `char text[8] = "abc"` inside a function | the rest of the array is not set to 0 | wrong | wrong | wrong | wrong |
| 33 | `unsigned _Fract` of 0.5 or more divided by an integer | wrong quotient | wrong | wrong | wrong | wrong |
| 34 | a second initialiser for one member, as in `{[0] = {1, 2}, [0] = {3}}` | what the second does not name keeps the value of the first | wrong | wrong | wrong | wrong |
| 35 | a constant of type `unsigned _Accum` | twice its value | wrong | wrong | wrong | wrong |
| 36 | `_Fract` compared with an integer | the integer is cut to the range of `_Fract` first | wrong | wrong | wrong | wrong |
| 37 | a loop that stores one value in two variables that are read only after it | both keep the value from before the loop | wrong | wrong | wrong | wrong |

In fault 16 the word was also read before the loop although `c` is false. If `p` is not a valid
address then, that read whatever is there, a register of the chip for example. Fault 18 stands for
two programs, one that is wrong on the ADSP-2146x and one on the ADSP-2156x. The simulator of that
time hid fault 23: it did the PM access of an instruction before the DM access. Tests that
passed there with these releases do not rule it out.

The compiler now follows the `volatile` accesses of each function from the front end to the last
instruction. If a pass changes their number or their order, it ends with an error instead of
writing code ([`docs/translation-validation.md`](docs/translation-validation.md) says what this
check does not see).

Other faults of this kind may exist. To look for one in your own program, compile it also with
`-O0`, which leaves the optimiser out, and compare the results; "Settings" above says what else may
differ. Do not use the output where a wrong result can do damage.

Known gaps and open questions are in `docs/open-questions.md`. Contributions are welcome: please read
`CONTRIBUTING.md` first, because everything here must come from public documentation.

## Licences

In short: **the tools are GPL, and nothing they put into your program is.** You can build closed,
commercial products with this toolchain.

- **The tools are GPL-3.0-or-later** (`LICENSE`): the compiler, assembler, linker, boot-stream
  builder, analysers, tests and scripts.
- **Everything that ends up inside your program is MIT** (`LICENSES/MIT.txt`). Each such file says
  `SPDX-License-Identifier: MIT`:
  - `crates/libsharc-rt` (the run-time library: start-up code and interrupt dispatch, helpers,
    libm, DSP library, SHARC+ support);
  - `crates/cfront/src/headers.rs` (the compiler's built-in C headers);
  - `crates/sharc-ld/mem/*.mem` (default memory descriptions);
  - `crates/sharc-ldr/kernel/spi_slave.s` (the boot kernel written into every boot stream);
  - `crates/sharc-faust/mit/` (the prelude, declarations and harness texts the Faust front end
    pastes into generated sources).
- **Output exception** (`LICENSES/GPL-3.0-output-exception.txt`, an additional permission under
  GPLv3 section 7, in the manner of Bison's parser-skeleton exception): the GPL covers the tools,
  not what they produce. The source, assembly, object code, executables and boot streams the tools
  generate from your input, including any of the tools' own code they copy into it, may be used
  under terms of your choice, together with the MIT run-time parts linked into them
  (ADR-TC-LICENCE-GPL).
- Third-party code keeps its own licence (`docs/third-party.md`). GPL-3.0-compatible copyleft code
  may enter the tools, never the run-time parts.

SHARC, SHARC+ and Analog Devices are trademarks of Analog Devices, Inc. This project is not
affiliated with or endorsed by Analog Devices.
