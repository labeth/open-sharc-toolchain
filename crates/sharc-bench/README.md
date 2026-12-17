# sharc-bench

The compiler's performance regression gate (REQ-TC-071, ADR-TC-PERF-BENCH). Sound kernels in C
are compiled by sharc-cc, linked with crt0 and libsharc-rt, and run in the `sharc` simulator
(ADSP-21469 memory map; SHARC+ runs, `sim::run_on_sharc_plus`, link as `-mcpu=adsp-2156x`
with the ADSP-21569 map and the SHARC+ run-time library). On the 21469 map the simulator has DDR2
storage for data placed in external memory (`__attribute__((section(".ext")))`), without the
external port's wait states. Every result
is checked, and the cycles of `bench_run()` must stay within budget.

## Kernels

Each kernel is a C file that defines `bench_init` (deterministic inputs), `bench_run` (the
measured work) and a float array `out`. The cycles are those of `bench_init(); bench_run();`
minus `bench_init();` alone, with stalls included. The kernel table is `KERNELS` in
`src/lib.rs`:

- The twelve hot loops of the project's DSP code are in `crates/sharc-cc/tests/bench/`.
- The research kernel set is in `kernels/`: FIR-128, chorus, 2x and 4x oversampled
  waveshapers, a NAM layer and an FDN.
- Two clean-room piano kernels are also in `kernels/`:
  - `piano_string.c` holds coupled waveguide strings with Thiran tuning, dispersion
    allpasses, a loss filter, a bridge junction and a felt hammer.
  - `piano_longit.c` holds longitudinal modes driven by the squared transverse motion.
  - Both are written from the papers their headers cite, not from any synthesiser's code.

- Math kernels are also in `kernels/`. Each comes in two versions: one calls libm
  (`<math.h>`) and the `_fast` one calls the fast tier (`<sharc_math.h>`, docs/libm.md):
  - `shaper_tanh` is a 2x oversampled tanh waveshaper;
  - `comp_db` is a compressor with a dB gain computer;
  - `osc_vibrato` holds sine voices with per-sample vibrato by `exp2f` and `sinf`.
  - `eq_setup` has no fast version. It recomputes peaking-EQ coefficients every block with
    `powf`, `sinf` and `cosf`.
- For kernels that include a math header, the interpreter runs the kernel and all of libm as
  one translation unit (`src/libm.rs`). The x86 build compiles the libm sources and uses
  cfront's headers.

- `faust_*.c` are Faust programs compiled to C by `sharc-faust` (docs/faust.md);
  their `.dsp` sources are in `faust/`. Regenerating them needs Faust; the tests do not.

Sources and licences are listed in docs/third-party.md.

## Oracles

1. **Interpreter.** The `sir` interpreter runs the unoptimised and the optimised IR. Both
   must equal the simulator bit for bit (`-O2`, `-Os`).
2. **x86 build.** The same C is built for x86 with the host C compiler (`$CC`, else `cc`;
   `src/host.rs`, `host/`). The build uses SSE arithmetic, `-ffp-contract=off`,
   `-fno-builtin` and `-fsingle-precision-constant`. `double` is mapped to `float`. FTZ and
   DAZ are set before the kernel. Its output must equal the simulator bit for bit (`-O2`,
   `-Os`).
   - A missing compiler fails the test with its name.
   - Kernels whose results depend on SHARC-only arithmetic set `host: false`. That covers
     RECIPS/RSQRTS seeds, `_Fract` and `__f40`.
3. **Fast-math.** With `-ffast-math`, the result must stay within `FAST_TOL` (1e-4,
   relative to the largest output) of the in-order interpreter.

All kernels, the math kernels included, are bit-identical with x86 at `-O2` and `-Os`. No FTZ difference at the
underflow boundary has shown up. If a future kernel differs only there, mark the case in its
`Kernel` entry. Do not loosen the comparison.

## Budgets

`budgets.toml` holds the accepted cycles and executed stack accesses per flag set (`O2`,
`fast`, `Os`) and kernel, with `code`, the identity of the programs they were measured on.

- A row is **one measurement**: its cycles and stack accesses come from the same run. Never
  lower one field by hand or take each field's minimum over builds: such a row pairs
  numbers no build produced, and the field kept low hides the other's rise. When the
  measured code is the row's code but the numbers differ, the run **fails**.
- A run **fails** above the accepted value + 5 %.
- A run more than 3 % below the accepted value is **reported** as an improvement.
- To accept a change that moves cycles, run
  `cargo run -p sharc-bench --release -- --update-budgets` in the same commit as the
  compiler change. It re-measures every kernel in every set with all oracles, then rewrites
  `budgets.toml` and the table between `<!-- bench:begin -->` and `<!-- bench:end -->` in
  docs/perf.md.
- The test `perf_md_matches_budgets` fails when the table and the file differ.

## Tests

| test | when | what |
|---|---|---|
| `kernels::o2_kernels` | every push | every kernel, `-O2`, all oracles, budget |
| `kernels::fast_guards` | every push | `-ffast-math` budgets of kernels that once regressed there (`FAST_GUARDS`) |
| `kernels::fast_and_os_kernels` | weekly (`--ignored`) | `-ffast-math` and `-Os` |
| `budgets::*` | every push | budget coverage, perf.md drift, a lowered budget fails, an injected miscompile is caught by the x86 oracle |

Environment variables:

- `SHARC_BENCH_ONLY=a.c,b.c` runs only these kernels.
- `SHARC_BENCH_THREADS=n` sets the number of worker threads.
- `SHARC_BENCH_CIRCBUF=1` compiles with `-fcircbuf` (DAG circular buffers, ADR-TC-CIRCBUF), to
  compare cycles; the budgets are those of the default build.
- `SHARC_BENCH_MAX_STEPS=n` sets the instructions a run may execute before it counts as hung
  (default 200 million).
- `-- --nocapture` prints the table.

## Command line

```text
sharc-bench FILE.c [--fast | --os] [--out N] [--hot N] [--asm] [--host] [--json] [--host-words]
                   [--sim A.c,B.sir [--check-facts]] [--cpu adsp-2156x]
                   [--clock-profile-out FILE | --clock-profile-use FILE | --no-clock-profile]
sharc-bench --all [--set O2,fast,Os] [--json]
sharc-bench --update-budgets
```

- `FILE.c` is any file with the kernel shape. The tool prints the cycles, the stack accesses
  and `out[..N]`.
- `--hot N` lists the N most expensive instructions.
- `--asm` writes `FILE.c.s`.
- `--host` compares the output with the x86 build.
- `--json` prints one JSON object.
- `--host-words` (with `--json`) adds the x86 build's `out[..N]` as `"host"`, unjudged and in
  every set: `sharc-faust difftest` measures the differences itself (docs/faust.md).
- `--cpu adsp-2156x` compiles for SHARC+ (`-mcpu=adsp-2156x`), links with the ADSP-21569 map
  and the SHARC+ run-time library and runs on the simulator's SHARC+ core (`sharc-faust
  difftest --cpus 2146x,2156x`); the JSON names the processor (`"cpu"`).
- A run that fetches outside the program's code (a return to a bad address, a jump through a
  clobbered register) stops at once with `crash: ...`, naming the branch that led there and the
  last instructions executed; an exit code other than main's is `crash: exit codes`.
- A file that is identical to a harness kernel is also judged against its budget.
- **Clocking profiles by default** (docs/design/clocking.md 4.30, 4.35). When the program
  built for a profile run (`-fclock-profile-generate`) binds a clocked loop, sharc-bench first
  runs it as a profile run on the same input (and the program built without the pass), then
  compiles and measures with the profile it measured. Each source with a clocked loop gets
  its lines in `SOURCE.clockprof` beside it (`--sim A.c,B.sir`: `B.sir.clockprof`), over the
  lines of the same code already there; the lines of other code (the other processor's,
  other options') are kept, so one file serves both CPUs. `sharc-cc` then compiles that
  source with the file by itself, and `sharc-build` builds with it. A program without a
  clocked loop is measured from the profile run's build (it is the default build), with
  nothing written and no extra compile. `--clock-profile-out FILE` writes the whole profile
  to FILE instead; `--clock-profile-use FILE` measures with a profile written before (no
  profile run); `--no-clock-profile` measures without a profile (the unprofiled decision).
  `--all` and `--update-budgets` measure without a profile.
