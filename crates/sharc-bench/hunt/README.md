# Random-program bug hunt

`hunt.py` runs random C programs through every oracle the toolchain has and reports any
disagreement:

- **Programs**: Csmith (BSD-2-Clause, not vendored: installed at user level, e.g. the Fedora
  `csmith` and `csmith-devel` packages unpacked with `rpm2cpio` into `~/.local/opt/csmith`).
  `rt/csmith.h` replaces Csmith's run-time header: `int8_t`/`int16_t` and their unsigned forms
  are 32 bits with 32-bit limits on both sides (SHARC has no narrower types), the safe-math
  wrappers come from Csmith's `safe_math.h` without the floating-point ones, and the checksum
  goes to the globals `bh_crc`/`bh_done` instead of `printf`.
- **Oracles**: the x86 build (`gcc -m32 -ffreestanding`, `rt/host_rt.c`; `-O0` and `-O2` must
  agree, else the program is skipped as undefined), the `sir` interpreter on the unoptimised
  and the optimised IR (`sharc-hunt interp`), and each sharc-cc configuration (`-O0`, `-O2`, `-Os`,
  `-ffast-math`, `--whole-program`, `-fipa-ra`, `-fcircbuf`, `-mcpu=adsp-2156x`,
  translation validation `-fvalidate` through `sharc-cc-tv`) linked and run from `_start` in
  the simulator (`sharc-hunt sim`). `NAME@CPU` runs a configuration for another processor:
  `--configs O2,Os@adsp-21371,O0@adsp-21489`.
- **DSP loops** (`--gen dsp`, `dspgen.py`): random loop kernels over global arrays (unsigned
  and float arithmetic, division by constants and variables, reductions, 64-bit
  accumulators, if/else bodies, early exits, short inner loops, ring-buffer writes with the
  usual index-advance idioms, downward loops, pointer arguments that overlap at small offsets,
  trip counts 0..64), the shapes the back end pipelines, vectorises, versions and turns into
  circular buffers; well defined by construction. Run without the `fast`
  configuration (it reassociates float sums) and, as translation validation takes many
  minutes on them, without `tv`.
- **Rings** (`--gen rings`, `ringgen.py`): random loops over delay lines, of sizes that are and
  are not powers of two, with taps, a second ring and single fields in the same struct, and words
  worked on in place. Their positions live in index registers that wrap, with and without
  `-fcircbuf`, so run both: `--configs O2,Os,circ,plus`. A volatile input keeps some of the loops
  from being pipelined, so the local clean-ups meet plain loops as well. Not with `fast`, as above.
- **EMI** (`--emi N`): N variants per program with statements that the x86-64 gcov profile
  shows unexecuted deleted at random (`rt/host_rt64.c`); each variant gets its own oracle.

Results: `OUT/results.jsonl`, one line per program (rerunning skips finished ones), status
`pass`, `fail` (with the failing configurations), `skip` (no usable oracle: x86 time-out or
`-O0`/`-O2` disagreement) or `cc-timeout` (a compilation over `--cc-timeout` seconds, four
times that for `tv`: a compile-time problem, recorded apart from wrong code); failing
programs in `OUT/fail/<name>/`. A failing program is reduced with C-Vise, the
interestingness test checking that x86 `-O0`/`-O2` still agree and the failing configuration
still differs.

    cargo build --release -p sharc-cc -p sharc-cc-tv -p sharc-bench
    hunt/run.sh hunt-csmith OUT/csmith target/release --seeds 1:5000 --jobs 1 --emi 2 \
      --csmith "--max-funcs 3 --max-block-depth 3 --max-array-dim 2 --max-struct-fields 5"
    hunt/run.sh hunt-dsp OUT/dsp target/release --gen dsp --configs O2,Os,wp,ipara,circ,plus

Smaller Csmith programs than its defaults keep the compile time of a program to seconds (with
the defaults, functions of several thousand IR instructions after inlining take minutes in
register allocation).

To reduce `OUT/fail/NAME/p.c` (configuration options in HUNT_OPTS):

    mkdir r && cp OUT/fail/NAME/p.c r/ && cd r
    HUNT_RT=OUT/rt HUNT_BINS=target/release HUNT_OPTS=-Os cvise ../hunt/interesting.sh p.c
