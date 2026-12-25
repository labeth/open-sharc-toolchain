# libsharc-rt: run-time library for sharc-cc

Written in C and SHARC assembly for our own toolchain (no vendor run-time sources).

- `src/crt0.s`: interrupt vector table (section `.ivt`, 42 vectors of four instructions,
  PGR Table B-2), reset entry `_start` (ABI machine state of docs/abi.md: MODE1, MMASK,
  constant M registers, L registers, the alternate DAG registers that fast interrupt
  handlers use, stack at `__stack_end`, `.bss` cleared), calls
  `_main` and stores its result in `__sharc_exit_code`, then idles.
- `src/dispatch.s`: the common interrupt dispatcher of both processors. It saves every register
  that a C function may change, clears the L registers and calls the C handler registered with
  `sharc_install_isr(irq, handler)`.
- `src/rt.c`: helpers called by the backend (`__sharc_udiv`/`sdiv`/`urem`/`srem`, 64-bit
  multiply, divide, shifts, compares, `__sharc_fdiv`, `__sharc_fsqrt`, integer/fract <->
  float conversions), `memcpy`, `memmove`, `memset`, `memcmp`. A program that links the sources
  itself takes `src/rt40.c` (the 40-bit float helpers) and `src/string.c` (`strlen`, `strcmp`,
  `strcpy`) only when it uses them; the driver links all of them.
  Every helper reproduces the `sir` interpreter's bits; `crates/sharc-cc/tests/rt_sim.rs`
  checks them in the simulator on random and edge-case inputs. `__sharc_fdiv` is
  hand-written assembly (file-scope `asm` in `rt.c`) for two normal operands: `RECIPS` seed
  and two Newton steps (PGR 11-41) on the significands, the exact integer remainder corrects
  the estimate (so the result does not depend on the seed's accuracy), round to nearest
  even, `FLOAT q BY e` packs with overflow to infinity and flush to zero (PGR 11-39); about
  75 cycles per call (was 210). Zeros, infinities and NaNs go to
  `_sharc_fdiv_special`, which only selects the special result (NaN, +-infinity, +-zero),
  so a timing analysis sees no normal-operand path behind the fast one; the correction
  loops run at most 7 times (`crates/sharc-cc/tests/fdiv_bound.rs`). `__sharc_fsqrt` estimates in float (reciprocal square root by a linear
  seed and Newton steps) and corrects with the exact integer remainder (about 200 cycles).
  `__sharc_fdiv40` and `__sharc_fsqrt40` (40-bit division and square root, correctly rounded)
  are assembly too, in `rt40.c`, without loops: `RECIPS` / `RSQRTS` and Newton steps in 24-bit
  floats give a 24-bit estimate, the integer multiplier its exact remainder modulo 2^32, that a second
  digit, and a comparison of exact 64-bit products the last bit; 95 and 78 cycles per call
  (103 and 93 on the adsp-2156x), for any seed table of the documented accuracy
  (`crates/sharc-cc/tests/f40_exact.rs`; derivation in docs/libm.md). Operands that are not
  normal numbers go to `_sharc_fdiv40_special` / `_sharc_fsqrt40_special` (C).
- The driver builds `rt.c`, `rt40.c`, `string.c` and `softdouble.c` with `-Os` (sharc-cc
  `driver::runtime_opts`); the division, multiplication and square-root helpers carry
  `__attribute__((hot))` and stay at `-O2`. The `dsp.c`/`accel.c` block kernels are `hot` too.
- `src/dsp.c`: `sharc_fir_fr` (1.31 block FIR with 80-bit accumulation, bit-exact against a
  model of the multiplier), `sharc_biquad_f` (float biquad cascade, transposed direct form
  II), `sharc_fft_twiddles` and `sharc_fft_f` (radix-2 complex FFT, checked against a
  double-precision DFT); `crates/sharc-cc/tests/dsp_sim.rs`.
- `src/accel.c`, `src/accel.h`: polling drivers for the 2146x FIR, IIR and FFT accelerators
  (HWR chapter 7, TCB tables 3-19..3-22), built with a register header `adsp2146x.h` on the
  include path (the user's; `crates/sharc-cc/tests/include/adsp2146x.h` has every name they use): TCB set-up and chaining, start/poll/wait/stop per accelerator, and block
  functions with the semantics of `dsp.c` (`sharc_fir_accel_fr` bit-identical to
  `sharc_fir_fr`, `sharc_biquad_accel_f` bit-identical to `sharc_biquad_f`,
  `sharc_fir_accel_f` float FIR, `sharc_fft_accel_f` small FFTs of 16..256 points);
  `crates/sharc-cc/tests/accel_sim.rs` runs them on the simulator's FIR/IIR/FFT models.
- `src/softdouble.c`: IEEE binary64 helpers for `-fdouble64` (`__sharc_dadd`/`dsub`/`dmul`/
  `ddiv`/`dsqrt`/`dmin`/`dmax`/`dcmp` and the conversions to and from float, 32/64-bit
  integers and fracts), bit-exact to `sir` (nearest-even with subnormals, canonical NaN);
  division and square root take digits from float estimates corrected against exact
  remainders. `crates/sharc-cc/tests/softdouble_sim.rs` checks every helper in the
  simulator on edge cases and random inputs and runs a `-fdouble64` C program.
- `.data` is not copied by crt0: the loader places initialised data directly.

Not yet: interrupt-driven accelerator drivers and FFTs above 256 points, "fast" interrupt
handlers using the alternate registers.
