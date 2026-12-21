# libm: `<math.h>` and `<sharc_math.h>`

`<math.h>` (cfront built-in header) declares the C11 float functions of libsharc-rt's libm
(`crates/libsharc-rt/src/libm/*.c`, one family per file). Each family is a lazy link member
(ADR-TC-LIBM-LAZY, `sharc_ld::link_lazy`): a program links only the families it calls, and a
program without math calls links exactly as without libm. With `-nostdlib`, `-lm` offers them
(`sharc-build --nostdlib -lm` links through sharc-cc).

## Semantics

- Results are the same bits in every build mode: libm is compiled once with fixed options
  (`-O2`, no fast math, `driver::libm_opts`), and `-ffast-math` does not change them, except
  for `fminf`/`fmaxf` (below).
- Inline forms: `<math.h>` makes `fabsf`, `sqrtf`, `fminf`, `fmaxf` and `floorf` inline
  (a call inside a loop costs the hardware loop and the promotion of the loop's state to
  registers). `fminf`/`fmaxf` are the library's C as branch-free selects; `floorf` is TRUNC,
  FLOAT, a compare and a step down, COPYSIGN of the argument, and |x| >= 2^23, infinities and
  NaNs returned as they are. Both give the library's bits for every argument
  (sharc-cc tests/faust_gap.rs: the simulator against the library calls, and the floorf
  sequence modelled with sir::arith against libm's floorf on all 2^32 encodings, an ignored
  test). `(fminf)(x, y)` still calls the library.
- With `-ffast-math` (which defines `__FAST_MATH__`) `fminf`/`fmaxf` are one MIN/MAX
  instruction: no NaN argument is assumed (as GCC's `-ffinite-math-only`); a NaN argument
  gives NaN and a subnormal argument reads as zero.
- The format has no subnormals (PGR 11-6): a subnormal encoding reads as a zero of its sign,
  and a result whose exact value lies below 2^-126 may be +-0 or +-2^-126.
- No errno and no exception flags (`math_errhandling` is 0).
- Error bounds are in ulps of the exact result read as a real number (no rounding of the
  reference): an error of 0.5 means correctly rounded.
- In the default mode `double` is `float`, and the double names (`sin`, `exp`, ...) are
  object-like macros for the float functions. With `-fdouble64` only the float functions exist;
  a double call fails to link with the function named.
- With `-fdouble=40` `double` is the 40-bit format and the double names are object-like macros
  for `__sharc_<name>40` (`sin` is `__sharc_sin40`, declared with `double`, that is `__f40`,
  parameters). The library provides those of the table in "40-bit `double`" below; a call of
  another one fails to link with that name (`undefined symbol ___sharc_sin40`). Calls of
  `fabs` and `sqrt` are inline
  (`__builtin_fabsf40`, `__builtin_sqrtf40`: the correctly rounded `__sharc_fsqrt40`). The float functions work in every model; the library
  uses no `double` in its interface, so it links with any `-fdouble`.
- `nextafterf` steps over the flush-to-zero format: the neighbours of zero are +-2^-126.
- `lrintf`/`lroundf` saturate to the 32-bit `long` range; NaN gives `LONG_MAX`.
- `fminf(-0, +0)` is -0 and `fmaxf(-0, +0)` is +0.

## Accuracy and cost

Errors measured on the host: "all" = every one of the 2^32 encodings
(`SHARC_LIBM_EXHAUSTIVE=1`), "1/509" = every 509th encoding, "pairs" = 2*10^6 structured random
argument pairs. Cycles per call in the simulator on typical arguments, call, return and loop
included (tests/libm_sim.rs, which holds the budgets); they are the C versions as sharc-cc
compiles them, except expf, exp2f, logf, log2f, log10f, sinf, cosf and sincosf, which are
hand assembly on the SHARC (M10):
the same operations in the same order as their C, so the same bits (tests/libm_sim.rs
`assembly_equals_c` compares them on every 2^16-th encoding; the C remains their cold path
and the host model).

| function | bound (ulp) | measured max (ulp) | over | cycles/call |
|---|---|---|---|---|
| fabsf, copysignf, truncf, floorf, ceilf, roundf, rintf, nearbyintf, lrintf, lroundf, modff, frexpf, ldexpf, scalbnf, logbf, ilogbf | 0 | 0 | all | 25-63 (ldexpf 26: one SCALB) |
| fmodf, remainderf, fminf, fmaxf, nextafterf | 0 | 0 | pairs | 38-163 |
| fdimf | 0.5 | 0.5 | pairs | |
| sqrtf | 0.5 | 0.5 | all | 169 |
| expf | 1 | 0.537 | all | 58 |
| exp2f | 1 | 0.526 | all | 73 |
| exp10f | 1 | 0.531 | all | 97 |
| expm1f | 1.5 | 0.822 | all | 89 |
| logf | 1 | 0.511 | all | 77 |
| log2f | 1 | 0.511 | all | 86 |
| log10f | 1 | 0.512 | all | 86 |
| log1pf | 1.5 | 0.531 | all | 165 |
| sinf | 1 | 0.796 | all | 88 |
| cosf | 1 | 0.794 | all | 89 |
| sincosf | 1 | as sinf, cosf | 1/257 | 121 |
| tanf | 2 | 1.056 | all | 265 |
| sinpif, cospif (C23) | 1 | 0.769, 0.785 | all | 172, 159 |
| atanf | 2 | 1.020 | all | 171 |
| asinf | 2 | 0.756 | all | 101 |
| acosf | 2 | 0.733 | all | 93 |
| atan2f | 2 | 1.44 | pairs | 260 |
| sinhf | 2 | 1.600 | all | 168 |
| coshf | 2 | 1.031 | all | 179 |
| tanhf | 2 | 1.485 | all | 169 |
| powf | 1 | 0.523 | pairs | 359 |
| hypotf | 1 | 0.500 | pairs | 184 |
| cbrtf | 1 | 0.500 | all | 162 |

Monotonicity (exp, log, atan, tanh, sinh, asin, cbrt families) and odd/even symmetry hold
exactly on every input swept. Arguments of sinf/cosf/tanf with |x| >= 256 take the integer
Payne-Hanek path (64-bit products), about 2x the cycles above.

### Fast tier `<sharc_math.h>`

`static inline`, branch-free in source (the compiler still turns some selects into branches
until it if-converts them), and bit-identical on the host and the SHARC (no RECIPS/RSQRTS:
reciprocals are a bit seed plus three Newton steps). Errors over dense grids of each domain; the
fast tier is monotone up to 2^-21 absolute.

| function | domain | error | cycles/sample |
|---|---|---|---|
| exp2f_fast | x clamped to [-126, 127] | rel 1.9e-7 | 11 |
| log2f_fast | x > 0 finite | abs 1.2e-7 near 1, half an ulp of the result plus 1e-7 elsewhere (<= 3.9e-6 at 2^+-126) | 14 |
| sin2pif_fast | \|ph\| < 2^22 turns | abs 2.1e-7 | 12 |
| cos2pif_fast | \|ph\| < 2^21 turns | abs 4e-7 | 12 |
| tanhf_fast | any finite | abs 2.4e-7, odd, \|y\| <= 1 | 79 (the loop is not pipelined: about 30 float constants each cost an instruction) |
| softclipf_fast | any finite | rel 3e-7 against x(27+x^2)/(27+9x^2) on [-3, 3] | 13 |
| recipf_fast | 2^-125 <= \|d\| <= 2^125 | rel 1.5e-7 | 9 |
| rsqrtf_fast | 2^-125 <= x | rel 1.5e-7 | 10 |
| db_to_gainf, gain_to_dbf, mtof_fast | via exp2f_fast / log2f_fast | rel 1e-6 | 24 (mtof) |


## 40-bit `double`: exact functions and inverse trigonometry

The functions `<math.h>` names for `double` under `-fdouble=40` are `__sharc_<name>40` (above),
written in C on the 40-bit type `__f40` (`libm/f40_*.c`, listed in `libsharc_rt::LIBM_F40`, with
the helpers of `f40_core.h`). The driver compiles them, with libm's options, only for a link
that leaves a `___sharc_<name>40` symbol undefined, so other programs build as before. Their
host model is that C compiled by sharc-cc and run in its IR interpreter (40-bit arithmetic
`sir::arith`, `FMode::EXT`); the simulator gives the same bits for both processors
(tests/libm40b.rs `simulator_equals_host`, `simulator_equals_host_sharc_plus`).

Errors are against exact references: binary64 for the exact functions (it holds every 40-bit
value), a 192-bit big-integer reference for the others (tests/libm40ref). "edges" = every biased
exponent with boundary fractions, both signs, integers and halves with their neighbours, plus
4*10^4 random arguments (2*10^4 for the exponent functions); "pairs" = specials against each
other, every exponent against near and far ones, and 6*10^4 random pairs; "10^6" = 10^6
arguments sampled over every reduction branch (`SHARC_LIBM40_SAMPLES`).

Cycles per call are simulated, with the call and its loop (35 and 45 cycles for `fabs`, one
instruction), on 128 arguments uniform in [-100, 100] (atan [-4, 4], asin and acos [-1, 1]), the
second ones in [-10, 10]; `fmod` and its kin take longer the further the exponents are apart (one
step per quotient bit). `atan` and `atan2` spend about 350 of theirs (2146x) in one correctly
rounded division, `__sharc_fdiv40` (docs/perf.md). `simulator_equals_host` prints them.

Specials (C11 F.10 where the format has them): a subnormal encoding reads as a zero of its
sign; a result whose exact value is below 2^-126 is a zero of that value's sign; zeros keep
their sign (`floor(-0.5)` is -1, `ceil(-0.5)` -0, `modf(-3, &i)` -0, `atan(-0)` -0,
`atan2(+-0, -0)` +-pi, `atan2(+-0, +0)` +-0); infinities: `atan(+-inf)` = +-pi/2,
`atan2(+-inf, +-inf)` = +-pi/4 or +-3pi/4, `fmod(inf, y)`, `fmod(x, 0)`, `remainder` likewise
and `asin`/`acos` of |x| > 1 give NaN, `fmod(x, inf)` = x, `logb(0)` = -inf, `ilogb(0)` and
`ilogb(NaN)` = `INT_MIN`. A NaN argument gives a NaN (the rounding functions, `frexp` and
`copysign` return it as it is; `fmin`/`fmax` return the other argument). `lrint`/`lround`
saturate to the 32-bit `long` range, NaN gives `LONG_MAX`; `remquo` stores the low 31 bits of
the quotient with its sign.

<!-- libm40b rows -->
| function | method | bound (ulp) | measured max (ulp) | over | cycles/call 2146x | 2156x | provenance |
|---|---|---|---|---|---|---|---|
| trunc, floor, ceil, round, rint, nearbyint, lrint, lround, modf | \|x\| + 2^31 - 2^31 rounds to an integer (32-bit significand), then a step of one | 0 | 0 | edges | 71, 80, 80, 75, 65, 64, 97, 107, 121 | 79, 100, 100, 84, 73, 72, 120, 131, 142 | f40_round.c |
| frexp, ldexp, scalbn, scalbln, logb, ilogb | exponent bits; multiplications by powers of two | 0 | 0 | edges | 59, 70, 70, 70, 47, 56 | 59, 83, 83, 83, 47, 65 | f40_fexp.c |
| fabs, copysign, fmin, fmax, nextafter | sign bit, compares, encoding step | 0 | 0 | pairs | 35, 55, 66, 66, 134 | 45, 55, 98, 98, 159 | f40_minmax.c |
| fdim | one subtraction | 0.5 | 0.5 | pairs | 60 | 84 | f40_minmax.c |
| fmod, remainder, remquo | long division of the 32-bit significands, quotient rounded to even | 0 | 0 | pairs | 250, 269, 274 | 252, 270, 280 | f40_fmod.c |
| atan | \|x\| <= 33/128: x + x^3 P(x^2), P degree 5; else table atan(j/64) (hi+lo) plus Taylor on \|t\| <= 1/128, t from one division with an exact numerator (pi/2 - for \|x\| > 1) | 1 | 0.547 | 10^6 | 503 | 602 | f40_atan.c; P: Remez, tests/libm40b.rs |
| atan2 | as atan on the ratio scaled to [0, 1]; below 33/128 the quotient as a pair (exact residual) | 1 | 0.584 | 10^6 | 788 | 960 | f40_atan.c |
| asin | \|x\| <= 1/2: x + x^3 Q(x^2), Q degree 8; else pi/2 - 2 asin(s), s = sqrt((1-\|x\|)/2) as 16 + 32 bits | 1 | 0.663 | 10^6 | 208 | 287 | f40_atan.c; Q: Remez |
| acos | pi/2 - asin x, 2 asin s or pi - 2 asin s, as pairs | 1 | 0.643 | 10^6 | 184 | 256 | f40_atan.c |
<!-- end libm40b rows -->

Provenance of the atan/asin constants: pi/2, pi and atan(j/64) are the exact values (Machin's
formula and the series, on 192-bit big integers) rounded to a pair of 40-bit values; P and Q are
Remez fits of (f(x) - x)/x^3 in z = x^2, error weighted by z (the error relative to the result),
on 192-bit arithmetic, with each coefficient rounded to the format in turn and the rest
refitted; the Taylor coefficients -1/3 and 1/5 are rounded. `generated_block` in
tests/libm40b.rs writes all of them and the C carries its output between `@generated` markers
(`cargo test -p sharc-cc --test libm40b coefficients_reproduce -- --ignored` checks it).

## Tests

- `tests/libm_host.rs`: the float model check (sir::arith, which the simulator follows, equals x86
  SSE with FTZ|DAZ on 10^6 operands around every boundary), then every function against glibc's
  binary64 functions: unary functions over every 257th encoding (all 2^32 with
  `SHARC_LIBM_EXHAUSTIVE=1`), binary functions over 10^6 structured random pairs (10^8
  exhaustive), with class (NaN, infinity, sign), signed-zero, monotonicity and symmetry checks.
  The harness (tests/libmhost/harness.c) builds the libm C with the system `cc`
  (`-O2 -ffp-contract=off -fno-builtin -msse2 -mfpmath=sse`, MXCSR FTZ|DAZ in every thread):
  only float `+ - * /`, integer operations and bit casts, so the host computes the SHARC's bits.
- `tests/libm_sim.rs`: each function compiled by sharc-cc and run in the simulator gives the
  host build's bits on inputs from every class, and its cycles per call stay within budget.
- `tests/libm_link.rs`: lazy linking.
- `tests/libm40b.rs`: the 40-bit exact functions and inverse trigonometry against exact
  references, and their bits and cycles in the simulator on both processors.
- Coefficients: `scripts/libm/gen_tables.py` (tables and split constants, standard library
  only) and `scripts/libm/fit.py` (fast-tier minimax fits, numpy).

## Builtins

`__builtin_copysignf(x, y)` (COPYSIGN, PGR 11-45; a NaN argument gives NaN),
`__builtin_scalbnf(x, n)` (SCALB, PGR 11-34) and `__builtin_fdiv_fast(n, d)` (RECIPS and two
Newton steps, PGR 11-41, in every build mode; at most 4 ulp, the bits depend on the RECIPS
table) are single instructions or a short sequence. libm uses SCALB for its power-of-two
scaling on the SHARC (`libm_scale` in libm.h; the host build multiplies twice, same bits).
