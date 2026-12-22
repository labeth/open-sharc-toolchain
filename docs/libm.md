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
- `asinhf`, `acoshf` and `atanhf` (libm `invhyp.c`): the logarithm of an argument kept as a
  float pair (x + sqrt(x^2 +- 1) from Dekker's product, a two-sum and a square root with its
  exact residual; (1 + x)/(1 - x) as the rounded quotient with its exact residual), so only
  the last addition rounds; polynomials where the logarithm would cancel (|x| < 1/4, and
  `acoshf` below 5/4 as sqrt(2t)(1 + t Q(t)), t = x - 1). `asinhf` and `atanhf` return a zero,
  a subnormal encoding and any |x| < 2^-12 as it is; `acoshf(1)` is +0, below 1 NaN;
  `atanhf(+-1)` is +-infinity, beyond NaN.
- Error bounds are in ulps of the exact result read as a real number (no rounding of the
  reference): an error of 0.5 means correctly rounded.
- In the default mode `double` is `float`, and the double names (`sin`, `exp`, ...) are
  object-like macros for the float functions. With `-fdouble64` only the float functions exist;
  a double call fails to link with the function named.
- With `-fdouble=40` `double` is the 40-bit format and the double names are object-like macros
  for `__sharc_<name>40` (`sin` is `__sharc_sin40`, declared with `double`, that is `__f40`,
  parameters), which the library provides (the two sections on 40-bit functions below). Calls of
  `fabs` and `sqrt` are inline
  (`__builtin_fabsf40`, `__builtin_sqrtf40`: the correctly rounded `__sharc_fsqrt40`). The float functions work in every model; the library
  uses no `double` in its interface, so it links with any `-fdouble`.
- The `long double` names (`sinl`, `expl`, ...) follow `long double`'s format: the float
  functions at 32 bits, the 40-bit functions at 40 bits (`-fdouble=40` or `-flong-double=40`),
  and at 64 bits (`-fdouble=64`) the plain names, declared and not provided (a call fails to
  link with the function named). At 40 bits `modfl` and `sincosl` are inline functions over
  the mapped ones, since they store through pointers to `long double`.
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
| asinhf | 1 | 0.529 | all | 275 |
| acoshf | 1 | 0.548 | all | 273 |
| atanhf | 1 | 0.556 | all | 245 |
| powf | 1 | 0.523 | pairs | 359 |
| hypotf | 1 | 0.500 | pairs | 184 |
| cbrtf | 1 | 0.500 | all | 162 |

Monotonicity (exp, log, atan, tanh, sinh, asin, cbrt families, asinhf, acoshf, atanhf) and odd/even symmetry hold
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


## The 40-bit functions (`-fdouble=40`)

The 40-bit format has 32 significant bits and no subnormals; one ulp of a result in
[2^e, 2^(e+1)) is 2^(e-31). The functions are C over `__f40` in
`crates/libsharc-rt/src/libm/f40_*.c` (helpers in `f40_core.h`), compiled with libm's fixed
options whatever the program's, and only for a link that leaves one of them undefined
(`driver::libm_f40_objects`), so programs that do not use them build as before. They use 40-bit
`+ - *` (one rounding to nearest even each, RND32 clear; the SHARC has no fused
multiply-add), the correctly rounded `/` and square root, and integer operations. Where one
40-bit number is not enough they carry pairs: Fast2Sum, TwoSum and Dekker's product on 16-bit
halves (T. J. Dekker, Numerische Mathematik 18, 1971), exact in this format.

Errors are in ulps of the exact result, measured on the host (tests/libm40_host.rs): "random"
= 3·10^6 structured random arguments (pairs for the binary functions) with the exponents of the
function's domain, plus every 1 000 003rd of the 2^40 encodings, the ends of every binade, the
neighbourhoods of the constants the code branches on and, for the trigonometric functions,
the arguments next to every multiple of pi/2 below 2^17 and the three arguments of each
exponent closest to a multiple. The reference is the x87 long double function (64 bits) and
MPFR at 192 bits for every new maximum and one argument in 256 (the two agree to 5·10^-10 ulp).
Cycles per call in the simulator on 128 typical arguments, on the adsp-2146x and the
adsp-2156x, the call through a function pointer, the return and the loop that loads the
argument and stores the result included (the C as sharc-cc compiles it; tests/libm40_sim.rs
prints them).

| function | bound (ulp) | measured max (ulp) | over | cycles/call (2146x / 2156x) | method |
|---|---|---|---|---|---|
| exp | 1 | 0.531 | random | 147 / 164 | Tang's table method: x = (32m + j) ln2/32 + r, 2^(j/32) as hi + lo (32 entries), degree-5 minimax polynomial; Cody-Waite reduction in two parts |
| exp2 | 1 | 0.527 | random | 143 / 157 | the same table; the reduction is exact; exp2(n) is exact |
| exp10 | 1 | 0.532 | random | 150 / 165 | the same table, reduction by log10(2)/32 in two parts; exact for 10^0 .. 10^9 |
| expm1 | 1 | 0.576 | random | 162 / 177 | \|x\| < 1/4: x + x^2/2 + x^3 Q(x) with x^2 exact; else 2^m T - 1 as an exact sum plus the small terms |
| log | 1 | 0.500 | random | 299 / 332 | 64 cells with 8-bit reciprocals 1/c: z = m/c - 1 exact (as a pair), log1p(z) = z - z^2/2 + z^3 P(z) with z^2 exact; ln 2 and ln c as hi (2^-24 grid) + lo; ln x as a pair good to 2^-45 |
| log2, log10 | 1 | 0.500, 0.500 | random | 357 / 389, 357 / 389 | the pair of log times 1/ln 2 or 1/ln 10 as pairs; exact for powers of 2 and of 10 |
| log1p | 1 | 0.500 | random | 347 / 376 | 1 + x = u + c exactly (TwoSum), then log's kernel on u with c carried; -1/128 <= x < 1/64 directly |
| sin, cos | 1 | 0.739, 0.744 | random | 305 / 346, 278 / 316 | \|x\| < 1600: Cody-Waite with pi/2 in four parts (98 bits), the reduced argument a pair; larger: Payne-Hanek in integers (128-bit window of 2/pi); minimax kernels on [-pi/4, pi/4], cos with x^2 exact |
| sincos | 1 | as sin, cos | random | 431 / 486 | one reduction, both kernels |
| tan | 1 | 0.866 | random | 697 / 814 | sin/cos or -cos/sin of the kernels' pairs: one division, its exact residual times a float reciprocal |
| pow | 1 | 0.531 | pairs | 631 / 686 | e^(y ln\|x\|): the pair of log, y times it exact (Dekker), the exponential of the pair; exact results (2^n, 10^n, n^3) are exact |
| cbrt | 1 | 0.526 | random | 240 / 258 | seed of x^(-1/3) and one Newton step without division, y0 cut to 16 bits so y0^3 is exact, then y0 + y0 rho (1/3 + 2 rho/9) |
| hypot | 1 | 0.500 | pairs | 642 / 888 | scaled x^2 + y^2 as an exact pair, its correctly rounded square root and one correction |
| sqrt | 0.5 | 0.500 | random | 112 / 132 | `__sharc_fsqrt40`, correctly rounded (a call of `sqrt` is inline and calls it directly, 78 / 93 cycles; this is the function `&sqrt` names) |
| sinpi, cospi (C23) | 1 | 0.727, 0.721 | random | 320 / 364, 289 / 331 | x = n/2 + r with r exact, pi r as a pair (Dekker), the kernels of sin and cos; exact at the multiples of 1/2 |
| sinh | 1 | 0.551 | random | 391 / 470 | e^a/2 and e^-a/2 from exp's table as an exact part and a correction each: (A - B) + (a - b), the leading difference exact; \|x\| < 1/4: x + x^3 S(x^2); from 12.5 on e^a/2 |
| cosh | 1 | 0.533 | random | 368 / 454 | the same halves: (A + B) + (a + b) |
| tanh | 1 | 0.578 | random | 649 / 795 | the quotient of the two pairs: one division, its exact residual times a float reciprocal; \|x\| < 1/4: x + x^3 T(x^2); from 12.5 on +-1 |
| asinh | 1 | 0.502 | random | 774 / 953 | ln(x + sqrt(x^2 + 1)) with log's kernel on a pair: x^2 + 1 exact, the square root corrected by (h - r^2)/(2r); from 2^20 on ln(2x) |
| acosh | 1 | 0.500 | random | 773 / 957 | ln(x + sqrt(x^2 - 1)) likewise; near 1 the kernel keeps the relative accuracy of ln w around w = 1 |
| atanh | 1 | 0.501 | random | 704 / 867 | ln((1 + x)/(1 - x))/2: the quotient with its exact residual as a pair, then log's kernel |

Special values follow C11 Annex F as far as the format allows:

- NaN arguments give NaN (all ones, as every SHARC float operation gives), except
  `pow(x, 0)` = `pow(1, y)` = 1 and `hypot(inf, NaN)` = infinity.
- Overflow gives infinity of the right sign. There are no subnormals: an argument with a
  subnormal encoding reads as zero (`log` of it is -infinity), and a result whose exact value
  lies below 2^-126 is zero or 2^-126 of the right sign (`exp(-88)`, `pow(2, -127)`,
  `exp2(-126.5)`); `cbrt` and `hypot` neither overflow nor flush in between.
- Zeros keep their sign where C says so: `sin`, `tan`, `expm1`, `log1p`, `cbrt`, `sqrt`,
  `sinpi`, `sinh`, `tanh`, `asinh` and `atanh` of -0 are -0; `exp(-inf)` is +0; `log(0)` and `log1p(-1)` are -infinity; `log` of a negative
  number, `log1p` below -1, `sqrt` of a negative number and the trigonometric functions of an
  infinity are NaN.
- `pow` follows F.10.4.4: a negative base with an odd integer exponent gives a negative
  result, with another integer a positive one, with a fraction NaN; the zero and infinity cases
  by the sign and parity of y.
- `sinpi` of an integer is a zero with the argument's sign and `cospi` of it +-1 exactly;
  `cospi(n + 1/2)` is +0 and `sinpi(n + 1/2)` +-1. `sinh` and `cosh` overflow to infinity above
  89.416 (e^x itself overflows at 88.72; the halves are scaled after the sum); `tanh` of an
  infinity is +-1. `acosh` below 1 and `atanh` beyond +-1 are NaN, `acosh(1)` is +0 and
  `atanh(+-1)` +-infinity.
- No errno and no exception flags, as for the float functions.

`sin`, `cos`, `tan`, `cbrt`, `sinpi`, `cospi` and the hyperbolic functions and their inverses
are exactly odd or even, and the monotone functions (the exp and log families, `cbrt`, `sqrt`,
`sinh`, `tanh`, `asinh`, `acosh`, `atanh`) are monotone on every run of neighbouring encodings the
tests sweep (24 runs of 2^14 per function).

Coefficient provenance: every table and polynomial is printed by `scripts/libm/gen_f40.py`
(standard library only; each source names the argument). Values are computed with `decimal`
at 80 digits and rounded once to 32 bits. The polynomials are minimax fits by the Remez
exchange algorithm on a 1200-point grid, with the coefficients rounded one at a time from the
lowest degree and the rest fitted again, so the error printed beside each (2^-41 to 2^-51,
relative or absolute as the kernel needs) is that of the rounded polynomial. `gen_f40.py
trigworst` finds, by continued fractions, the arguments of each exponent closest to a multiple
of pi/2 (the closest of all, 0xead22c36·2^96, is 2^-39.63 of a quarter turn away), which sizes
the reduction and is a test set.

Which source provides each function `<math.h>` maps under `-fdouble=40`
(tests/libm40_sim.rs `every_mapped_function_is_provided` checks the list against the header):

| functions | source |
|---|---|
| exp, exp2, exp10, expm1 | `f40_exp.c` |
| log, log2, log10, log1p | `f40_log.c` |
| sin, cos, tan, sincos, sinpi, cospi | `f40_trig.c` |
| pow | `f40_pow.c` |
| sqrt, cbrt, hypot | `f40_root.c` |
| sinh, cosh, tanh | `f40_hyp.c` |
| asinh, acosh, atanh | `f40_invhyp.c` |
| trunc, floor, ceil, round, rint, nearbyint, lrint, lround, modf | `f40_round.c` |
| frexp, ldexp, scalbn, scalbln, logb, ilogb | `f40_fexp.c` |
| fabs, copysign, fmin, fmax, fdim, nextafter | `f40_minmax.c` |
| fmod, remainder, remquo | `f40_fmod.c` |
| atan, atan2, asin, acos | `f40_atan.c` |

`asinh`, `acosh` and `atanh` under a 32-bit `double` are the float functions `asinhf`, `acoshf`
and `atanhf` (above).

The release gate for the unary functions is the ignored test `exhaustive_sweep` of
tests/libm40_host.rs: all 2^40 encodings of a function against the reference
(`SHARC_LIBM40_ONLY=exp SHARC_LIBM40_STEP=1 SHARC_LIBM40_PART=i/n cargo test -p sharc-cc
--test libm40_host exhaustive_sweep -- --ignored --nocapture`, one part per core; about
5 core-days per function). It has not been run in full.

## The 40-bit functions: exact functions and inverse trigonometry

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
step per quotient bit). `atan` and `atan2` spend about 95 of theirs (2146x) in one correctly
rounded division, `__sharc_fdiv40` ("Division and square root of the 40-bit format" below).
`simulator_equals_host` prints them.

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
| trunc, floor, ceil, round, rint, nearbyint, lrint, lround, modf | \|x\| + 2^31 - 2^31 rounds to an integer (32-bit significand), then a step of one | 0 | 0 | edges | 68, 68, 68, 70, 64, 62, 76, 83, 104 | 76, 81, 81, 78, 70, 69, 83, 89, 109 | f40_round.c |
| frexp, ldexp, scalbn, scalbln, logb, ilogb | exponent bits; multiplications by powers of two | 0 | 0 | edges | 59, 69, 69, 69, 47, 56 | 59, 83, 83, 83, 47, 65 | f40_fexp.c |
| fabs, copysign, fmin, fmax, nextafter | sign bit, compares, encoding step | 0 | 0 | pairs | 35, 55, 51, 51, 118 | 45, 55, 56, 56, 118 | f40_minmax.c |
| fdim | one subtraction | 0.5 | 0.5 | pairs | 50 | 56 | f40_minmax.c |
| fmod, remainder, remquo | long division of the 32-bit significands, quotient rounded to even | 0 | 0 | pairs | 250, 269, 274 | 252, 270, 280 | f40_fmod.c |
| atan | \|x\| <= 33/128: x + x^3 P(x^2), P degree 5; else table atan(j/64) (hi+lo) plus Taylor on \|t\| <= 1/128, t from one division with an exact numerator (pi/2 - for \|x\| > 1) | 1 | 0.547 | 10^6 | 237 | 289 | f40_atan.c; P: Remez, tests/libm40b.rs |
| atan2 | as atan on the ratio scaled to [0, 1]; below 33/128 the quotient as a pair (exact residual) | 1 | 0.584 | 10^6 | 458 | 538 | f40_atan.c |
| asin | \|x\| <= 1/2: x + x^3 Q(x^2), Q degree 8; else pi/2 - 2 asin(s), s = sqrt((1-\|x\|)/2) as 16 + 32 bits | 1 | 0.663 | 10^6 | 165 | 205 | f40_atan.c; Q: Remez |
| acos | pi/2 - asin x, 2 asin s or pi - 2 asin s, as pairs | 1 | 0.643 | 10^6 | 152 | 197 | f40_atan.c |
<!-- end libm40b rows -->

Provenance of the atan/asin constants: pi/2, pi and atan(j/64) are the exact values (Machin's
formula and the series, on 192-bit big integers) rounded to a pair of 40-bit values; P and Q are
Remez fits of (f(x) - x)/x^3 in z = x^2, error weighted by z (the error relative to the result),
on 192-bit arithmetic, with each coefficient rounded to the format in turn and the rest
refitted; the Taylor coefficients -1/3 and 1/5 are rounded. `generated_block` in
tests/libm40b.rs writes all of them and the C carries its output between `@generated` markers
(`cargo test -p sharc-cc --test libm40b coefficients_reproduce -- --ignored` checks it).

## Division and square root of the 40-bit format

`a / b` and `sqrt` on the 40-bit type are the run-time routines `__sharc_fdiv40` and
`__sharc_fsqrt40` (libsharc-rt `rt.c`), correctly rounded: the result is the exact quotient or
root rounded to nearest, 0.5 ulp, for every operand. Both are straight-line assembly, the same
on the two processors, about 95 and 78 cycles a call on the adsp-2146x and 103 and 93 on the adsp-2156x, call and
return included (before:
C with 64-bit integers and a digit loop, about 350 and 450, and 1000 for a square root whose
digits do not end early). Zeros, infinities, NaNs and subnormal encodings (read as zeros) leave
on the first comparison for a C function each (`_sharc_fdiv40_special`,
`_sharc_fsqrt40_special`).

The method is the one of P. Markstein ("Computation of elementary functions on the IBM RISC
System/6000 processor", IBM J. Res. Dev. 34(1), 1990; "IA-64 and Elementary Functions", 2000)
and of M. Cornea, J. Harrison and P. T. P. Tang ("Scientific Computing on Itanium-based
Systems", 2002): a floating-point iteration gives an estimate whose error is known to be
below one unit of the result, and an exact test on integers then decides the last bit (for the
square root this is Tuckerman's test: q is the rounded root iff q (q - 1) < N <= q (q + 1)).
Those designs get the exact remainder from a fused multiply-add. The SHARC has none, but it
has a 32 x 32 -> 64 bit integer multiplier, and a float here carries 24 bits (the ABI's
rounding mode, RND32), so the 32-bit result is built from two digits: a 24-bit estimate and a
correction from its exact remainder, which is small enough to be computed modulo 2^32.

Notation: u = 2^-24 (one rounding of a 24-bit float operation is at most u/2 relative); ma, mb,
m are the 32-bit significands (bit 31 set); Q is the exact result scaled to [2^31, 2^32).

Division. n = ma 2^32 when ma < mb, else ma 2^31, so Q = n / mb is in (2^31, 2^32); the result
exponent follows from the operands' and that case. A and B are the upper 24 bits of the
significands as floats (A in [1, 2), or [2, 4) when ma < mb, B in [1, 2)).

1. r0 = RECIPS(B), |r0 B - 1| <= 2^-8; r1 = r0 (2 - B r0), |r1 B - 1| <= 2^-16 + 3u;
   c = 2 - B r1, q^ = (A r1) c, r2 = r1 c. Then q^ = (A/B)(1 - e^2) up to four roundings,
   e = 1 - B r1: |q^ B/A - 1| <= 4.03 u.
2. G = FIX(q^ 2^23), an integer below 2^24. With the bits the 24-bit operands leave out
   (A/B differs from n/(mb 2^8) by less than 2^-23 relative), |Q - 2^8 G| <= 1690.
3. X = n / 2^16 - G mb / 2^8: both terms are integers after dropping the low 8 bits of the
   64-bit product G mb (an error below 1), and |X| < 2^26.8, so the low 32 bits of each side
   give X exactly as a signed word. X = (Q - 2^8 G) mb / 2^16.
4. j = FIX(FLOAT(X) r2 2^-14) = round(2 (Q - 2^8 G)) with an error of at most 1/2 from the
   rounding and 0.01 from r2, FLOAT and the dropped bits; q = 2^8 G + (j >> 1), with the
   arithmetic shift rounding down. Hence Q - q is in (-0.26, 0.76).
5. The rounded result is q + 1 when Q > q + 1/2, that is when q mb + mb/2 < n, else q. The
   two sides are compared exactly: mb/2 is truncated (when mb is odd the two sides differ by a
   half-integer, so the truncation does not change the order), and their difference is below
   2^33 even when both are doubled (n = ma 2^31), so the sign of the difference of the high
   words modulo 2^32 decides, after the low words' carry. There is no tie: (2 q + 1) mb = 2 n would need 2^32 to divide mb.

Q < 2^32 - 1/2 always (the largest quotient is (2^32 - 1)/(2^31) 2^31 and the one below 2^32
is (2^32 - 2)/(2^32 - 1) 2^32 = 2^32 - 1 - 2^-32), so the significand never carries into the
exponent after rounding. A result exponent outside the format ends in a zero or an infinity of
the result's sign.

Square root. N = m 2^31 when the biased exponent is odd, else m 2^32, so Q = sqrt(N) is in
[2^31, 2^32) and the result's exponent is half the operand's. F is the upper 24 bits of m as
a float with the exponent 44 or 45 by the same parity: sqrt(F) = sqrt(N)/2^9 up to the bits
left out.

1. y0 = RSQRTS(F), |y0 sqrt(F) - 1| <= 2^-4; two steps y <- (y/2)(3 - F y^2) leave an error
   below 0.006, then below 5.5 10^-5; a third is folded into the estimate: t = F y,
   v = 3 - t y, g = t v, y3 = y v. g = 2 sqrt(F) (1 - 3 e^2/4 ...) up to four roundings:
   |g / (2 sqrt F) - 1| <= 4.1 u, and y3 = 2/sqrt(F) to the same accuracy.
2. G = FIX(g) = sqrt(N)/2^8 rounded, below 2^24: |Q - 2^8 G| <= 1434 (5.6 units of G: 4.1
   from g, 1/2 from FIX, 1 from the bits of m that F leaves out).
3. X = N/2^16 - G^2, an integer, |X| < 2^27.5: computed modulo 2^32 from the low word of
   G^2. X = (Q - 2^8 G)(Q + 2^8 G)/2^16.
4. j = FIX(FLOAT(X) y3 2^6) = round(2 (Q - 2^8 G)) with an error of at most 1/2 from the
   rounding and 0.01 from y3, FLOAT and the second-order term (Q - 2^8 G)^2 / (2 Q);
   q = 2^8 G + (j >> 1): Q - q is in (-0.26, 0.76).
5. The rounded result is q + 1 when Q > q + 1/2, that is when q^2 + q < N (integers: N is
   never (q + 1/2)^2), else q; compared as in the division. The largest root is below
   2^32 - 1/2, so the significand never carries.

The seed tables of RECIPS and RSQRTS are not published (docs/open-questions.md, item 12). The
bounds above use only their documented accuracy, and the test needs less than they give: step
5 is right whenever Q - q is in (-1/2, 3/2), and step 3 whenever |X| < 2^31. The sequences
are still exact on the test's operands with seeds of relative error 2^-5 (reciprocal;
documented 2^-8) and 2^-3 (reciprocal square root; documented 2^-4).

Tests (sharc-cc `tests/f40_exact.rs`): the instruction sequences written in `sir::arith`, the
arithmetic the simulator runs, against integer references: 2 000 000 random and structured
operands each, quotients as close to a rounding midpoint as they can be ((2 q + 1) mb = 2 n +- 1,
+- 3, found by a modular inverse), square-root operands on both sides of the midpoints of
roots with long runs of zeros or ones, exact squares and their neighbours, and both exponent
parities; then every seed a table of the documented accuracy could hold (both ends of each
interval's window and six between, on the interval's ends and inside; also 2^-5 and 2^-3),
with the bounds of steps 2 and 4 checked on every case. The routines themselves run in the
simulator on both processors against the same references: specials against each other, the
smallest and largest exponents (results that flush, overflow, and the last normal ones), hard
cases and random operands. `f40_c`, the 40-bit libm tests and `double40` compare programs that
divide and take roots with the interpreter bit for bit.

## Tests

- `tests/libm40_host.rs`, `tests/libm40_sim.rs`: the 40-bit functions (section above). The
  library's C is built on the host as C++ over `tests/libm40host/f40host.hpp`, a 40-bit type
  whose operations are `sir::arith`'s `FMode::EXT` in integers; the tests check that model
  against `sir::arith` on 2·10^6 operations, `sir::arith` against the simulator on the
  operations sharc-cc compiles, every function against the reference, and every function in
  the simulator (`-fdouble=40`, on the adsp-2146x and the adsp-2156x) against the host build
  bit for bit: one program per processor holds every function behind a table, and the test
  writes the function's index and 512 arguments at a time into the loaded image, so the
  library is compiled and linked once. One C program of `double` maths is more accurate built
  with `-fdouble=40` than with `-fdouble=32`, the `long double` names give their format's
  bits, and every function `<math.h>` maps has a definition. The host build
  needs a C++ compiler (`CXX`, default `c++`); MPFR is used when it links.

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
  only), `scripts/libm/fit.py` (fast-tier minimax fits, numpy) and `scripts/libm/gen_f40.py`
  (the 40-bit functions).

## Builtins

`__builtin_copysignf(x, y)` (COPYSIGN, PGR 11-45; a NaN argument gives NaN),
`__builtin_scalbnf(x, n)` (SCALB, PGR 11-34) and `__builtin_fdiv_fast(n, d)` (RECIPS and two
Newton steps, PGR 11-41, in every build mode; at most 4 ulp, the bits depend on the RECIPS
table) are single instructions or a short sequence. libm uses SCALB for its power-of-two
scaling on the SHARC (`libm_scale` in libm.h; the host build multiplies twice, same bits).
