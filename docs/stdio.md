# stdio: formatted output and number conversion

`<stdio.h>` and `<stdlib.h>` (cfront built-in headers) declare a small, freestanding part of the
C library in libsharc-rt (`crates/libsharc-rt/src/libc/*.c`, MIT). It is meant for a
bare-metal DSP: there are no `FILE` streams and no input. Output goes into a buffer or through a
one-character hook that the program defines. Each source file is a lazy link member, like libm
(ADR-TC-LIBM-LAZY), so a program links only the functions it calls. `-nostdlib` leaves them out.

## API

| header | functions |
|---|---|
| `<stdio.h>` | `snprintf`, `vsnprintf`, `sprintf`, `vsprintf`, `printf`, `vprintf`, `puts`, `putchar`, `__sharc_putchar` (the hook), `__sharc_ftoa_shortestf`, `__sharc_ftoa_shortest40` |
| `<stdlib.h>` | `strtof`, `strtod`, `strtold` (macro), `atof` (macro), `__sharc_strtof40`, `strtol`, `strtoul`, `atoi`, `atol` |

- **Formatting.**
  - Conversions: `%d %i %u %o %x %X %c %s %p %%` and `%e %E %f %F %g %G %a %A`.
  - Flags `- + space # 0`, field width and precision (also `*`).
  - Length modifiers `hh h l ll j z t L`. `int`, `long` and `size_t` are 32 bits; `ll` and `j` read 64-bit arguments.
  - Not supported: `%n`, wide characters and `%ls`. A conversion the engine does not know is printed as written.
- **Output hook.** `printf`, `vprintf`, `puts` and `putchar` pass each character to
  `int __sharc_putchar(int c)`.
  - The default hook (`putchar_hook.c`) drops the character. It is a member of its own, so a
    program that defines `__sharc_putchar` gets its own: the linker pulls a lazy member only for
    a symbol that no input defines (`sharc_ld::link_lazy`).
  - Example: `int __sharc_putchar(int c) { while (!uart_ready()) {} UART0THR = c; return c; }`.
  - A hook that returns `EOF` (-1) makes `puts` return `EOF`. `printf` returns the number of
    characters either way.
  - The simulator (open-sharc-sim) has no host console or semihosting, so the default does not
    write anywhere. Its UART0 model can be the hook's target.
- **Characters.** `char` is a 32-bit word (`CHAR_BIT` 32). Buffers and strings hold one
  character per word, and `sizeof buf` counts words.
- **Shortest digits.** `__sharc_ftoa_shortestf(buf, n, x)` and `__sharc_ftoa_shortest40(buf, n, x)`
  write the decimal with the fewest significant digits that reads back as `x`. When several
  have that length, they write the nearest of them (ties to even).
  - The output is laid out as `%g` would lay it out with `DECIMAL_DIG` (9 for float, 11 for the
    40-bit format) as the precision, but with only the digits needed: `0.1`, `100`,
    `4294967296` (40-bit), `4.2949673e+09` (float), `1.1754944e-38`, `-0`, `inf`, `nan`.
  - They return the length the text needs, as `snprintf` does.
  - C's `%g` without a precision prints 6 digits, so shortest output is not a printf conversion.
- **Reading.** `strtof`, `strtod` and `__sharc_strtof40` read the C11 7.22.1.3 subject sequence:
  leading white space, a sign, and then a decimal or hexadecimal number with an optional
  exponent, `INF`, `INFINITY`, `NAN` or `NAN(chars)`, in any case.
  - The result is the exact value rounded once to the format, to nearest with ties to even.
  - A value beyond the range gives ±infinity (`HUGE_VAL`).
  - A rounded value below 2^-126 gives ±0. The formats have no subnormals, and the rounding uses
    an unbounded exponent and then flushes, as the hardware's arithmetic does (`sir::arith`).
  - The compiler rounds floating constants the same way (`cfront::fpconst`), so `strtof("x")` and
    the constant `xf` have the same bits (C11 6.4.4.2p7 recommends this). For example,
    `1.1754943e-38` is 0. IEEE's subnormal rounding would give 2^-126 for it.
  - NaN is the SHARC's NaN, all ones.
  - No errno is set.
- **Integers.** `strtol` and `strtoul` take bases 0 and 2 to 36 and saturate at the range ends.

## The `double` model

A floating argument of `printf` is promoted to `double`, so its size depends on `-fdouble`. The
engine reads floating arguments as words: one word holds a float, and two words hold a 40-bit
value (bits 7-0 in the top byte of the first word, then bits 39-8; docs/abi.md, the variadic `__f40` rule). The library has one
set of functions per model, and the header picks one with object-like macros, as `<math.h>`
does for libm:

| model | `printf`, `snprintf`, ... | `%f` argument | `%Lf` argument | `strtod` |
|---|---|---|---|---|
| default (`double` and `long double` are float) | `printf`, ... | 1 word | 1 word | `strtod` (float) |
| `-fdouble=40` | `__sharc_printf40`, ... | 2 words | 2 words | `__sharc_strtod40` |
| `-flong-double=40` (with float `double`) | `__sharc_printf_ld40`, ... | 1 word | 2 words | `strtod` (float) |
| `-fdouble=64`, or `long double` binary64 | `__sharc_printf64`, ... (not provided) | | | `__sharc_strtod64` (not provided) |

- A `-fdouble=64` program that calls `printf` fails to link, with the name `___sharc_printf64`.
  It does not print garbage.
- The library's own interface uses no `double`. The default `strtod` is defined with `float`, and
  the 40-bit functions with `__f40`. So every member links with code of any `-fdouble`
  (docs/abi.md, float ABI tags).
- `float` and `int` arguments need no mapping.

## Integer-only programs

A function that takes any format string has to be able to print a floating value, so `printf` and
its family always link the float formatter. A program that prints no floating values can leave it
out: with `__SHARC_INTEGER_PRINTF__` defined (`-D__SHARC_INTEGER_PRINTF__`, or a `#define` before
the include), `<stdio.h>` maps the six functions to `__sharc_iprintf`, `__sharc_sniprintf`,
`__sharc_siprintf`, `__sharc_viprintf`, `__sharc_vsniprintf` and `__sharc_vsiprintf` (`iprintf.c`).

- They convert `%d %i %u %o %x %X %c %s %p %%` exactly as the full set does. The same engine runs;
  it reaches the float formatter through a function pointer, which is null here.
- At a floating conversion they stop converting, and write the rest of the format as it stands.
  They cannot step over the argument, because its size depends on the caller's `double`.
- One set serves every `-fdouble` model, `-fdouble=64` too.
- The choice belongs to the program, not to the compiler. Replacing the calls that have no floating
  argument (as GCC does for some C libraries) would bypass a program's own `printf`, and
  `vprintf` wrappers would still need the full set.

## Algorithms

- **Exact decimal expansion** (`fpdec.c`).
  - A float or 40-bit value m·2^e (m < 2^32, -157 ≤ e ≤ 104) has at most 39 integer digits
    and 157 fraction digits. It is held exactly in 24 limbs of base 10^9.
  - The value is built by doubling, two bits a step (a limb times 4 plus the carry fits 32 bits),
    or by halving, up to nine bits a step. 10^9 is a multiple of 2^9, so the remainder r of a
    limb shifted right by s carries into the next limb as r·(10^9/2^s), which is exact.
  - Only additions, shifts, compares and one small multiply per limb are used. There is no
    division and no 64-bit arithmetic, which the SHARC does in software.
- **printf** (`fpfmt.c`).
  - `%e`, `%f` and `%g` round the expansion once, at the requested digit, to nearest with ties to
    even. Every printed digit is the exact value's, as glibc prints it.
  - `%g` picks its style from the exponent after that rounding, as C11 asks, and drops trailing
    zeros unless `#` is given.
  - `%a` prints 6 hexadecimal digits of float's fraction, or 8 of the 40-bit format's, without
    trailing zeros. With a precision it rounds to nearest even; a carry gives a leading 2
    (`0x2p+0`), as glibc does.
  - Each conversion is laid out twice: once to count its characters for the field width, and
    once into the output. No buffer is needed, whatever the precision.
- **Reading** (`fpscan.c`).
  - The decimal significand D (its first 128 significant digits) and the exponent E become two
    big integers A and B with A/B = D·10^E.
  - Both are scaled by powers of two until B ≤ A < 2B. Binary long division (compare, subtract,
    shift) then gives the p = 24 or 32 significand bits and the rounding bit, and the remainder
    gives the sticky bit. The result is exact, with 32-bit integer operations and a 32×32→64
    multiply (one instruction on the SHARC).
  - Digits after the 128th only set the sticky bit. That is exact: a tie of either format is an
    odd 25- or 33-bit integer times 2^k with k ≥ -158, so it has at most 122 significant
    digits. No rounding boundary lies strictly between the truncated and the next 128-digit
    number.
  - Inputs from 10^39 up are infinite, and inputs below 10^-40 are zero, before any arithmetic.
    This bounds the integers to 20 limbs (80 words of stack).
  - Hexadecimal input keeps its first 15 significant digits (at least 57 bits) and a sticky bit,
    and is rounded in one step.
  - Nothing goes through binary64. Rounding twice would be wrong near ties (survey, section 4).
- **Shortest** (`shortest.c`). For n = 1, 2, ... significant digits:
  - The exact expansion is rounded to n digits, to nearest even. If that text reads back
    (through the correctly rounded reader) as the value, it is the result.
  - Otherwise the other n-digit neighbour is tried. Near a power of two the rounding interval is
    asymmetric, so the farther neighbour can read back when the nearer one does not.
  - The first n that works gives the shortest result, and among the shortest, the nearest.
  - The method is correct by construction, given a correct reader. It is slower than Ryu or
    Schubfach (up to 22 reads), which is acceptable for a utility.
- **Digits needed.** 9 significant digits round-trip every float, and 11 round-trip every
  40-bit value (`FLT_DECIMAL_DIG`, `DBL_DECIMAL_DIG` with `-fdouble=40`). So `%.8e` or `%.10e`
  prints a value so that it reads back exactly.

## Tests

- `crates/libsharc-rt/tests/conv_host.rs` builds the integer-only members (`LIBC_HOST`) with
  the system `cc` into a request/answer harness (tests/convhost). It checks them against an
  exact reference written apart from the C (tests/convref: digit strings from big integers, and
  reading by exact comparison with the midpoints around a binary64-seeded candidate) and against
  glibc's `snprintf` of the value widened exactly to binary64. It covers both formats:
  - `printf_matches_glibc_and_the_reference`: 32 formats (flags, width, precision, `%e %f %g %a`
    and their upper-case forms) on random encodings, range ends, ties of `%.0f`/`%.1f`/`%.2f`,
    and powers of ten.
  - `reading_is_correctly_rounded`: the exact halfway points between neighbours, the same with
    a difference past the 128th digit (just above and just below), 6- to 13-digit and exact
    decimals of values, random decimal and hexadecimal text, and malformed input (the characters
    read are checked too).
  - `classic_hard_cases`: fixed expected encodings (ties at 1 + 2^-24 and 1 + 2^-32, `7.038531e-26`,
    the overflow tie at 2^128 - 2^103 and 2^128 - 2^95, the flush boundary below 2^-126, NaN).
  - `shortest_and_full_precision_round_trip`: shortest digits equal to the reference's, and
    both they and `%.8e`/`%.10e` read back to the same bits.
  - `integers_match_glibc`: the integer conversions with flags, width and precision, through the
    full and the integer-only functions.
  - `integer_only_functions_stop_at_a_floating_conversion`.
  - `SHARC_CONV_CASES=n` sets the number of random values per check (default 8000).
- `crates/sharc-cc/tests/conv40_sim.rs` compiles one program for the ADSP-2146x and the
  ADSP-2156x, with `-fdouble=32`, `-fdouble=40` and `-flong-double=40`. It runs `snprintf` (a
  `double` argument in the model's format), the shortest digits, `strtof`, `strtod` and
  `__sharc_strtof40` on sampled values and hard strings, and `printf`/`puts` into the program's
  own `__sharc_putchar`. Every result must equal the reference's. A second program checks the
  integer-only functions, and that no part of the float formatter is linked with them.

## Cost

The words each function adds to a linked program (`sharc-cc -O2`; `sharc-size` of a program with
one call, less the same program without the call). An instruction takes 48 bits; constants and
initialised data (`.data` and `.rodata`) take 32-bit words.

| the program calls | ADSP-2146x code | data | ADSP-2156x code | data |
|---|---|---|---|---|
| `snprintf`, any format (`%d` or `%f`) | 2692 | 116 | 2851 | 152 |
| `snprintf` with `__SHARC_INTEGER_PRINTF__` | 1262 | 55 | 1315 | 91 |
| `strtof`, or `strtod` with a float `double` | 1438 | 40 | 1534 | 40 |
| `strtod` with `-fdouble=40` | 1449 | 40 | 1545 | 40 |
| `__sharc_ftoa_shortestf` | 2500 | 57 | 2781 | 57 |

- With `-fdouble=40` the `printf` sizes are the same, plus 4 instructions in the caller to pass a
  40-bit argument.
- The functions share members, so the sizes do not add up: the shortest digits use the expansion of
  `printf` and the reader of `strtof`.
- A program that calls none of these functions has none of their code. The rest of the run-time
  library takes 5791 (ADSP-2146x) or 5304 (ADSP-2156x) instructions in every program here, an empty
  `main` included.

## References

- W. D. Clinger, "How to read floating point numbers accurately", PLDI 1990. Reading by
  comparing with the exact value; here by long division of big integers.
- G. L. Steele and J. L. White, "How to print floating-point numbers accurately", PLDI 1990.
  Shortest output, here by trial reading of the two n-digit neighbours.
- S. Boldo and G. Melquiond, "Emulation of FMA and correctly rounded sums: proved algorithms
  using rounding to odd", IEEE TC 57(4), 2008 (why binary64 rounded to nearest cannot be the
  intermediate).
