# Using 40-bit double

The SHARC computes in a 40-bit extended float (8-bit exponent, 32-bit significand: 31 fraction
bits against the 23 of `float`). This page is for a program that wants that precision: which
options to give, where the values live, what each choice costs, and the rules that follow from
the hardware. The reference is docs/abi.md ("Floating data model", "40-bit values in memory",
"Native 40-bit objects"); the measurements are in docs/perf.md ("40-bit memory").

## The options

| Option | Effect |
|---|---|
| (none) | `double` is `float`: 32 bits. `__f40` is the 40-bit type by name. |
| `-fdouble=40` | `double` and `long double` are the 40-bit format; `<math.h>` maps to the 40-bit library (docs/libm.md). |
| `-flong-double=40` | only `long double` is 40 bits; `double` stays `float`. |
| `-fdouble=64` | `double` is IEEE binary64, in software on the ADSP-2146x: for precision beyond 40 bits, not for speed. |

Every object of a program is compiled with the same `-fdouble` and `-flong-double`; the linker
refuses a mix. One source can serve the 32-bit and the 40-bit build: write `double`, take
limits from `<float.h>`, and test `__SHARC_DOUBLE_BITS__` (32, 40 or 64) where the code must
differ.

Arithmetic costs the same in both formats: a 40-bit add or multiply is one instruction and
one cycle, like a 32-bit one. Division, square root and the library functions take longer
(docs/libm.md). What differs is memory: a memory word is 32 bits wide, so a 40-bit value does
not fit one, and there are two ways to keep it.

## The two memory forms

| | Default form | Native form |
|---|---|---|
| Declared as | `double x[N];` | `double DOUBLE_DM x[N];` or `double DOUBLE_PM h[N];` (`<sharc40.h>`) |
| Size of a value | 2 words, aligned to 2 | 1 word (of a 48-bit memory word) |
| Load or store | 2 instructions through PX (3 where the address may be in external memory) | 1 instruction, like `float` |
| Where | anywhere: globals, the stack, structures, unions, parameters, the heap, external memory | global and static arrays and scalars in internal memory |
| Pointers | `double *`, converts to `void *`, `memcpy` works | `double DOUBLE_DM *`, a type of its own; element-wise copies only |
| Memory map | nothing changes | the linker gives these objects one internal memory block (two with both kinds) |

The default form needs no thought: every `double` works everywhere C lets it. The native form
is for the arrays a loop walks.

### What each costs

Cycles per element on the simulator, for the same C source in the three builds (the test
`crates/sharc-cc/tests/mem40_cycles.rs` keeps these as budgets):

| Loop | per | 32-bit build | 40-bit, default form | 40-bit, native form |
|---|---|---|---|---|
| dot product | element | 2 / 2 | 4 / 4 | 1 / 2 |
| a x + y | element | 1.5 / 1.5 | 6 / 6 | 2 / 3 |
| copy | element | 1 / 0.16 | 4 / 4 | 2 / 2 |
| `double` array times `float` array | element | 1.5 / 1.5 | 5 / 5 | 3 / 3 |
| biquad cascade | section | 13 / 17 | 19 / 19 | 12 / 17 |
| FIR, 16 taps | sample | 18.5 / 9.25 | 76 / 77 | 22.5 / 25.25 |
| a value kept across a call | element | 23 / 26 | 48 / 66 | 47 / 65 |
| polynomial of degree 7, `y[i] = p(x[i])` | element | 4 / 7.5 | 5 / 8 | 5 / 8 |

(ADSP-2146x / ADSP-2156x.) In short:

- The **native form runs at or near the speed of the 32-bit build** where the 32-bit build is
  scalar code: the dot product and the biquad on both processors, the FIR on the ADSP-2146x. Where the 32-bit build
  runs two lanes at once in SIMD (a x + y, the FIR on the ADSP-2156x) it stays about twice
  as fast as the native form, as 40-bit memory moves one value an instruction in SIMD mode
  too; a plain copy of 32-bit words is faster still. The native dot
  product on the ADSP-2146x is faster than the 32-bit one of the table because its
  coefficients are in program memory, which gives one instruction both operands.
- The **default form costs two to four times the 32-bit build** on loops that stream through
  arrays (two instructions a value loaded or stored, as every value goes through the one PX
  register), and more where the 32-bit build runs in SIMD (the FIR on the ADSP-2156x). An
  object that may be in external memory moves in three instructions a value.
- **A loop that computes more than it moves uses both processing elements**: where a loop
  body is as long as its arithmetic (a polynomial, a waveshaper, a clipper: five or more
  operations a value), the compiler runs two iterations a pass, their arithmetic in PEx
  and PEy and each 40-bit value moved on its own. Such loops take 55 to 70 % of the cycles
  of the plain loop on the ADSP-2146x and about half on the ADSP-2156x, in both memory
  forms, with bit-identical results (docs/perf.md, "40-bit loops in both processing
  elements"). Loops that only move data, or do one or two operations a value, stay as
  they are: nothing can move two 40-bit values in one instruction.
- **Two channels through one filter use both processing elements**: a loop that computes
  two results by the same operations (a stereo biquad cascade with shared coefficients,
  the state in an array for each channel, interleaved, or in structures) runs one channel
  in PEx and the other in PEy, each 40-bit value moved on its own and the coefficients
  loaded once for both. A stereo section takes 33 cycles instead of 42 in the default form
  and 21 instead of 23 in the native form on the ADSP-2146x, and 37 instead of 48 and 22
  instead of 31 on the ADSP-2156x, with bit-identical results (docs/perf.md, "Two 40-bit
  channels in both processing elements"). Write the two channels with pointers or arrays
  the compiler can tell apart (`restrict`, or separate global arrays passed to a static
  function); a stereo FIR or gain stays as it is, since it only moves data.
- **`-ffast-math` lets a sum of 40-bit values be added in two partial sums** (as it does for
  `float`): the native dot product then takes one cycle an element on the ADSP-2156x
  instead of two. The sum's rounding differs from the source order's; a 40-bit division
  stays correctly rounded with the option.
- A value that stays in a register costs nothing in either form. A value that is live across
  a call is saved in the frame in the default form whatever its array is; keep calls out of
  inner loops.

### When to use the native form

Use it for the data of the inner loops: delay lines, coefficient tables, state arrays, sample
buffers that are processed in 40 bits. Leave everything else in the default form: scalars
(they live in registers), structures, locals, anything passed to code that takes `double *`
or `void *`.

    #include <sharc40.h>
    #define TAPS 64
    static double DOUBLE_DM delay[TAPS];        /* data memory */
    static const double DOUBLE_PM coef[TAPS] = { 0.5, 0.25 };   /* program memory */

    double fir(const double DOUBLE_DM *x, const double DOUBLE_PM *h, int n)
    {
        double acc = 0;
        for (int i = 0; i < n; i++)
            acc += x[i] * h[i];                 /* one instruction loads both */
        return acc;
    }

`DOUBLE_DM` and `DOUBLE_PM` are the native qualifiers `__dm40` and `__pm40` in a build with
`-fdouble=40`, and nothing and `__pm` in a 32-bit build, so the source is the same for both.
`LONG_DOUBLE_DM`, `LONG_DOUBLE_PM`, `F40_DM` and `F40_PM` do the same for `long double` and
`__f40`. Putting the coefficients in program memory and the data in data memory lets one
instruction load both, as in hand-written SHARC code.

The rules of the native form, all checked by the compiler or the linker:

- Only a 40-bit floating type, only objects with static storage (file scope, `static`,
  `extern`), and pointers to them. Not a structure or union member, an automatic variable, a
  parameter or a return value.
- A pointer to a native object does not convert to `double *` or `void *` without a cast,
  and a cast does not make the access right: the object is one 40-bit word, not two 32-bit
  ones. Move data between the two forms with a loop (`for (...) plain[i] = native[i];`).
  A declaration in another source file carries the same qualifier.
- No `section` attribute: the linker chooses the block.
- Nothing has to be written for the linker or the start-up code. With the default memory
  description the linker gives `DOUBLE_DM` objects block 3 and `DOUBLE_PM` objects block 2,
  moves the stack and the other data to the blocks that are left, and the start-up code
  switches those blocks to 40 bits before `main`. A program without native objects is laid
  out exactly as before.
- A block is 40 bits wide as a whole, so the 32-bit data and the stack have one block less
  (two with both kinds). When they no longer fit, the link fails with the section and region
  that overflow and a note naming the blocks the 40-bit data holds; shrink one of them or give
  the linker a memory description (`-T`) with `ep40` regions sized for the program.
- Not for DMA buffers, and not reached from assembly code through index registers or PX:
  see docs/abi.md, "Native 40-bit objects", for the full list.

## The external-memory rule

The fast move of the default form (the long word) reaches internal memory only. The compiler
therefore uses it where it can see that the address is internal, and three instructions a
value elsewhere:

| The `double` is | Load or store |
|---|---|
| in a global or static object of this source file, or on the stack | 2 instructions |
| reached through a pointer parameter whose callers the compiler sees (a static function, a whole-program build) | 2 instructions |
| in an object placed in external memory with `__attribute__((section(".ext")))` | 3 instructions |
| in an `extern` object of another source file, or reached through any other pointer | 3 instructions |

What this asks of a program:

- **To put a 40-bit object in external memory, name the section in its definition**
  (`__attribute__((section(".ext")))`, or another name starting with `.ext`). Do not move
  `.data`, `.bss` or the stack to external memory in a memory description: the linker refuses
  the link when an object the code reads with long-word moves ends up in external memory, and
  names the object.
- **The stack stays in internal memory.**
- **Native objects are never in external memory**: the 40-bit words exist in the internal
  blocks only.
- A 40-bit object is aligned to an even address; an allocator that serves them returns even
  addresses, and a pointer made by a cast from an odd address is not valid.

## Precision and rounding

Compiled code switches the processor between rounding to 32 and to 40 bits (MODE1 RND32)
around the stretches of 40-bit arithmetic, placed where they cost least: a loop whose float
arithmetic is all 40-bit contains no switch, a loop that needs both formats keeps switches
inside. An interrupt handler runs in its own mode and may use either format. Results are
those of the hardware with RND32 clear: round to nearest even at 32 significant bits, no
subnormals (flush to zero below 2^-126), overflow to infinity; the SIR interpreter
(`sir::arith`) is the reference the tests compare against, bit for bit, on both processors.
