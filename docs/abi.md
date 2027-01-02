# sharc-cc ABI (ADSP-2146x)

Status: version 0, implemented by `sharc-cc` and `libsharc-rt`. Every rule cites the SHARC
Processor Programming Reference (PGR rev 2.4) where it depends on hardware behaviour.

## Data model

| C type | size (32-bit words) | representation |
|---|---|---|
| `char`, `signed char`, `unsigned char`, `short`, `int`, `long`, `_Bool`, enums | 1 | 32-bit two's complement (`CHAR_BIT` = 32: the smallest addressable unit is a 32-bit word in normal-word space) |
| `long long` | 2 | low word at the lower address |
| `float` | 1 | IEEE single, SHARC flavour: denormals flush to zero (PGR 3-38) |
| `double`, `long double` | 1 (default, `-fdouble=32`) or 2 (`-fdouble=40`, `-fdouble=64`) | `-fdouble=32` (default): same as `float`; `-fdouble=40`: `__f40`; `-fdouble=64` (or `-fdouble64`): IEEE binary64 in software, low word first. `long double` has the format of `double` unless `-flong-double=40` widens it (see "Floating data model") |
| `__f40` (and `double`, `long double` with `-fdouble=40`) | 2 | SHARC 40-bit extended float (sign, 8-bit exponent, 31-bit fraction, PGR 3-37): the long-word image of PX (PGR 2-10, 6-8): word 0 = register bits 7-0 in its top byte (bits 31-24; the other 24 bits are written as zero and not read), word 1 = bits 39-8. See "40-bit values in memory" |
| `_Fract` (1.31), `unsigned _Fract` (0.32) | 1 | fractional fixed point (PGR C-6) |
| `_Accum` | 3 | the 80-bit multiplier accumulator image: MR0, MR1, MR2 |
| pointers | 1 | word address; `__pm` pointers address PM data, others DM |

No padding: every object is word aligned and structure members are consecutive words, except
for the 40-bit type ("Alignment and the long-word move" below) and where the program asks:
`_Alignas(n)`, `__attribute__((aligned(n)))` and `#pragma align n` (`n` in words, a power of 2;
plain `aligned` is 2, a long word) hold for static and automatic objects, structure members
(padding before the member and at the end of the structure), structure types and typedef names.
An automatic object with `n` above 2 takes up to `n - 1` more words of stack.

Static objects go to `.data`, `.rodata`, `.bss` (DM) or `.pmdata` (`__pm`).
`__attribute__((section("x")))` on an object puts it in output section `x` instead, initial
words included (zeros for an object without initialiser). The 21469 memory map places
`.ext` (and `.ext.*`) in DDR2: for data larger than internal memory, such as long delay lines.
On a function it names the code section: `.exttext` is DDR2 code (ISA addresses 0x200000 on).
Any name works, as with GCC (`mycode`, `seg_pmco`, `.data.my-buf`): the compiler declares a
section code (`"ax"`, pm48) or data (`"aw"`, nw32) by what it holds when the name alone would
make the assembler take the other kind, and quotes names that are not one assembler name; a
section holding both a function and an object is an error ("section type conflict"). Names no
`place` rule of the memory map matches go where its `orphan code` / `orphan data` rules say:
the 21469 and 21569 maps put them in internal CODE and DATA.

## Machine state assumed by compiled code

These hold at every function boundary and are established by `crt0`:

* MODE1: `CBUFEN` = 1 (circular buffering on), `TRUNC` = 0 (round to nearest), `RND32` = 1
  (32-bit float boundary), `ALUSAT` = 0, `PEYEN` = 0 (SISD), all secondary-register bits
  (`SRCU`, `SRD1H`, `SRD1L`, `SRD2H`, `SRD2L`, `SRRFH`, `SRRFL`) = 0, `BR0`/`BR8` = 0
  (PGR A-3..A-6). The PEy data registers S0-S15 are scratch (not preserved; compiled code
  uses them only inside its own SIMD regions). Code that changes a bit (e.g. `ALUSAT` around a saturating conversion,
  `RND32` for 40-bit float, `PEYEN` for SIMD) restores it before the next call or return. A write to MODE1 is followed by one instruction before an
  instruction that depends on it (effect latency, PGR 4-40, A-2).
* All L registers (L0-L15) are 0, so every I register addresses linearly (PGR 6-23).
  Code that sets up a circular buffer in an I register clears the L register again before a
  call or return.
* Constant modify registers: `M5 = 0`, `M6 = 1`, `M7 = -1`, `M13 = 0`, `M14 = 1`,
  `M15 = -1`. They are never written outside `crt0`, so interrupt handlers may use them.
* `I7` is the stack pointer, `I6` the frame pointer (both DAG1, DM space, PGR 6-1).
* The floating-point exception interrupts (`FLTOI`, `FLTUI`, `FLTII`, `FIXI`) are masked
  (`crt0` leaves them so): the inline float division and square root run their normal-path
  sequence on zero, denormal, infinite and NaN operands too before the fix-up stub replaces
  the result, and the sticky status bits they set are never read.

## Stack and frames

The stack lives in DM and grows towards lower addresses. `I7` points at the next free
word ("empty descending"): a push is `DM(I7, M7) = reg;`, which stores then decrements
(post-modify, PGR 6-9).

Frame of a function `f` while it runs:

```
higher addresses
  I6 + 1 + k   stack argument k (written by the caller)
  I6 + 0       caller's I6
  I6 - 1       return address - 1
  I6 - 2 ...   callee-saved registers, locals, spill slots, outgoing stack arguments
  I7 + 1       lowest used word
lower addresses
```

Inside `I6 - 2 ...` the order is the compiler's choice; callers and callees see only the
linkage words and the stack arguments. sharc-cc lays it out as follows:

- When the save area and the locals fit in 31 words, or the function is an interrupt
  handler or compiled for size: callee-saved registers from `I6 - 2` down, then the slots
  in creation order, then the outgoing stack arguments.
- Otherwise ("hot-first", for multifunction packing: an access with a 6-bit offset,
  -32..31, can share an instruction with a computation, PGR 9-17, a 32-bit offset cannot):
  - window A, `I6 - 2 .. I6 - 32`: the slots with the most estimated accesses per word;
  - the callee-saved registers, address-taken locals and the colder slots;
  - window B, the next-hottest slots, addressed from I7 as `DM(k, I7)` with
    `1 + out_args <= k <= 31`: I7 stays at the bottom of the frame throughout the body
    (a call's two pushes are undone by the callee's `RFRAME`), and an interrupt handler
    only writes below I7;
  - the outgoing stack arguments at `I7 + 1 ...`.
- Spill slots whose values are never live at the same time share one slot (also only for
  frames larger than 31 words), and loop constants of a function without a free DAG1 index
  register live in frame slots that the function's entry fills (`sharc_cc::cpool`).

### Call sequence

```
    DM(1, I7) = R0;            // outgoing stack arguments, if any: DM(1 + k, I7)
    CJUMP f (DB);              // R2 = I6, I6 = I7, jump (PGR 4-119, type 25a)
    DM(I7, M7) = R2;           // push caller's I6
    DM(I7, M7) = PC;           // push return address - 1
```

`CJUMP` does not use the PC stack (only 30 entries, PGR 4-14), so call depth is limited only
by DM. `CJUMP` has no indirect form (type 25a), so an indirect call loads the target into
`I13` and spells the same effect out: `R2 = I6; I6 = I7; JUMP (M13, I13) (DB);` followed by
the same two pushes.

### Return sequence

```
    I12 = DM(M7, I6);          // return address - 1
    JUMP (M14, I12) (DB);      // to return address
    <one instruction, often a register restore>
    RFRAME;                    // I7 = I6, I6 = DM(0, I6) (PGR 4-120)
```

### Shared save and restore (functions compiled for size)

A function compiled for size (`-Os`, `cold`, or cold in a `-fprofile-use` profile) may save
its callee-saved data registers through shared libsharc-rt routines, and it always returns
through one. The frame layout does not change. Callers see nothing, so code that uses these
routines and code that saves inline call each other freely, assembly included.

- **Order.** The routines use the data registers in the order R3, R5, R6, R7, R9, R10, R11,
  R13, R14, R15, which is sharc-cc's allocation order. Register k of this order lives at
  `DM(-2 - k, I6)`. A function whose last saved register of the order has index n - 1 saves
  the first n registers, a superset of the ones it uses. Its other saved registers (I, M)
  follow at `DM(-2 - n - j, I6)` and are saved inline.
- **Pushed frames.** On the ADSP-2137x and ADSP-21489 a prologue with one or two saved
  registers may make its frame by pushing them (`DM(I7, M7) = R3;`) in place of `MODIFY(I7, -n)`.
  The other processors keep the `MODIFY`: stack checks of a listing, such as the one of the
  sound modules, read the size of a frame from it (`frames_by_push` in
  crates/sharc-isa/src/chip.rs).
- **Saving.** `CALL __sharc_save_r<n>;` comes after the prologue's `MODIFY(I7, -size)`, so
  an interrupt cannot overwrite the save area. It stores the n registers and returns with
  `RTS`. This is the only use of the PC stack in compiled code. The routine nests no deeper
  than one entry and finishes before the function body runs (PGR 4-14).
- **Returning.** `JUMP __sharc_restore_r<n>;` takes the place of the restores and the return
  sequence. It loads the n registers and returns exactly as the inline sequence above does.
  `__sharc_restore_r0` only returns. The function restores its I and M registers inline
  before the jump.
- **Index registers.** When at least three of I0, I1, I2, I3, I5, I8, I9, I10, I11, I14, I15
  are saved, the same scheme applies to them (sharc-cc mir::SHARED_ISAVE). They sit right
  after the n data registers. The prologue does `I4 = MODIFY(I6, -2 - n); CALL
  __sharc_save_i<m>;`, which puts register k of that order at `DM(-k, I4)`. The epilogue
  does `I4 = MODIFY(I6, -2 - n); CALL __sharc_restore_i<m>;` before its
  `JUMP __sharc_restore_r<n>`. I4 is caller-saved and carries no argument or result, so it
  is free at both points. On the 2137x, when n = 10 and m = 3, 4 or 5, the
  combined `__sharc_save_r<n+m>` and `__sharc_restore_r<n+m>` entries access the
  same index slots directly through I6, using R2 as scratch. They jump to the
  ten-register routines without another PC stack entry.
- **DAG registers.** The PGR does not allow a DAG register (I, M, L, B) to be the data of a
  memory access through its own DAG (PGR 9-13, 9-56, 6-15; sharc-as rule R1). So inline saves
  and restores of I0-I5, M0-M3 and L0-L5 go through R2 (`R2 = I0; DM(-k, I6) = R2`), as do
  the shared routines for I0-I3 and I5. DAG2 registers are stored through I6 or I4 directly.
  R2 is free at both points: a scratch register, and saved first by interrupt handlers.
- **Linking.** Code compiled for size therefore needs libsharc-rt's `rt.c` linked in, as it
  already does for division. `sharc-cc` links it by default.

## Registers

| registers | role |
|---|---|
| R0 | return value (low word of 64-bit values in R0, high word in R1) |
| R4, R8, R12 | the first three argument words |
| R0, R1, R2, R4, R8, R12 | caller-saved (R2 is clobbered by `CJUMP`) |
| R3, R5, R6, R7, R9, R10, R11, R13, R14, R15 | callee-saved |
| MRF, MRB | caller-saved |
| I6, I7 | frame and stack pointer |
| I4, I12, I13 | caller-saved (I12, I13 are used by return and indirect call) |
| I0-I3, I5, I8-I11, I14, I15 | callee-saved (their L registers are 0 on entry and exit) |
| M4, M12 | caller-saved |
| M0-M3, M8-M11 | callee-saved |
| M5-M7, M13-M15 | constants (above) |
| B registers | caller-saved |
| ASTATx/y, STKYx/y, USTAT1-4 | caller-saved |
| loop stack, PC stack, status stack | balanced across calls |

### Per-callee clobber sets (`-fipa-ra`)

With `-fipa-ra` (on by default with `--whole-program`, sharc-cc `ipra`), the functions of a
run are compiled callees first. A direct call from code of the same run to a compiled function
assumes only the caller-saved registers that function may write, itself or through its
calls, plus R2 (written by the caller's own `CJUMP`). The caller may keep other values in the
remaining caller-saved registers across that call.

The convention above does not change. Every function still preserves the callee-saved
registers, and may be called from hand-written assembly, through a pointer or from another
build as before. A callee has no narrower set, so its callers assume the whole caller-saved
set, when it:

- is an interrupt handler;
- contains inline or verbatim assembly;
- makes an indirect call;
- calls a function without a set: assembly, libsharc-rt helpers, other builds, or a cycle of
  the call graph.

A call binds as the linker binds it: to the function of the caller's own file, or to the one
file of the run that exports the name. So every file of a whole-program run must be linked
into the program, and the program must not define the name elsewhere (that would be a
duplicate symbol anyway).

Arguments: each argument occupies one word (two for 64-bit types, low word first; three
for `_Accum`). Argument words are assigned in order to R4, R8, R12; the remaining words go to
the stack (word k after the register words at `I6 + 1 + k` in the callee). A multi-word
argument never straddles registers and stack: if it does not fit in the remaining argument
registers it and all later arguments go to the stack. Variadic arguments always go on the
stack after the fixed stack arguments; `va_start` gives the address of the first one.
Structures and unions are passed and returned by address: the caller passes a pointer to a
copy (arguments) or to the result buffer (as a hidden first argument).

Return values: 32-bit in R0 (F0 for floats, same register), 64-bit in R0 (low) and R1
(high), `_Accum` in MRF, `__f40` in F0 (all 40 bits).

`__f40` arguments occupy one argument register each, holding the whole 40-bit value (data
registers are 40 bits wide and register-to-register moves keep all 40, PGR 2-2, 3-37); an
`__f40` argument that does not fit in R4/R8/R12 (and a variadic one) takes two stack words
in the memory layout (bits 7-0 in the top byte of the first word, then bits 39-8), moved through PX. Callee-saved registers are saved with 32-bit stores, so their
low 8 bits do not survive a call: compiled code never keeps an `__f40` value in a register
across a call (it is spilled, both words through PX). Arithmetic on `__f40` runs with
MODE1 RND32 clear; the switches go where they cost least over the function (docs/perf.md,
"Rounding-mode placement"), so whole loops may run with it clear, and it is set again before
any call and return (above); `/` and `__builtin_sqrtf40` call `__sharc_fdiv40` / `__sharc_fsqrt40`
(correctly rounded at the 40-bit boundary).

## Floating data model

`-fdouble=N` (32, the default; 40; 64; `-fdouble64` is `-fdouble=64`) gives `double` the
format of `float`, of `__f40` or IEEE binary64; the last one on the command line counts.
`long double` follows `double`; `-flong-double=40` (or `=32`) names its format, which may not be
narrower than `double` (every `double` value is a `long double` value, C11 6.2.5p10):
`-fdouble=64 -flong-double=40` and `-fdouble=40 -flong-double=32` are errors. One C source
builds in any model: `double` code runs on the 40-bit format with `-fdouble=40` and on `float`
by default.

* Predefined macros: `__SHARC_DOUBLE_BITS__` and `__SHARC_LONG_DOUBLE_BITS__` (32, 40 or 64),
  `__SIZEOF_DOUBLE__` and `__SIZEOF_LONG_DOUBLE__` (in words), `__DOUBLES_ARE_FLOATS__` when
  `double` is `float`, `__LONG_DOUBLE_F40__` when `long double` is the 40-bit format.
* `<float.h>` gives the exact limits of each format (`DBL_MAX` of the 40-bit format is
  `0x1.fffffffep+127`, `DBL_EPSILON` `0x1p-31`, `DBL_MIN` `0x1p-126`, `DBL_MANT_DIG` 32,
  `DECIMAL_DIG` 11), as hexadecimal constants. The 40-bit format has `DBL_DIG` 9, one below
  the minimum C asks for `double` (10), as the 32-bit format has 6 for `float` doubles; the
  formats have no subnormals and `__STDC_IEC_559__` is not defined.
* Floating constants are rounded once to their format, to nearest, ties to even: the
  decimal or hexadecimal value is read exactly (rounded to odd at 64 bits, which keeps the
  following rounding to 24 or 32 bits correct) and not first rounded to binary64. The 32- and
  40-bit formats round with an unbounded exponent and then flush below 2^-126, as the hardware
  does (PGR 11-24), so a constant is never a subnormal encoding: `1e-40f` is 0. Constant
  expressions of the 40-bit format fold as the hardware computes them with RND32 clear
  (`sir::arith`, `FMode::EXT`): no subnormals, overflow to infinity; integer and fixed-point
  operands convert exactly and round once.
* Conversions of the 40-bit format (`x`) with `long long` (`l`), `unsigned long long` (`ul`),
  binary64 (`d`), `_Fract` (`q`) and `unsigned _Fract` (`uq`) call `__sharc_l2x`,
  `__sharc_ul2x`, `__sharc_x2l`, `__sharc_x2ul`, `__sharc_d2x`, `__sharc_x2d`, `__sharc_q2x`,
  `__sharc_uq2x`, `__sharc_x2q` and `__sharc_x2uq` (libsharc-rt), with the semantics of
  `sir::interp::convert`: to the float rounded to nearest, to an integer truncated and
  saturated, to `_Fract` rounded and saturated (`unsigned _Fract` keeps all 32 bits).
  `float` and `int` conversions are inline (`PASS`/`RND`, `FIX`/`FLOAT`).
* Every object records the formats of `double` and `long double` its interface depends on
  (`e_flags`, docs/object-format.md): those of external functions and objects it defines or
  refers to (through pointers, arrays, structures and function types), variadic arguments
  (a `float` argument is promoted to `double`) and `va_arg`. `sharc-ld` refuses to link
  objects that record different formats ("objects compiled with different -fdouble cannot be
  linked together"); an object whose interface uses neither type links with any, which is how
  crt0, libsharc-rt and libm link in every model.
* `<math.h>` maps the `double` functions to `__sharc_<name>40` with `-fdouble=40`
  (docs/libm.md).

## 40-bit values in memory

A 40-bit value (`__f40`; `double` and `long double` in that format) takes two 32-bit words:
the long-word image of the PX register (PGR 2-10, 6-8; `sir::arith::f40_words`).

| word | content | register |
|---|---|---|
| 0 (lower address) | bits 7-0 of the value in bits 31-24; bits 23-0 are written as zero and not read | PX1 |
| 1 | bits 39-8 of the value | PX2 |

`PX = Rn` and `Rn = PX` move the 40 bits between a data register and PX2 with the top byte of
PX1 (the low 24 bits of PX1 are cleared by the first), so a value is loaded and stored with
no shifting:

    PX1 = DM(a);  PX2 = DM(a + 1);  F0 = PX;        /* load, any address */
    PX = F0;  DM(a) = PX1;  DM(a + 1) = PX2;        /* store, any address */

Word 1 is the IEEE single the value truncates to, for a value in the range of `float`; the
words are otherwise only meaningful together, and library code reads them through
`__sharc_fp_from40` / `__sharc_fp_to40` (libc) and `lm40_hi` / `lm40_lo` / `lm40_make` (libm),
never by position. A stack argument and a variadic argument are two words in the same image.
PX belongs to the 40-bit moves of compiled code: it is caller-saved, and interrupt handling saves
and restores it (see "Interrupt handlers").

### Alignment and the long-word move

The alignment of the 40-bit type is 2 words (`_Alignof(__f40)` is 2; every other type has 1
unless the program asks for more):
an object of the type, an array of it and a structure or union with such a member start at
an even address, a structure pads before such a member and at its end, and `sizeof` of the
structure is even. Static objects are aligned by the assembler (`.align 2`), automatic
objects by the function (below). A pointer to the type that is dereferenced points to an even
address; one made by a cast from an odd address is undefined, as in C (6.3.2.3p7). An
allocator that serves 40-bit objects returns even addresses.

An lvalue of the type is therefore one long word, PX1 at the even address and PX2 above it,
and moves in one instruction (PGR 6-8):

    PX = DM(a) (LW);  F0 = PX;                      /* load, even address */
    PX = F0;  DM(a) = PX (LW);                      /* store, even address */

The processor ignores the low address bit of a long-word access, so a misaligned pointer
reads or writes the pair one word below without any trap; the SIR interpreter traps on it
(`load.al`, `store.al`).

**Internal memory only.** The long-word modifier does not apply to external memory ("The LW
mnemonic is not applicable to external memory", ADSP-214xx Hardware Reference 4-170), and the
SHARC+ manuals do not say that it reaches memory outside L1 (docs/open-questions.md
#lw-outside-l1). The alignment is ABI everywhere; the instruction is chosen by where the
address can point, on both processors:

| The address is | Move |
|---|---|
| in an object this translation unit defines, in no `.ext*` section | long word |
| in an automatic object (the stack is in internal memory) | long word |
| a pointer parameter that every caller passes into such an object (whole-program builds) | long word |
| in an object in a `.ext*` section | halves |
| in an object another translation unit defines (`extern`) | halves |
| any other pointer: a parameter, a loaded pointer, the result of a call | halves |

The halves are three instructions, legal at any address in either memory:

    PX1 = DM(a);  PX2 = DM(a + 1);  F0 = PX;        /* load */
    PX = F0;  DM(a) = PX1;  DM(a + 1) = PX2;        /* store */

A pointer keeps what is known of it through pointer arithmetic, a conditional expression
and a loop (crates/sharc-cc/src/isel/internal.rs). So a loop over a global array uses the
long word, and the same loop in a function that takes the array as a pointer uses the halves
unless the function is inlined or specialised for its callers.

Only the linker knows where a memory description puts an object. The compiler therefore
lists every object its long-word moves may address in the non-allocated section `.sharc.lw`
(one address a word), and sharc-ld refuses to link when one of them is in a memory the
description calls `external`, naming the object and the memory. The default descriptions keep
`.data`, `.bss`, `.rodata` and the stack in internal memory. A description that moves them
out cannot hold such objects: name the external section in the source instead
(`__attribute__((section(".ext")))`), which selects the halves. The stack must be in
internal memory when automatic 40-bit objects are used; the linker does not check that.

What is not aligned: a stack argument and a variadic argument (two words wherever the
argument area puts them: the callee and `va_arg` read the halves), and a 40-bit value the
register allocator spills (the stack pointer is any word at a call, so the parity of a frame
offset is not known). An automatic object of the type whose address is used gets one word
more than its size and starts at the first even word of it, computed once at function entry
(`stack.al` in SIR; four instructions); a local that stays in a register costs nothing.

The modulo scheduler takes PX1 and PX2 as registers like any other (the whole PX overlaps
both), so the loads and stores of successive loop iterations share the one PX in turn and
overlap with the arithmetic (docs/perf.md, "40-bit memory"). A pointer walked through an
array steps by 2 through a modify register loaded before the loop (`PX = DM(I4, M4) (LW)`).

### Native 40-bit objects (`__dm40`, `__pm40`)

For arrays a loop walks, two instructions a load are still twice the cost of a 32-bit one. The
processor can keep a 40-bit value in one memory word: with a block's IMDW bit set in SYSCTL
(bits 9 to 12 for blocks 0 to 3), every access of a data register to that block moves 40
bits of a 48-bit word (PGR 7-20; PRM 7-3 for SHARC+). The qualifiers `__dm40` and `__pm40`
place an object in such a block:

    #include <sharc40.h>
    double DOUBLE_DM x[N];                 /* __dm40 with -fdouble=40, plain with =32 */
    double DOUBLE_PM h[T];                 /* __pm40 with -fdouble=40, __pm with =32 */
    double fir1(const double DOUBLE_DM *x, const double DOUBLE_PM *h, int n)
    {
        double s = 0;
        for (int i = 0; i < n; i++)
            s += x[i] * h[i];              /* F1 = DM(I4, M6), F2 = PM(I12, M14); */
        return s;
    }

- They qualify a 40-bit floating type only (`double` with `-fdouble=40`, a 40-bit
  `long double`, `__f40`), for an object or array with static storage, and the target of a
  pointer. Not: a structure or union member, an automatic object, a parameter or a return
  value (values still travel in registers and two-word stack slots as above).
- `sizeof` of such an object is 1 word a value and its alignment is 1; pointer arithmetic
  steps by 1. A value is loaded and stored by one move of a data register, post-modify and
  the dual move of DM and PM included, so a loop costs what the 32-bit one costs plus the
  rounding-mode window (docs/perf.md, "40-bit memory").
- `T __dm40 *`, `T __pm40 *` and `T *` are different pointer types: converting one to
  another, or to `void *`, without a cast is an error, because no access through the other
  type reads the object (one 40-bit word against two 32-bit ones). `memcpy` and the
  `union` and `unsigned[2]` views of a two-word value do not apply; copy element by element.
- `<sharc40.h>` has `DOUBLE_DM`, `DOUBLE_PM`, `LONG_DOUBLE_DM`, `LONG_DOUBLE_PM` (native when
  the type is 40 bits wide, else nothing and `__pm`) and `F40_DM`, `F40_PM` for `__f40`, so
  one source serves a 32-bit and a 40-bit build.

The compiler emits these objects in the sections `.data40`, `.bss40` (`__dm40`) and
`.pmdata40`, `.pmbss40` (`__pm40`), of 48-bit words with the value in bits 47-8; a symbol's
address is in the block's 48-bit view. In SIR the object is a `wide` global and its accesses
are `load n40` and `store` of an `n40` value, a one-word type whose only operations are the
conversions to and from `f40` (the same register contents).

A block with 40-bit data holds no other data and not the stack, since a 32-bit access of a
data register would become a 40-bit one. The linker therefore gives such data a block of its
own. In the default memory files, a program without native objects is laid out as before;
one with `__dm40` data gets block 3 for it (the stack moves to the top of block 1 and
`.data3` joins the other data), one with `__pm40` data gets block 2 for it (`.pmdata` moves
to block 3, or to block 1 when block 3 is taken). The memory file states this with
conditional statements (`[dm40] region DATA40 BLOCK3 ep40 ...`, crates/sharc-ld/src/memory.rs);
a file of one's own places `.data40`, `.bss40`, `.pmdata40` and `.pmbss40` in `ep40`
regions. The linker refuses a block that holds 40-bit data and other data or the stack, and
names the sections and the block. When the stack and the 32-bit data no longer fit beside the
40-bit blocks, the error is the overflow of their region with a note that names the blocks
the 40-bit data has to itself. docs/double40.md is the short guide for users of the two
memory forms.

The linker defines `__sharc_imdw`, the IMDW bits of the blocks it placed 40-bit data in, and
adds the start-up member `imdw.s` to such a program: its `_start` replaces crt0's weak one,
ORs the bits into SYSCTL (read, change, write: the other bits, IIVT among them, stay) and
continues at `__sharc_start`. A program without native objects does not get the member, and
its image is unchanged. With `-nostdlib` the program defines `__sharc_imdw_init` itself.

What a block with native objects does not allow (the IMDW bit changes what a move to the
block means, for every piece of code in the program):

- **No 32-bit data, no stack.** A data-register move to the block moves 40 bits, so an `int`
  or a `float` there would be read with eight bits of its neighbour. The linker keeps other
  data and the stack out and refuses a memory file that does not.
- **No named section, no external memory.** A native object with a `section` attribute is a
  compile error: the object would leave the block, and external memory (`.ext*`) has no
  40-bit words at all. A memory file cannot put an `ep40` region in external memory, and the
  linker refuses 40-bit data in internal memory that is none of the four blocks.
- **No access through a register that is not a data register.** A move of an index register,
  of PX or of another universal register to the block moves 32 bits of the 48-bit word, not
  the value, and the long-word moves of the default form do not apply (LW overrides IMDW).
  Compiled code reaches a native object through data registers only; assembly code and
  handlers written by hand must do the same. `memcpy`, `memset`, a `union` view and a
  pointer cast to another type are such accesses and give wrong data.
- **No DMA into or out of the block.** A DMA channel (SPORT, SPI, link port, external port)
  moves 32-bit or 48-bit words by its own addressing and does not follow IMDW: it does not
  deliver 40-bit values. Receive into ordinary buffers and convert in a loop
  (`x[i] = buf[i];`), which also is where the format changes from 32 to 40 bits.
- **No SIMD.** A SIMD access in such a block makes only the explicit access (PGR 6-18), so
  the vectoriser leaves these loads and stores scalar. Hand-written code must not rely on
  the implicit second access there.
- **SYSCTL stays as the start-up code left it.** Code that writes SYSCTL (IIVT, the
  interrupt and timer bits) reads, changes and writes it; a write of a constant clears the
  IMDW bits and every native object then reads as 32 bits.
- **Interrupt handlers** may read and write native objects like any other code: the bits
  are set before `main` and never change, a handler's register saves go to the stack (two
  words a 40-bit register, in a block that is not 40 bits wide), and the handler's rounding
  mode is its own ("Interrupt handlers" below). A handler shares a native object with the main program
  under the same rule as any object: one move reads or writes a whole value, so a single
  value is never seen half-written, which the two-word default form does not give.
- On SHARC+ the blocks are L1 memory, which the data cache does not serve; native objects
  are not for cached L2 or external memory.

## Hardware loops

Compiled code uses `LCNTR = n, DO end UNTIL LCE;` loops (PGR 4-45) only when:

* the loop body contains no calls (so the loop stack is used only by the innermost
  function: at most 3 nested levels in normal code, leaving 3 for interrupt handlers;
  the loop stack has 6 entries, PGR 4-52), except `IF cond CALL` of a compiler-generated
  *fix-up stub* of the same function (the special operands of an inline float division or
  square root, sharc-cc `mir::Comp::Fixup`): the stub follows the function body, writes
  only the result register and ASTAT, uses no stack, loop, DAG or other register, contains
  no DO or call, and returns with `RTS (DB)` (PGR 4-74: a CALL in a loop body returns into
  it; the PC stack holds the return address),
* the trip count is known to be at least 1 when the loop starts (a zero count is tested
  before the `DO`),
* no branch, the fix-up calls included, is among the last three instructions of the body
  (PGR 4-55); the backend pads with `NOP` where needed,
* nested loops never share an end address (PGR 4-70).

## Interrupt handlers

A function with the `interrupt` attribute is entered from an interrupt vector and returns
with `RTI`.

* Default (`interrupt`): nestable. The prologue executes `PUSH STS;` (saving ASTATx,
  ASTATy, MODE1 and applying MMASK, PGR 4-40), then `BIT SET MODE1 RND32` (compiled code
  runs with RND32 clear in stretches of 40-bit float code, and MMASK can only clear bits). It
  pushes PX1 and PX2, then the interrupted R2 through PX, and through R2 the interrupted I6 (I6
  cannot be stored through I7 directly, same DAG, see above). It saves in its frame every other
  register that it uses: data registers with all 40 bits through PX, two words each, the
  accumulators in three words, USTAT, and the I, M and L registers. The epilogue restores them
  (MR2 after MR1, whose write extends its sign into MR2, PGR 3-15) and executes `POP STS;` and
  `RTI;`. For IRQ2-0 and timer interrupts the hardware also pushes the
  status stack on entry and pops it on `RTI` (PGR 4-15); the explicit push/pop pair nests
  inside, so the same handler works on every vector.
  Functions of the same file that it calls are inlined into it. It cannot call others, run-time helpers included: it does not keep every register that they
  may change, so sharc-cc rejects calls. It has no SIMD code and no ring buffers in index registers,
  so it leaves S0-S15 and the B registers alone; its inline assembly has to do the same.
* Fast (`interrupt("fast")`): not nestable (`NESTM` must stay clear while it runs). After
  `PUSH STS;` it sets `SRRFH | SRRFL | SRD1L | SRD2H | SRD2L | SRCU` in MODE1 and works in
  the alternate (secondary) register files (PGR 2-14), saving nothing else. `I4-I7` and
  `M4-M7` stay primary (DAG1 high half), so the stack pointer and the constants M5-M7 are
  shared; the handler does not use I4 or M4. `crt0` initialises the alternate DAG2
  registers to the same constants (`M13 = 0`, `M14 = 1`, `M15 = -1`) and all alternate L
  registers to 0. `POP STS;` restores MODE1 (and so the primary registers) before `RTI;`.
  The multiplier result registers are shared (SRCU swaps MRF and MRB): the handler saves
  those it uses. It cannot call functions (callees use the primary DAG1 high half), so
  sharc-cc rejects calls, run-time helpers included. Vector: `JUMP _handler;` without a
  status push (the handler pushes STS itself).
* `crt0` sets MMASK so that pushing the status stack clears `PEYEN`, `ALUSAT`, `BR0`, `BR8`
  and the secondary-register bits: handlers start in the ABI mode even if interrupted code
  was inside a temporary mode change.

Vectors: `libsharc-rt` provides the IVT (section `.ivt`, interrupt numbers per PGR Table
B-2). Each vector pushes PX and R0, loads its number and enters a common dispatcher
(`dispatch.s`, the same on both processors) that calls the ordinary C function registered with
`sharc_install_isr(irq, handler)`, passing the interrupt number as its argument. The handler may
be any C function, so the dispatcher keeps everything that one may change, in 117 stack words:

| kept | how |
|---|---|
| R0-R15, S0-S15 | all 40 bits, through PX. The handler's own saves of R3, R5.. keep only 32 |
| MRF, MRB and their S halves | all 80 bits; MR2 is restored after MR1 |
| PX, USTAT1-4, STKYx, STKYy | in words |
| I4, I12, I13, M4, M12 | in words; the handler keeps the other I and M registers |
| L0-L5, L8-L15 | in words, 0 while the handler runs |
| B0-B5, B8-B15 | in words; a write to a B register changes its I register, which is put back |
| ASTATx, ASTATy, MODE1 | on the status stack |

The handler starts in the ABI mode: SISD, round to nearest, RND32 and CBUFEN set, primary
registers. Not kept, because C code cannot change them unnoticed: I6, I7, M5-M7, M13-M15 (constant or
balanced) and the other system registers (MODE2, IMASK, FLAGS ..), which belong to the whole
program. Nested interrupts work: every level keeps its own frame, and the restores read it from
above I7. An interrupt with a handler that does nothing takes 442 cycles on
the ADSP-2146x and 467 on the ADSP-2156x in the simulator, code and stack in internal memory. `interrupt` functions are for hand-written vector tables
(`JUMP _handler;` in a vector): they must not be installed with `sharc_install_isr`.
Unmasking (IMASK/LIRPTL) is left to the program.

Symbols: every C identifier with linkage is prefixed with `_` in assembly (`main` is
`_main`), so C names cannot collide with register names or assembler keywords. The one
exception is the name `start`, which is `_start.c`: `_start` is the entry of every program.

## Run-time helper routines

The backend calls these (`libsharc-rt`), using the normal calling convention. Their results
are defined bit for bit by the `sir` interpreter (`sir::arith`, `sir::interp::convert`).

| routine | operation |
|---|---|
| `__sharc_udiv`, `__sharc_sdiv`, `__sharc_urem`, `__sharc_srem` | 32-bit division (no divide instruction exists); `x / 0` gives all ones (unsigned) |
| `__sharc_udiv64`, `__sharc_sdiv64`, `__sharc_urem64`, `__sharc_srem64`, `__sharc_mul64` | 64-bit integer helpers |
| `__sharc_fdiv`, `__sharc_fsqrt` | correctly rounded float division and square root in the SHARC float format (flush to zero); at -O2 the compiler expands both inline with the same results (RECIPS/RSQRTS estimate, one exact integer rounding test, a fix-up stub for special operands), at -Os and in `cold` functions it calls these |
| `__sharc_d*` | soft binary64: add, sub, mul, div, sqrt, compare, conversions |

## ADSP-2137x (`-mcpu=adsp-2137x`)

The calling convention, register roles, frame layout and vector table (PGR table B-2) are those of
the ADSP-2146x. The core lacks VISA code, `Ib = MODIFY(Ia, ..)` and `Ib = BITREV(Ia, ..)` with a
destination of their own, the shifter's bit FIFO and its condition SF (PGR tables 1-1 and 1-2). So:

* A pointer into the frame is made by `Ix = I6; MODIFY(Ix, k)` and the frame of an indirect call by
  `I6 = I7; MODIFY(I6, 1)`. No instruction between the two names the register.
* The program memory is small (four blocks of 32 KiB for code and data), so a link takes the
  members of the run-time library that it needs and no others, except `crt0`. `-nostartfiles` leaves
  that out as well, for a program with its own vector table. The memory description may send code
  that does not fit one block to the next (`overflow`, crates/sharc-ld/README.md), and
  `-fdata-sections` gives it the objects one by one.

### SIMD and external memory

PGR 4-103 names the ADSP-214xx as the products whose SIMD accesses reach external memory. On the
ADSP-2137x the compiler pairs a loop or a run only where every access goes to internal memory for
certain: to the stack, to a global of the same file outside the `.ext*` sections, to an internal
absolute address, or through a parameter that every caller sets to such a global.

`-finternal-pointers` says that pointers of unknown origin point into internal memory too. A pointer
that the function makes from an external address (0x200000 and up) or an `.ext*` object still counts
as external. A file that gets an external pointer from elsewhere must not be compiled with it, or
marks its loops with `#pragma no_vectorization`.

### Silicon anomalies

The compiler works around those of the Silicon Anomaly List NR003347G (revision 0.0) that its code
can meet: 09000018, 09000021 and 09000022 (crates/sharc-cc/src/silicon.rs). It never generates what
09000014, 09000015, 09000023 and 09000024 are about. Not covered, because they are up to the
program: the EMUCLK counters next to external accesses (09000019), instructions with a PM access in
code that runs from external memory while interrupts are on (09000020: start the handlers with
`FLUSH CACHE`), and the arbitration of the external port (09000025, no workaround). Hand-written and
inline assembly is not checked.

## ADSP-21489 (`-mcpu=adsp-21489`)

The calling convention and 214xx instruction set are those of the ADSP-2146x.

### Silicon anomalies of the ADSP-214xx

Which anomalies the compiler works around is a fact of each processor, in its description
(crates/sharc-isa/src/chip.rs). The ADSP-21467/21469 and the ADSP-21489 have the same three:
15000003, 15000004 and 15000010. For the former the source is ADI's list NR003870L (January 2018,
revisions 0.0 and 0.2). **That list was not read in full for this text**, only found by its
entries: whoever has it at hand should check its other rows against the audit below and the
revisions of 15000003. The audit is that of the ADSP-21489. The source for the following
complete audit is ADI's [ADSP-21483/21486/21487/21488/21489 Silicon Anomaly List,
NR004008L, revision L, January 2018][21489-anomalies]. Its summary has 17 entries (p. 2), all
present on revisions 0.2 and 0.3. Page 1 lists **only revision 0.2 for ADSP-21489**; 0.3 is for
ADSP-21486/21487. There is no silicon-revision switch: the targets always enable the
applicable workarounds, including in code placed in external memory.

| Anomaly | Source page | Compiler audit and disposition |
|---|---|---|
| 15000002 | 3 | Avoided by construction: `mir::MI::Rti` emits plain `RTI`, never `RTI(DB)` or `JUMP(CI)(DB)`. `frame` and the interrupt ABI above use that form. Hand-written exits are not checked. |
| 15000003 | 3 | Implemented in `silicon::separate`: insert an instruction between a possible external access and an IOP access. Absolute IOP addresses and volatile accesses through unknown non-stack pointers count as IOP. Such accesses are excluded from branch delay-slot filling (`silicon::slot_ok`). Branch entry labels and hardware-loop back edges are accounted for. |
| 15000004 | 4 | Implemented in `silicon::separate`: keep external data accesses out of the two instructions after explicit MODE1/2, MMASK, ASTATx/y and STKYx/y writes or `POP STS`. SIMD on/off expansion and filled effect-latency slots are accounted for. The first two loop instructions are conservatively protected against mode writes on back edges. SYSCTL and BRKCTL are also listed by ADI, but MIR has no such system-register operands; writes in start-up/assembly remain the author's responsibility. |
| 15000005 | 4 | Avoided by construction: compiler hardware loops load LCNTR through a data register (`MI::Do`); normal code has no memory-to-CURLCNTR/LADDR operation. System-register C builtins select a data-register value before writing LCNTR. Assembly that directly loads any of these registers must instead use a temporary data register or avoid DMA block conflicts. |
| 15000010 | 5 | Implemented in `silicon::pad_modifies`: enhanced immediate/register MODIFY with different source and destination is followed by a NOP unless the next instruction on every path is a plain one without the result; also when it ends a hardware loop (the end moves to the NOP). Such MODIFYs are excluded from branch delay-slot filling. In-place MODIFY needs no workaround. MIR has no enhanced BITREV form. |
| 15000012 | 5 | Avoided by construction: `mir::Cc` has no external FLAG conditions, so compiler-selected post-modify accesses cannot use them. Assembly must separate a FLAG-conditional post-modify from the next dependent index use by two NOPs. |
| 15000014 | 6 | Peripheral/PLL responsibility, not a compiler transform. ADI restricts MediaLB applicability to ADSP-2148xW (p. 1). DMA-driven MediaLB requires clock disable/re-enable integrated into the 15000020 sequence, in internal assembly with interrupts and active DMA disabled. No generic claim of PLL/MediaLB safety is made. |
| 15000018 | 7 | SPORT driver/link placement responsibility: all buffers and chaining TCBs for SPORT channels in one group must be wholly internal or wholly external under the documented concurrent-DMA conditions. The compiler does not know active SPORT groups or DMA descriptors and does not enforce this. |
| 15000020 | 8-11 | PLL/start-up responsibility. No compiler insertion: use ADI's staged bypass/divider programming model with the specified 16/4096-cycle waits, including its special SDCKR=4 case and the PLLM/INDIV/fVCO restriction on repeated programming. An optimizable empty C delay loop is not a valid timing guarantee. This audit does not certify board-specific clock code. |
| 15000021 | 11 | Debugger-only core-timer halt immediately before IDLE. ADI gives no workaround. Compiler code is not changed. |
| 15000023 | 12 | VISA-only: this compiler emits normal 48-bit code, not VISA. If VISA emission is added, first delay-slot three-column DM accesses after DAG2 indirect branches must be moved, for example to the second slot. This includes PX and IMDW data-register moves and potentially RFRAME. |
| 15000024 | 13 | VISA writes/boot responsibility: no VISA emission or self-modifying compiler sequence. A loader or application writing VISA code must drain the write FIFO using ADI's two safe writes in the same block or two cycles without any access to that block. This is not certified for arbitrary hand-written loaders. |
| 15000028 | 14 | Avoided by construction: the affected mixed internal/external Type-1a bundle must be followed by a branch on multiplier status; `mir::Cc` has no multiplier MS/MV conditions. Therefore no compiler-selected sequence meets all trigger conditions, and the unrelated 2137x MR-bundle split is deliberately not applied to 21489. Assembly needs a separating NOP or must avoid mixed memory targets. |
| 15000029 | 15 | UART driver responsibility: divisors 1/2 avoid the shortening; 3/4 with one stop bit require two stop bits for EIA-404 compliance; greater divisors require accounting for the 14-PCLK shortening. No compiler transform. |
| 15000030 | 15 | Board/reset responsibility: WDTRSTO is not reliable until WDT_CLKIN switches. No compiler transform. |
| 15000031 | 15 | Debugger responsibility: external-memory data breakpoints must use "any access", not read-only/write-only triggering. No compiler transform. |
| 15000033 | 16 | Avoided by construction: MIR has neither SF conditions nor bit-FIFO operations. Assembly using an SF-conditional external access needs an independent instruction after a possible SF update. |

The pass runs after final scheduling, packing, delay-slot filling and SIMD mode-slot filling
(`lib.rs::finish_function` pipeline), so later instruction motion cannot remove its separators.
Unknown non-stack pointers are potentially external, so it can insert NOPs for accesses that
eventually resolve internally; `-finternal-pointers` says that they are not (above), and the
globals of the same file outside the `.ext*` sections are internal. This does not disable
external SIMD. I6/I7 stack/frame accesses and known
internal absolute addresses remain internal. Correct placement of the stack in internal
memory is an ABI requirement, not something this pass proves.

**Limits:** raw/inline assembly, separately assembled run-time and loader code, debugger
configuration and peripheral sequencing are not inspected or rewritten. No silicon model or
simulator result proves intermittent physical-silicon errata absent. The dedicated
`crates/sharc-cc/tests/adsp21489_anomalies.rs` tests check the emitted MIR sequences and
target isolation; they are not a hardware qualification claim. In particular, implementing
VISA later, adding new condition codes, enhanced BITREV, or direct loop/system-register
memory loads requires revisiting the corresponding rows before enabling those features.

[21489-anomalies]: https://www.analog.com/media/en/dsp-documentation/integrated-circuit-anomalies/adsp-21483_21486_21487_21488_21489_sharc-anomaly.pdf

## SHARC+ (`-mcpu=adsp-2156x`)

The calling convention, register roles and frame layout are the same as on the ADSP-2146x
(word-addressed C, CHAR_BIT 32). Differences in the run-time library (libsharc-rt
`src/sharcplus/`):

* `crt0.s`: 32 interrupt vectors (SHARC+ Core Programming Reference "PRM" Table 4-46) in
  `.ivt` at the start of L1 block 0, activated with `CMMR_SYSCTL.IIVT`; the L1 instruction,
  DM and PM caches enabled at 128 Kbit each (`SHL1C_CFG`, PRM Table 33-2), whose areas
  `mem/adsp21569.mem` leaves free. Every interrupt pushes the status stack and `RTI` pops it
  (PRM 4-73..4-74), so the vectors do not `PUSH STS` and the dispatcher does not `POP STS`.
  `LIRPTL` does not exist; interrupts are masked in `IMASK` only.
* System interrupts arrive as core interrupt SECI (15): `sec.c` reads the source ID, acknowledges
  it, calls the handler installed with `sharc_install_sec_isr(sid, handler)` (which also enables
  the source for the SHARC core in `SEC_SCTL[sid]`) and ends it with `SEC_END` (HWR 6-18).
  `sharc_install_isr` still installs core-interrupt handlers (numbers of PRM Table 4-46).
* With `-fdouble64`, the compiler computes `double` `+`, `-`, `*`, comparisons and the
  conversions to and from `float` and `int` inline with the 64-bit float instructions on
  register pairs (sharc-cc `dp.rs`, ADR-TC-SHARCPLUS-DOUBLE); `__sharc_dadd`, `__sharc_dsub`,
  `__sharc_dmul`, `__sharc_f2d`, `__sharc_d2f`, `__sharc_i2d` and `__sharc_d2i` (`dp.s`)
  compute the same for hand-written code and the 2146x-scheduled builds of sharc-bench. The
  hardware flushes denormals (in comparisons too: a denormal compares equal to zero) and
  gives all ones for NaN inputs, unlike the IEEE soft double of the 2146x
  (docs/open-questions.md #sp-double). Division, square root, min/max and the 64-bit integer
  and fixed-point conversions stay in software. Arguments are passed as on the 2146x: a
  `double` in R4 (low) and R8 (high) or on the stack; the compiler moves it into a register
  pair where an operation needs one (a pair convention, R5:4/R9:8, is an open proposal in
  ADR-TC-SHARCPLUS-DOUBLE).
* C sees `__SHARC_PLUS__` and `__ADSP2156x__` defined.
