# sir-bounds: static bounds checking over sir

> **Six faults are known in `sir-bounds` that make it report an access as PROVEN-IN-BOUNDS although
> it can leave its object; no verdict of it is to be trusted alone.** It is a check that finds many
> mistakes, not a proof. Three of the six:
>
> 1. a loop that is entered from two places with different start pointers, for example by `goto`;
> 2. two loops in a row, the second of which goes on with the pointer and the counter of the first;
> 3. an index that is the sum of an unsigned counter and a value that can be negative, both known
>    only at run time. This writes `x[-1]` when bit 7 of `v` is clear:
>
>    ```c
>    int d = v & 128u ? -8 : -15;
>    unsigned i = 13u;
>    while (i > 0u) { i--; (x + 14)[i + d] = 3.0f; }
>    ```
>
> The first two are in every release up to v0.3.2. The other four were found in a development version
> that is not published; the releases were not tried with them yet. The second and the third occur
> in ordinary C code. The faults are being mended, and a test with random programs is being added.

Checks that every load and store of a program stays inside the object it points to, by
abstract interpretation of the program's `sir` (the compiler's middle language), and reports
each access as PROVEN-IN-BOUNDS, NEEDS-ASSUMPTION (with the assumption stated) or
POSSIBLE-OUT-OF-BOUNDS (with the call path of the context and the pointer's value).

    sir-bounds CONFIG [--baseline FILE] [--write-baseline FILE DATE] [--all] [--asm FILE.s ...]

The configuration (`config.rs` has the full syntax) names the C sources with their build
flags, the owned absolute memory (I/O registers, DDR2 arenas), the entry points, the
allocators, the contracts of assembly functions and the accepted assumptions.

## What is modelled

- Values: integers as exact small sets (up to 24 values) or intervals, each with an optional
  symbolic bound (`v <= n + c`, `v >= n + c`) relative to an unknown fixed number of an entry
  contract; pointers as a set of (region, offset range) plus null / unknown; circular-buffer
  pointers (base, length, and whether the pointer is known to stay in [B, B+L): PGR 6-21,
  |step| <= L keeps it there); floats and other data are not tracked.
- Linear relations (`linrel`): pointer induction variables `p = B + O + k*i` made by address
  strength reduction, solved over a loop's incoming edges; exact modulo 2^32, so an access
  through `p` uses the range of `i` at that point (refined by the loop test).
- Control flow: worklist in reverse post-order per function and call context; branch
  refinement on integer and pointer compares (through `conv`, `add`/`sub` of constants);
  widening at loop headers to thresholds (the function's constants, 0, ±2^k, 2^k-1) after the
  exact sets overflow.
- Interprocedural: top-down with up to 12 contexts per function (the abstract arguments; more
  calls merge into the last one with widening); indirect calls resolve through function
  pointers (unknown targets: every address-taken function of the same arity, noted).
- Memory: regions for globals (with their initialisers), stack slots per context, allocator
  results per call site and context, contract objects, objects of unknown size behind unknown
  arguments, and the absolute address spaces (checked against the owned ranges). The heap is
  flow-insensitive (each word holds the join of every value stored there and its initial
  value); it is valid as long as every store stays in its object, which is what is checked.
- Entries: `entry`, `entry-any` (unknown arguments: the report states the sizes they need),
  `entry-with` (argument objects of a given size, a constant or another argument's value),
  and `blockclass` (every block class of the firmware: state, channel arrays, event words per
  kind). Functions no entry reaches are analysed afterwards with unknown arguments against the
  final heap (their stores are not propagated); unreferenced local functions are dead and
  skipped; accesses no analysed context reaches are counted as unreachable.
- Assembly: functions defined in `.s` are seen only through their `asm` contract lines,
  checked at every call; `--asm` lists what each assembly function addresses (DAG accesses,
  symbols, circular buffers, I/O registers written, calls) next to its contract.
- Baseline: the accepted assumption uses (function | assumption) may only shrink.

## Not modelled

- No SMT solver (z3 is not trusted for 32-bit bit-vector queries here; see the coordinator's
  note); every result comes from the analysis itself.
- Uninitialised reads of stack slots (assumed written before read).
- Concurrency between interrupt handlers and the main loop (the heap is flow-insensitive, so
  values stored by a handler are seen everywhere, but atomicity is not checked).
- The backend: the analysis is of the optimised `sir`; machine code is checked by the
  compiler's own tests.

## Sources

SHARC Processor Programming Reference rev 2.4 (circular buffers, PGR 6-21); ADSP-21469 data
sheet (memory map: IOP registers 0x0-0x3FFFF); HWR chapters 2-3 (DMA parameter registers,
for the assembly inventory). Abstract interpretation: Cousot & Cousot 1977 (widening),
symbolic ranges as in Rugina & Rinard 2000.

## Tests

Unit tests per module; `tests/basic.rs`: counted loops and off-by-one, constants flowing into
callees, a masked delay line from an allocator, symbolic lengths, a wrapping count check
(`na < 1 + 3*cnt`), a ring index, absolute addresses against owned ranges, assembly contracts.
