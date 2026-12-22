# sir: typed SSA IR for SHARC DSP code

`sir` is the compiler's intermediate representation: typed SSA with block parameters, a text
format, a verifier, IR optimisations and a reference interpreter whose results define the
semantics that compiled code must reproduce bit for bit.

## What is modelled

- Types: `i1`, `i32`, `u32`, `i64`, `u64`, `q31` (signed 1.31 fract), `uq32` (0.32),
  `f32` (SHARC single: denormals flushed, tiny results flushed after rounding), `f40`
  (40-bit extended; two words in memory, `load.al`/`store.al`/`stack.al` when the address is
  even), `n40` (the one memory word of a native 40-bit object, a `wide` global: loaded,
  stored and converted to and from `f40`, nothing else; docs/abi.md), `f64` (IEEE binary64, software), `acc` (80-bit MR accumulator),
  `ptr.dm`/`ptr.pm` (word addresses in the two data spaces), `circ.dm`/`circ.pm`
  (circular-buffer pointers: pointer, base, length), `v2i32`/`v2u32`/`v2q31`/`v2f32`
  (two lanes for PEx/PEy SIMD).
- Operations: integer/fract/float arithmetic with explicit `.sat` and `.rnd` flags,
  compares (ordered float semantics), conversions with defined results for every allowed
  pair (`interp::convert`), bit casts, loads/stores (`.vol` for volatile), pointer
  arithmetic, circular-buffer post-modify (PGR 6-22), multiply-accumulate (`acc.mac.<fmt>`,
  `acc.sat`, `acc.rnd`, `acc.get`), vector build/extract, calls, intrinsics.
- `arith`: bit-exact SHARC arithmetic from the Programming Reference: fixed ALU with
  ALUSAT, float add/sub/mul with both rounding modes and both boundaries, FIX/TRUNC/FLOAT
  (with scale), RND, SCALB, MIN/MAX/CLIP/COPYSIGN, shifter ops, the 80-bit multiplier
  (all `(mod1)` formats, SAT, RND, MR part access), plus the definitions of operations
  the hardware lacks (division, square root: correctly rounded in the SHARC float format;
  integer division conventions for zero divisors).
- `opt`: mem2reg (Cytron et al.), constant folding, branch folding, DCE, unreachable-block
  removal, inlining, LICM, address strength reduction, complete unrolling of tiny loops,
  per-block redundant load elimination (`load_cse`: root + constant offset, other roots may
  alias), `/` and `%` by constant powers of two as shifts and masks (`div_pow2`), `(i + c) %
  P` wraparound counters (`rem_counters`); mem2reg also promotes locals used for type
  punning (unions, pointer casts) by inserting bitcasts. Scalar promotion of loop memory
  (`promote_loop_memory`): a one-word location at a loop-invariant address (root + constant
  offset) that every other access of a call-free loop provably misses (same root and other
  words, or pointers into different objects: globals or stack slots, followed through
  block parameters; C11 6.5.6p8) is loaded once before the loop, kept in a register and
  written back at the (dedicated) exits; constants of the entry block are merged. Struct
  state (`f->ic1`) and invariant fields stay in registers when the struct and the other
  streams are distinct objects; through unrelated pointer parameters nothing is assumed.
- Loop versioning on a reloaded trip bound (`version_loop_bounds`): `for (k = k0; k <
  *A; k++)` whose stores that may hit `*A` all go through pointers stepped by a positive
  constant gets an entry test (with `N = *A`, `n = N - k0 < 2^20`: `A` outside every store
  range `[P0 + min, P0 + (n - 1) step + max]`, or `n <= 0`) choosing a copy with the bound `N`
  (a counted loop for the backend) over the original (biquad cascade `k < s->nsec`). The
  same versioning protects promotion candidates of a loop with an invariant bound whose
  other accesses go through induction pointers (unrelated pointer parameters such as
  `svf_run(svf_t *f, const float *in, float *o, int n)`): one span check per struct root and
  pointer, then promotion in the copy may assume them disjoint (run again after strength
  reduction, which makes the induction pointers).
- `Module::asm`: file-scope assembly (C `asm("...")` at file scope), emitted verbatim after
  the functions; text form `asm "line"` (no `"` inside).

- `div.fast` (f32): the PGR 11-41 sequence `RECIPS` + two Newton-Raphson steps
  (`arith::fdiv_fast`), at most 3 ulp from correct rounding with the modelled seed table
  (4 for any table of the documented 8-bit accuracy); the `RECIPS` seed is the model the
  `sharc` simulator uses too (docs/open-questions.md item 12).

- `add.fast`/`sub.fast` (f32, `-ffast-math`): reassociable additions. The interpreter
  evaluates them in program order (as without `.fast`); the backend may split reductions
  through them into partial sums, so compiled results then differ in rounding only
  (bound: sharc-cc `tests/fast_math.rs`).

Not modelled: status flags (the IR has none), pipeline effects, `RSQRTS` seeds.

## Sources

SHARC Processor Programming Reference rev 2.4 (cited as PGR page numbers in the code).
Ambiguities: `docs/open-questions.md`, compiler section.

## Tests

Unit tests per module, `tests/basic.rs` (text round trip, verifier rejections, DSP ops, 200 000
random float operations against IEEE where both agree by definition), and the
cross-checks against the simulator in `crates/sharc-cc/tests/arith_vs_sim.rs`.
