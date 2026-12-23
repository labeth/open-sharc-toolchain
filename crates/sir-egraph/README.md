# sir-egraph

Equality saturation on `sir` (the toolchain's SSA IR) with the `egg` e-graph library, a
curated rule set whose every rule is proven by an SMT solver, and extraction for size
(`-Os`) or cycles (`-O2`). Enabled in sharc-cc by `-fegraph` (or `SHARC_CC_EGRAPH=1`); off
by default. Diagnostics: `SIR_EGRAPH_SKIP=prefix,...` leaves rule families out,
`SIR_EGRAPH_FN=f,g` / `SIR_EGRAPH_BLOCKS=i,j` limit the pass to some functions or blocks
(used to find a rewrite that costs cycles).

## What it does

* Per basic block, the pure instructions (no side effects; not `load`, `stack`, `const`)
  become an e-graph. Loads, stores, calls, intrinsics, block parameters and terminators
  stay where they are; values they define are leaves usable only after their definition.
* Constant folding happens in the e-graph analysis with the interpreter's own arithmetic
  (`sir::interp::eval_pure`; `ptradd`/`ptrdiff` as `Interp::exec` evaluates them).
* Rules (`src/rules.rs`): wrapping integer algebra, bitwise identities and De Morgan,
  constant shifts and multiply by powers of two, compare/select simplification and
  select-to-min/max/abs/clip, saturating and 1.31 fractional identities (multiply by -1.0
  and by 2^-k), pointer arithmetic, conversion and bit-cast round trips. No float rules:
  SHARC float operations flush denormals and map every NaN to all ones, so the usual
  identities are false (even `-(-x) = x`).
* Extraction (`src/cost.rs`) models sharc-cc's instruction selection: immediate operands
  (shift amounts, `+1`/`-1`, MODIFY offsets), multi-instruction lowerings (saturation,
  unsigned min/max, i1 materialisation), and for cycles a discount for ALU and multiplier
  work (they pair in multifunction instructions) over the shifter. A block is replaced only
  when the model says it got strictly cheaper. Ties prefer the original code, so the
  output is deterministic (egg's `deterministic` feature, no time limits).

## Soundness

* `tests/proofs.rs`: every rule instance is type-checked, every node is accepted by sir's
  verifier, its guard is satisfiable, and `guard -> lhs = rhs` is proven for all operand
  values. A rule without a proof fails the test.
* `tests/semantics.rs`: the SMT encoding of each operation equals the interpreter on
  boundary and random operands.
* `tests/equiv.rs`: random functions interpreted before and after the pass agree.
* `tests/proofs_two_solvers.rs`: the proof that counts. Both sides of every rule are built
  with `sir_smt::sem::pure` (the semantics the translation validator uses) and proven by
  `sir_smt::solver`: sir-smt's own bit-blaster with z3 as a pure SAT solver, and cvc5; a
  rule passes only when both answer `unsat`. `tests/proofs.rs` (this crate's own encoding,
  cvc5) and `tests/semantics.rs` (that encoding against the interpreter) are cross-checks.
* z3's word-level rewriter is unsound in the installed 4.15.8 (it mis-folds `bvneg` of
  constants with the top bit set, also inside its `bit-blast` tactic), so z3 is never used
  as an SMT solver; every proof run first checks the solver on known-bad queries.
* Rules whose proof needs multiplier algebra (associativity and distributivity of `mul`,
  `x * -1`, the q31 `x * -1.0` family) are not in the catalogue: cvc5 proves them, the SAT
  leg times out on 32- and 80-bit multipliers, and a rule needs both.
* The tests skip when no solver is on PATH, unless `SHARC_TEST_REQUIRE=1` (CI) makes that fail.

## Sources

Semantics: `sir::arith` and `sir::interp` (themselves from the SHARC Programming
Reference); egg 0.10 (MIT).
