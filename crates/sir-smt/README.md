# sir-smt

The meaning of `sir` operations as SMT terms, and the solvers that decide them. Used by
`sir-tv` (translation validation) and by the e-graph rule proofs.

- `term`: hash-consed terms (Bool, bit-vectors up to 128 bits, word memories) with constant
  folding and local simplifications; SMT-LIB2 printer.
- `sem`: every pure `sir` instruction, bit-exact with `sir::interp`/`sir::arith`: integer,
  fractional (q31/uq32 multiply with rounding and saturation), 64-bit, accumulator (80-bit
  MAC, round, saturate, extract), circular-buffer, vector, pointer, compare and integer and
  fractional conversions; float compare, negate, absolute value, min/max, copysign and clip
  at the bit level (denormal flush, NaN to all ones). Rounding float arithmetic and float
  conversions are uninterpreted functions unless the operands are constants (then
  `eval_pure` computes them). Memory word layout of every type (`to_words`/`from_words`).
- `blast`: own bit-blaster (Tseitin CNF), lazy Ackermann reduction of memories and
  uninterpreted functions.
- `solver::check`: two legs that must agree on `unsat`: the bit-blaster with `z3 -dimacs`
  (z3 as a pure SAT solver) and `cvc5` on SMT-LIB2. z3's own SMT front end is not trusted
  (the Fedora 4.15.8 build is unsound on bit-vectors: test `known_bad_z3_query`;
  ADR-TC-017). `SIR_SMT_SOLVERS`, `SIR_SMT_Z3`, `SIR_SMT_CVC5`, `SIR_SMT_DUMP`.

Tests compare every encoded operation with the interpreter on random and edge operands
(through the term evaluator, and through both solvers on a sample).

Not covered: exact rounding float arithmetic (add, mul, div, sqrt, conversions), soft
double arithmetic other than sign operations.
