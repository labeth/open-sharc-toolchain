# sir-tv

Translation validation of the `sir` optimiser: `validate(before, after)` proves that a
function computes the same after a pass as before it, or gives a concrete counterexample
replayed in `sir::Interp`. See `docs/translation-validation.md` for the method, the memory
model and its assumptions, and the verdicts (PROVEN, PROVEN-UP-TO-K, COUNTEREXAMPLE,
UNKNOWN). The driver integration (`sharc-cc -fvalidate`) lives in `sharc-cc-tv`.

Coverage: all `sir` instructions and terminators; loops by bounded unrolling (k = 4 by
default) and, for passes that keep the control-flow graph, an unbounded inductive proof at
the loop headers (`induct`); calls, volatile accesses and intrinsics as uninterpreted functions of the
memories and a world token; inlining with calls expanded one level.
Not covered: variadic functions; stack allocation inside loops; unbounded proofs of passes
that change the control-flow graph or need non-equality invariants.
