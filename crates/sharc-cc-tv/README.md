# sharc-cc-tv

`sharc-cc` with translation validation: the same driver (`sharc_cc::driver::run`) with a
`sharc_cc::hooks::PassObserver` registered under the flag `validate`. With `-fvalidate`
(or `SHARC_CC_VALIDATE=1` / `SHARC_CC_TV=1`) every `sir` optimisation pass and the machine-IR
layout steps `fill_delay_slots` and `finish_loops` are checked; a counterexample fails the
compilation and writes a test case. Method, model and limits: `docs/translation-validation.md`.

Environment: `SIR_TV_K` (loop bound, 4), `SIR_TV_TIMEOUT_MS` (per query, 30000),
`SIR_TV_STRICT=unconfirmed` or `1` (UNCONFIRMED, or UNKNOWN as well, fails too), `SIR_TV_REPORT=<file>` (per-pass table),
`SIR_TV_VERBOSE=1`, `SIR_TV_OUT=<dir>` (test cases; default `$TMPDIR/sir-tv-failures`),
`SIR_TV_DUMP=<pass>:<function>|all` (write the before/after case anyway). A test case is a
`.sir` module with the function before the pass and a `.after.sir` with it after; check it
again with `cargo run -p sir-tv --example check_files before.sir after.sir <function>`.

Tests: `tests/inject.rs` (both historical miscompiles re-introduced through
`sharc_cc::hooks::inject` are reported as counterexamples), `tests/corpus.rs` (one benchmark by
default; `--ignored` for benchmarks, libsharc-rt and the extra source
directories in `SIR_TV_CORPUS_DIRS` (include directories in `SIR_TV_CORPUS_INCLUDES`) at -O2,
-Os and -O2 -ffast-math).

Solvers: z3 (as a SAT solver) and cvc5 on the PATH; without them the sir-level checks give
UNKNOWN and the tests skip (`SHARC_TEST_REQUIRE=1` makes that a failure, as in CI).
