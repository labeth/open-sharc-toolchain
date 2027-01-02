# Continuous integration

`.github/workflows/ci.yml` runs on every push to `main` and on pull requests, with
`permissions: contents: read`. Jobs:

| job | what |
|---|---|
| `clippy` | `cargo fmt --check` on this workspace's own packages (not the siblings' path dependencies), `cargo clippy --workspace --all-targets -- -D warnings`, and the same with `--all-features`, on Rust 1.94.0 (the toolchain the agents use; bump `RUST_VERSION` together with the local toolchain) |
| `test-build` | compiles every test of the workspace once with the Cargo profile `ci-test` (below) and archives them with `cargo nextest archive`; runs the doctests, which nextest does not |
| `test-shard` | one job per slice of the archived tests (`--partition slice:k/n`), all running at once; see below |
| `wasm` | builds the toolchain and Faust as WebAssembly modules and compares what they write with the native tools, byte for byte (docs/wasm.md); Faust's module is kept in the cache until its sources change |
| `cxx` | builds the C++ front end with the oldest and the newest LLVM it supports (18 from Ubuntu, 23 from apt.llvm.org) and runs its tests in the simulator (tools/sharc-cxx/README.md) |
| `bench-release` | weekly and on manual dispatch: the `-ffast-math` and `-Os` benchmark budgets (`cargo test --release -p sharc-bench -- --ignored`), the long proofs of division, square root and the 40-bit library, and the random programs of `loop_table`, `meeting_pointers` and `volatile_order` (below) |
| `deny` | `cargo deny check` (advisories, licences, bans, sources) against `deny.toml` (this repository's licence allow-list), and `check licenses` for every other workspace with a tracked `Cargo.lock` (`fuzz/`) |
| `model` | builds the engineering-model-go CLIs at a pinned commit and runs `model/generate.sh` (validation at the model's tier) and uploads the rendered documentation as the artifact `model-docs` |
| `lint`, `quint`, `fuzz`, `kani` | the remaining `scripts/lint.sh` steps; the Quint models (run per push, run and verify weekly); weekly the fuzzing smoke run and the Kani proofs (docs/static-analysis.md) |
| `coverage-build`, `coverage-shard`, `coverage` | weekly and on manual dispatch: line coverage per crate, a report in the job summary, not a gate; built and sharded like the tests (below) |
| `rust` (all tests passed) | the one check of a run: every job above but coverage passed (below) |

`.github/workflows/corpus.yml` runs weekly and on manual dispatch: `sharc-cc-tv` validates every
pass on the full corpus, the benchmarks and the run-time library, one job for each source and
option set, six at a time (`scripts/corpus-run.sh`). A counterexample fails the
job, and so does an unconfirmed difference. A run stops after 60 minutes; that is not a failure,
and its last line tells what was decided until then.

## Random programs: new ones weekly, fixed ones by hand

The weekly run of `bench-release` takes the numbers of its random programs from the run's number, so
each week searches where no run did. A run started by hand takes fixed numbers: 30,000 functions of
`meeting_pointers` from 18400000 (the range in which a run found the loops that load a word ahead of a
changed bound), 20 tables of `loop_table` from 18400 and 150 functions of `volatile_order` from 5100000.
Such a run decides about one commit, before a release or a merge: it tells whether that commit is worse
than the one before, and a search with new numbers could fail for a fault that every earlier commit has
too. What a search finds becomes a test of its own, and its number stands in `FOUND` of
`crates/sharc-cc/tests/meeting_pointers.rs`, which every push runs.

## Tests: built once, run in shards (ADR-TC-CI-SHARDS)

`cargo test` runs one test binary at a time and the slowest end-to-end tests (the compiler and the
simulator on a small C program) take 25 to 80 minutes each unoptimised; on 2026-12-13 the single
test job hit GitHub's 6-hour job limit. Now:

- **One build.** `test-build` compiles the tests with the profile `ci-test` (Cargo.toml): the dev
  profile at `opt-level = 2`, with `debug-assertions` and `overflow-checks` on, so every check of
  a debug build stays (`--release` would drop them), and without debug info, which keeps the
  archive small. The compiler's output does not depend on how the host compiled the compiler, so
  golden files, listings and cycle budgets compare the same. Its cache (`rust-cache`, key
  `ci-test`) holds the dependencies.
- **n shards.** `test-shard` downloads the archive (an artifact kept one day) and runs slice k of
  n with nextest's profile `ci` (`.config/nextest.toml`): every test in its own process, as many at
  once as the runner has vCPUs (4 on a public repository's standard runner), every test run even
  after a failure. n is the length of the `shard` list in the workflow; nextest deals the tests
  round-robin in order, so the tests of one binary, often of similar cost, spread over the slices.
- **Slowest first.** nextest deals the tests out without knowing their durations, so the
  slowest tests (from the shards' JUnit reports) get a priority in `.config/nextest.toml` and start
  first in their slice: a slice takes about as long as its slowest test or a quarter of its
  test-minutes, whichever is more. On 2026-12-13 the suite was 1174 tests and 160 test-minutes;
  one test, `sharc-cc-tv::slotfill filled_code_validates`, took 26 minutes (cvc5 queries running
  into the per-query solver timeout) and so set the length of the run: about 7 minutes of build,
  then about 30 of tests. More slices do not make a run shorter while that test is the longest.
- **A time budget per test.** nextest reports a test running over a minute as SLOW and terminates
  it, failing, past the budget in `.config/nextest.toml`: 25 minutes, about three times the
  longest test but the one above, which has its own budget of 75. A slow new test is noticed in
  the pull request that adds it, not when the suite hits the job limit. Each shard writes its
  slowest tests to the job summary (`scripts/ci-slowest.sh`) and uploads its JUnit report, the
  per-test durations to rebalance and to set the priorities and budgets by.
- **Nothing skipped unseen.** A test that needs a solver, Faust, MPFR or another tool asks
  `repo_policy::needs::have`, which names a missing one. With `SHARC_TEST_REQUIRE=1`, which the
  workflow sets for every job, the test then fails; without it, it passes and has checked
  nothing. So set it in a local run whose result counts. `test-build` builds Faust with the SIR
  backend (cached by the content of `tools/faust-sir`) into the archive; the shards install the
  solvers and MPFR. `scripts/lint.sh` keeps to
  the same variable for its tools. The policy test `needs` finds a test that skips on its own.
- **Coverage (weekly).** `coverage-build` builds the same tests with the profile `ci-test`,
  instrumented (`cargo llvm-cov show-env`), into a second archive; `coverage-shard` runs its
  slices with nextest's profile `coverage` (four times the time budgets; twice as many slices), every process of a test
  binary writing into a few raw profiles (`LLVM_PROFILE_FILE` with `%4m`, no `%p`), merged per
  slice with `llvm-profdata`; `coverage` merges the slices' profiles and writes
  `cargo llvm-cov report --summary-only` to the job summary. A test failing there is a warning:
  the tests' verdict is `test-shard`'s.
- **Concurrency.** A newer push cancels a branch's running CI; on `main` every commit's run
  finishes (one more waits).
- **One check.** The job `rust`, named *all tests passed*, needs every job of the run but the
  coverage report and lists their results in its summary. The per-push jobs must pass on every
  event. The weekly jobs (`bench-release`, `fuzz`, `kani`; the list `WEEKLY` in the job) must pass
  on the schedule and on manual dispatch and are skipped otherwise; a job that failed, was
  cancelled or did not run when it should have fails the check. So a push, a pull request, the
  weekly run and a dispatch each have one result, and a red weekly run is red in this check too.

Locally: `cargo nextest run --cargo-profile ci-test` (or `cargo test --profile ci-test`) runs the
suite as CI does; `cargo nextest run --cargo-profile ci-test --partition slice:2/6` one slice.
`scripts/ci-local.sh clippy test-build test-shard` runs these jobs here, the slices one after the
other.

## Releases (`.github/workflows/release.yml`, REQ-TC-1410)

A tag `v*` (or a manual dispatch naming a tag) runs the release workflow, with
`permissions: contents: read` but for its last job:

- **tested**: before a release, `scripts/release-tested.sh` asks whether ci.yml ended with success
  for exactly this commit, and with the simulator commit of `SIM_REF` (each run that passes keeps
  the one it used as the artifact `simulator`, for 90 days); checks that the tag is `v` plus the
  workspace version and that `docs/releases/<tag>.md` exists.
- **build**, once each for Linux, macOS and Windows on x86-64 and on ARM: builds the user-facing
  tools (`--release --locked`, Rust `RUST_VERSION` as in ci.yml) against open-sharc-sim at
  `SIM_REF`, a full commit pinned in the workflow (a dispatch may pass `sim_ref`); packages
  `open-sharc-toolchain-<tag>-<system>.tar.gz`, for Windows `.zip` (`bin/` with the stripped tools,
  README.md, LICENSE, LICENSES/, `docs/releases/INSTALL` as `INSTALL`, the notes as
  `RELEASE-NOTES.md`); the directories of the build computer are mapped to `/src` and `/cargo`, and
  `scripts/build-paths.sh check` ends the job if a file to be packed still holds one; unpacks the
  archive outside the checkout, builds the README's first program with it and runs it in the
  simulator, on both processors (smoke test); compiles the kernels of `crates/sharc-cc/tests/bench`
  for every processor at `-O2` and `-Os` and keeps the sums of the results.
- **compare**: ends the run unless every system compiled the same as x86-64 Linux, byte for byte:
  the tests of ci.yml run there. Writes `SHA256SUMS` and uploads all as the artifact `release`.
- **release** (on a tag push, or a dispatch with `publish`): the only job with
  `contents: write`; `gh release create <tag>` with the archives and `SHA256SUMS`, the notes
  from `docs/releases/<tag>.md`.

Every encoding of a function of the 40-bit library (`exhaustive_sweep` with `SHARC_LIBM40_STEP=1`)
takes days of one core for each function. No job runs that; the weekly one takes every 65 537th.

A dispatch without `publish` is the dry run to make before tagging: it needs no tag, builds the
commit it was dispatched on and stops after **compare**.

The tools need no files of the source tree at run time: the run-time library, the built-in C
headers, the memory descriptions and the boot kernel are compiled into them, and `sharc-build`
runs the `sharc-cc` next to itself. To release: write `docs/releases/<tag>.md`, set the
workspace version, move `SIM_REF` to the simulator commit CI tested, merge, wait until ci.yml has
passed for that commit of `main`, then tag it.

## Sibling repository

The workspace depends on the simulator `open-sharc-sim` by path (`../open-sharc-sim`, dev-only:
the tests run what the toolchain builds). Jobs that need it check out
`labeth/open-sharc-sim` at the commit `SIM_REF` names (one in each workflow, the same) next to
this repository with `actions/checkout`. The test shard instead checks out the exact simulator
commit recorded by its test build; a release may name another one when dispatched by hand.

Credentials are not persisted in the checkouts (`persist-credentials: false`). Cargo builds are
cached with `Swatinem/rust-cache`.

## Per push, weekly, and locally (2026-11-28)

To save Actions minutes, pushes and pull requests run lint, unit tests, policy, licences and the
model. The heavy jobs (miri, fuzz, coverage, the formal and memory-safety checks, the full DSP
test set, where this repository has them) run on the weekly schedule and on manual dispatch
(`workflow_dispatch`). `scripts/ci-local.sh` runs every job of the workflows on this machine, one
at a time under the memory cap, with the sibling repository checked out next to this one; while
Actions is unavailable its result is the CI status of a commit (model/PASSLOG.md). The policy test
`workflow_files_parse` fails if a workflow file is not valid YAML, because GitHub then runs nothing.
