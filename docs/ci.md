# Continuous integration

`.github/workflows/ci.yml` runs on every push to `main` and on pull requests, with
`permissions: contents: read`. Jobs:

| job | what |
|---|---|
| `clippy` | `cargo fmt --check` on this workspace's own packages (not the siblings' path dependencies), `cargo clippy --workspace --all-targets -- -D warnings`, and the same with `--all-features`, on Rust 1.94.0 (the toolchain the agents use; bump `RUST_VERSION` together with the local toolchain) |
| `test-build` | compiles every test of the workspace once with the Cargo profile `ci-test` (below) and archives them with `cargo nextest archive`; runs the doctests, which nextest does not |
| `test-shard` | one job per slice of the archived tests (`--partition slice:k/n`), all running at once; see below |
| `bench-release` | weekly and on manual dispatch: the `-ffast-math` and `-Os` benchmark budgets (`cargo test --release -p sharc-bench -- --ignored`) |
| `rust` (all tests passed) | the one check of the jobs above: fails when one of them failed, was cancelled or did not run |
| `deny` | `cargo deny check licenses bans sources` against `deny.toml` (this repository's licence allow-list) |
| `model` | builds the engineering-model-go CLIs at a pinned commit and runs `model/generate.sh` (validation at the model's tier) and uploads the rendered documentation as the artifact `model-docs` |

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
- **A time budget per test.** nextest reports a test running over a minute as SLOW and terminates
  it, failing, past the budget in `.config/nextest.toml`; a slow new test is noticed in the
  pull request that adds it, not when the suite hits the job limit. Each shard writes its slowest
  tests to the job summary (`scripts/ci-slowest.sh`) and uploads its JUnit report, the per-test
  durations to rebalance by.
- **Concurrency.** A newer push cancels a branch's running CI; on `main` every commit's run
  finishes (one more waits).

Locally: `cargo nextest run --cargo-profile ci-test` (or `cargo test --profile ci-test`) runs the
suite as CI does; `cargo nextest run --cargo-profile ci-test --partition slice:2/6` one slice.
`scripts/ci-local.sh clippy test-build test-shard` runs these jobs here, the slices one after the
other.

## Sibling repository

The workspace depends on the simulator `open-sharc-sim` by path (`../open-sharc-sim`, dev-only:
the tests run what the toolchain builds). Every job checks it out next to this repository with
`actions/checkout`.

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
