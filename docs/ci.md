# Continuous integration

`.github/workflows/ci.yml` runs on every push to `main` and on pull requests, with
`permissions: contents: read`. Jobs:

| job | what |
|---|---|
| `rust` | `cargo fmt --check` on this workspace's own packages (not the siblings' path dependencies), `cargo clippy --workspace --all-targets -- -D warnings`, `cargo test --workspace` on Rust 1.94.0 (the toolchain the agents use; bump `RUST_VERSION` together with the local toolchain). `cargo test` includes the sharc-bench cycle budgets of the default build (crates/sharc-bench/README.md), which need the host C compiler `cc` for the x86 oracle; a missing compiler fails the test. Weekly and on manual dispatch the job also runs the `-ffast-math` and `-Os` budgets (`cargo test --release -p sharc-bench -- --ignored`) |
| `deny` | `cargo deny check licenses bans sources` against `deny.toml` (this repository's licence allow-list) |
| `model` | builds the engineering-model-go CLIs at a pinned commit and runs `model/generate.sh` (validation at the model's tier) and uploads the rendered documentation as the artifact `model-docs` |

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
