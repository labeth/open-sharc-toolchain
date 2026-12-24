# Static analysis

Every check below runs in CI and locally with one command. Run it before merging to `main`:

    scripts/lint.sh               # everything
    scripts/lint.sh clippy ratchet   # only some steps

A tool that is not installed is skipped locally with a note; CI (`SHARC_TEST_REQUIRE=1`) treats a missing
tool as an error. Install the tools once:

    cargo install --locked cargo-deny cargo-machete@0.9.1 typos-cli@1.40.0 cargo-llvm-cov cargo-fuzz
    pip install --user ruff
    go install github.com/rhysd/actionlint/cmd/actionlint@v1.7.7
    rustup toolchain install nightly-2026-11-26 -c miri,rust-src,llvm-tools-preview

(typos-cli and cargo-machete are pinned to the last releases that build with the project's Rust
1.94.)

## What runs

| Step (`lint.sh`) | Tool | Gate | Configuration |
|---|---|---|---|
| `fmt` | rustfmt | yes | defaults |
| `clippy` | clippy, `-D warnings`, all targets | yes | `[workspace.lints]` in `Cargo.toml`, `clippy.toml` |
| `nostd` | clippy for crates that are also built for another target | yes | `NOSTD` in `scripts/lint.sh` |
| `ratchet` | clippy with the lints main is not yet clean for, counted per crate | counts may not rise | `lint-ratchet.toml` |
| `deny` | cargo-deny: advisories, licences, bans, sources | yes | `deny.toml` |
| `machete` | cargo-machete: unused dependencies | yes | `machete-allow.txt` |
| `typos` | typos: spelling in code, comments and docs | yes | `typos.toml` |
| `shell` | shellcheck `--severity=warning` on tracked `*.sh` | yes | |
| `python` | ruff on tracked `*.py` | yes | `ruff.toml` |
| `actions` | actionlint on `.github/workflows` | yes | |
| `records` | `scripts/check-records.py`: the hashes in the records of the Kani proofs and Quint models against the sources; runs no proof | yes | |
| `c` | C: host compile with `-Wall -Wextra -Wconversion -Werror`, clang-tidy, cppcheck | yes | `scripts/c-check.sh`, `.clang-tidy` |

CI also runs, in their own jobs: Miri (`scripts/miri.sh`, nightly), a fuzzing smoke run
(`scripts/fuzz.sh`, nightly, 60 s per target) and a coverage report (`cargo llvm-cov`, report
only, not a gate). Not every repository has every step; the section at the end lists what applies
here.

In this repository CI also runs Kani proofs (job `kani`, weekly and on dispatch: `scripts/kani.sh`
runs `cargo kani` 0.68 per crate with harnesses in `src/kani_proofs.rs` and records the runs with
`engkani record` in the committed `model/generated/kani/results.json`; ADR-TC-KANI) and code health
in the `model` job (`enghealth scan --fail-on-error` and `enghealth baseline write --check` at the
model's tier, `enghealth check` against the base revision on pull requests; the accepted debt is
`model/health-baseline.json`, ADR-TC-HEALTH-BASELINE). After fixing a health finding, rewrite the
baseline in the same commit (`enghealth baseline write --model model/engmod.yml`); after changing a
crate with harnesses, run `scripts/kani.sh <crate>` and commit the record.

### Rust lints

`[workspace.lints]` in the root `Cargo.toml` holds the enforced set; every member crate opts in
with `[lints] workspace = true` (generated crates such as the PACs do not). The set:

- `unsafe_op_in_unsafe_fn` (deny), `clippy::missing_safety_doc` (deny), and the raw-pointer cast
  lints (`ptr_as_ptr`, `ptr_cast_constness`, `borrow_as_ptr`, `as_ptr_cast_mut`,
  `transmute_ptr_to_ptr`), `mem_forget`: unsafe hygiene.
- `unused_qualifications`, `dbg_macro`, `todo`: leftovers.
- A pedantic subset chosen for likely bugs and costly copies, not style: `checked_conversions`,
  `invalid_upcast_comparisons`, `mut_mut`, `ref_option_ref`, `same_functions_in_if_condition`,
  `trait_duplication_in_bounds`, `zero_sized_map_values`, `copy_iterator`,
  `no_effect_underscore_binding`, `implicit_clone`, `inconsistent_struct_constructor`,
  `large_stack_arrays`, `large_types_passed_by_value`, `manual_assert`.

Blanket `clippy::pedantic` is not enabled: most of its lints are style and would bury the useful
ones.

### The ratchet

`lint-ratchet.toml` lists lints we want but main is not yet clean for (for example
`clippy::undocumented_unsafe_blocks`, `missing_debug_implementations`, the truncating-cast lints in
register models, `indexing_slicing` / `arithmetic_side_effects` in parsers of outside input), each
with the date it was added, the reason, the crates it applies to, and the number of findings per
crate. `scripts/lint-ratchet.py` fails when a count rises, or a crate without a baseline gets a
finding. When you fix findings, lower the baselines:

    python3 scripts/lint-ratchet.py --update     # then commit lint-ratchet.toml

A lint whose counts all reach zero moves into `[workspace.lints]` and out of the ratchet.

## Suppressing a finding

Fix the finding if you can. If it is a false positive or the code is right as written, suppress it
at the smallest scope, always with a reason:

- Rust: `#[expect(clippy::cast_possible_truncation, reason = "the field is 12 bits wide (PGR 9-12)")]`
  on the item or statement. Prefer `expect` to `allow`: it warns when the suppression is no longer
  needed.
- `unsafe`: write `// SAFETY: ...` above the block, saying why every requirement of the operation
  holds.
- cargo-deny: an `ignore` entry in `deny.toml` with `reason` (and the date).
- cargo-machete: a line `crate dependency  # reason, date` in `machete-allow.txt` (for example
  a dependency used only through a feature, or whose library name differs from the package name).
- typos: a word in `typos.toml` `[default.extend-words]` (register names, identifiers).
- shellcheck: `# shellcheck disable=SC2086 # reason` on the line before.
- ruff: `# noqa: S108  reason` on the line.
- C (clang-tidy): `// NOLINT(check-name): reason` on the line, or `NOLINTNEXTLINE`.
- C (cppcheck): `// cppcheck-suppress checkId ; reason` on the line before.

Never suppress a whole crate or file to get CI green: add the lint to the ratchet instead.

## In this repository

- Workspace: `.` (all crates), clippy with default and with all features.
- `nostd` checks `sharc-embed`, the compiler for a web page, for `wasm32-unknown-unknown`
  (docs/wasm.md); there are no embedded targets. The C sources here are test inputs of the compiler
  (`crates/cfront/tests/corpus`, `crates/sharc-cc/tests/bench`) and the run-time library, built
  by `sharc-cc` itself; they are not checked as host C.
- Assembly: `sharc-loopcheck` checks hardware-loop rules in the tests of the tools.
- Ratchet: `missing_debug_implementations` (all crates); `cast_possible_truncation` and
  `cast_sign_loss` in the encoders (`sharc-isa`, `sharc-obj`, `sharc-ldr`); `indexing_slicing`
  and `arithmetic_side_effects` in `sharc-obj` (it reads object files from outside).
- Fuzzing (`fuzz/`, `scripts/fuzz.sh`): the assembler, the C front end, the ELF reader, the
  instruction decoder and sir-smt's solver-output readers.
- No Miri: CI has no Miri job here, and there is no `scripts/miri.sh`.
