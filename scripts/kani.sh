#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# Run the Kani proofs of every crate that has harnesses (crates/*/src/kani_proofs.rs) and record
# each run with engkani record in model/generated/kani/results.json (ADR-TC-KANI), which is
# committed: the trace counts a requirement as proved only from a current passing record.
#
#   scripts/kani.sh                    every crate with harnesses
#   scripts/kani.sh sharc-isa          only these crates
#
# Needs cargo-kani 0.68.0 (cargo install --locked kani-verifier --version 0.68.0; cargo kani setup)
# and engkani of the EMG_COMMIT in .github/workflows/ci.yml on PATH or in ~/.local/bin or ~/go/bin.
# Harnesses run one at a time (cargo kani's default). Exit 1 when a harness fails (it is recorded).
set -euo pipefail
cd "$(dirname "$0")/.."
PATH="$HOME/.local/bin:$HOME/go/bin:$PATH"
if [ $# -gt 0 ]; then
    crates=("$@")
else
    mapfile -t crates < <(git ls-files 'crates/*/src/kani_proofs.rs' | cut -d/ -f2 | sort -u)
fi
logs=$(mktemp -d)
trap 'rm -rf "$logs"' EXIT
rc=0
for c in "${crates[@]}"; do
    echo "== $c"
    (cd "crates/$c" && cargo kani --output-format terse) >"$logs/$c.log" 2>&1 || rc=1
    grep -E '^(Checking harness|VERIFICATION|Complete)' "$logs/$c.log" || tail -20 "$logs/$c.log"
    engkani record --model model/engmod.yml --crate "crates/$c" --log "$logs/$c.log" || rc=1
done
exit $rc
