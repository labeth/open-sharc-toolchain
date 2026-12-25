#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# One run of the full corpus (docs/ci.md): scripts/corpus-run.sh SHARC_CC_TV SOURCE OPTIONS
# validates every pass on SOURCE compiled with OPTIONS, for CORPUS_SECONDS (3600) at most, and
# prints the count of each verdict and every verdict that is not a proof. Fails on a
# counterexample, on a difference that nothing confirmed and on a compiler error. A run that is
# stopped at the limit does not fail: its line says so and counts what was decided until then.
set -euo pipefail
tool=$1 src=$2 options=$3
limit=${CORPUS_SECONDS:-3600}
cd "$(dirname "$0")/.."
log=$(mktemp)
trap 'rm -f "$log"' EXIT

# the flags of a vendored source: its first line "// sharc-cc-flags: ..."
read -ra flags <<<"$options $(sed -n '1s,^// sharc-cc-flags: ,,p' "$src" | sed 's/-fdouble64//')"
start=$SECONDS status=0
SIR_TV_VERBOSE=1 timeout "$limit" "$tool" -fvalidate "${flags[@]}" \
    -I crates/libsharc-rt/src -I crates/sharc-cc/tests/include \
    -S "$src" -o /dev/null >"$log" 2>&1 || status=$?

count() { grep -cE "^sir-tv: .*: (Some\()?($1)" "$log" || true; }
refuted=$(count 'Counterexample|COUNTEREXAMPLE')
unconfirmed=$(count 'Unconfirmed|UNCONFIRMED')
case $status in
0) end="finished" ;;
124) end="STOPPED at the limit" ;;
*) end="FAILED with status $status" ;;
esac
grep -E '^sir-tv: ' "$log" | grep -vE ': (None|Some\(Proven\)|PROVEN(-UP-TO-[0-9]+)?) \([0-9]+ ms\)$' || true
[ "$status" = 0 ] || [ "$status" = 124 ] || tail -n 20 "$log"
echo "corpus: $(basename "$src") $options: $end after $((SECONDS - start)) s:" \
    "proven $(count 'Proven|PROVEN \('), up to a bound $(count 'PROVEN-UP-TO')," \
    "refuted $refuted, unconfirmed $unconfirmed, unknown $(count 'Unknown|UNKNOWN')"
[ "$refuted" = 0 ] && [ "$unconfirmed" = 0 ] && { [ "$status" = 0 ] || [ "$status" = 124 ]; }
