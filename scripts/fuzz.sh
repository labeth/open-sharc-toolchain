#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Run the cargo-fuzz targets in fuzz/ (nightly; docs/static-analysis.md).
#
#   scripts/fuzz.sh              every target for 60 s (the CI smoke run)
#   scripts/fuzz.sh 3600 elf     one target for an hour (a longer local run)
#
# The corpus grows in fuzz/corpus/<target> (not committed); fuzz/seeds.txt names directories of
# the repository's own test inputs that seed a target ("target dir"); fuzz/options.txt gives a
# target its own libFuzzer options ("target -max_len=65536"; the default is 4096). A crash is saved in
# fuzz/artifacts/<target>/; reproduce it with `cargo +nightly fuzz run <target> <file>`, then add
# it as a regression test next to the code and fix it.
set -eu
cd "$(dirname "$0")/../fuzz"
SECS=${1:-60}
[ $# -gt 0 ] && shift
TC=${FUZZ_TOOLCHAIN:-nightly}
TARGETS=${*:-$(cargo "+$TC" fuzz list)}
# The host triple, explicitly: a cargo-fuzz binary built for musl (as installed in CI) would
# otherwise default to the musl target, where the sanitizers do not work.
HOST=$(rustc "+$TC" -vV | sed -n 's/^host: //p')
fail=""
for t in $TARGETS; do
    mkdir -p "corpus/$t"
    seeds=$(awk -v t="$t" '$1 == t { print "../" $2 }' seeds.txt 2>/dev/null || true)
    opts=$(awk -v t="$t" '$1 == t { $1 = ""; print }' options.txt 2>/dev/null || true)
    echo "==> $t (${SECS}s)"
    # shellcheck disable=SC2086 # seed directories and options, one word each
    if ! nice cargo "+$TC" fuzz run -O --target "$HOST" "$t" "corpus/$t" $seeds -- \
        -max_total_time="$SECS" -max_len=4096 -rss_limit_mb=2048 -timeout=10 -print_final_stats=1 $opts; then
        fail="$fail $t"
    fi
done
if [ -n "$fail" ]; then
    echo "fuzz: crashes in:$fail (see fuzz/artifacts/)"
    exit 1
fi
echo "fuzz: no crashes"
