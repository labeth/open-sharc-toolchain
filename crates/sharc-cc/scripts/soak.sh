#!/bin/sh
# ENGMODEL-OWNER-UNIT: FU-TC-CC
# Long random-program soak of sharc-cc (crates/sharc-cc/tests/random.rs): IR programs
# against the sir interpreter and mirsim, and compiled programs against the `sharc`
# simulator, at -O2, -Os and -ffast-math, every build through the hardware-loop verifier
# (loopcheck.rs) and sharc-as's loop checks. Parallel over chunks of seeds; resumable (a
# chunk with a result file is skipped); writes a summary (with the toolchain and simulator
# commits); exits non-zero on any failure. Refuses to start (exit 3) when the simulator and
# sir::arith disagree on the RECIPS seed model (arith_vs_sim preflight).
#
#   crates/sharc-cc/scripts/soak.sh [-j JOBS] [-o OUTDIR] [-m "O2 Os fast"]
#                                   [-i IR_FIRST:IR_COUNT] [-s SIM_FIRST:SIM_COUNT] [-c CHUNK]
#
# Defaults: all cores, OUTDIR target/soak/COMMITS (the toolchain's and the simulator's, so that no
# result counts for another compiler; with uncommitted changes -o has to name one), modes "O2 Os fast", IR seeds 0:100000, simulator
# seeds 5000:5000, chunk 2000 IR seeds (100 simulator seeds). A failing chunk's log names
# the seed (`seed N failed`); rerun one seed with
#   SHARC_CC_MODE=Os SHARC_CC_SEED0=N SHARC_CC_SEEDS=1 cargo test --release -p sharc-cc --test random
# (or SHARC_CC_SIM_SEED0=N SHARC_CC_SIM_SEEDS=1 ... random_programs_agree_in_simulator).
set -eu

run_one() {
    kind=$1; mode=$2; first=$3; count=$4
    tag="$kind-$mode-$first-$count"
    res="$OUT/$tag.result"
    [ -f "$res" ] && return 0
    log="$OUT/$tag.log"
    if [ "$kind" = ir ]; then
        env SHARC_CC_MODE="$mode" SHARC_CC_SEED0="$first" SHARC_CC_SEEDS="$count" \
            "$BIN" --exact random_programs_agree > "$log" 2>&1 && st=ok || st=FAIL
    else
        env SHARC_CC_MODE="$mode" SHARC_CC_SIM_SEED0="$first" SHARC_CC_SIM_SEEDS="$count" \
            "$BIN" --exact random_programs_agree_in_simulator > "$log" 2>&1 && st=ok || st=FAIL
    fi
    seed=$(grep -o 'seed [0-9]*' "$log" | head -1 || true)
    echo "$st $tag $seed" > "$res"
    [ "$st" = ok ] && rm -f "$log"
    return 0
}
# One job (the script re-enters itself per job, from xargs).
if [ "${SOAK_ONE:-}" = 1 ]; then
    run_one "$@"
    exit 0
fi


JOBS=$(nproc 2>/dev/null || echo 4)
OUT=
MODES="O2 Os fast"
IR=0:100000
SIM=5000:5000
CHUNK=2000
while getopts j:o:m:i:s:c: opt; do
    case $opt in
    j) JOBS=$OPTARG ;;
    o) OUT=$OPTARG ;;
    m) MODES=$OPTARG ;;
    i) IR=$OPTARG ;;
    s) SIM=$OPTARG ;;
    c) CHUNK=$OPTARG ;;
    *) exit 2 ;;
    esac
done
ROOT=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$ROOT"
TARGET=${CARGO_TARGET_DIR:-$ROOT/target}
# The simulator this soak runs against (the sibling checkout the random test is built with).
SIMDIR=$ROOT/../open-sharc-sim
revision() {
    printf %s "$(git -C "$1" rev-parse --short HEAD)"
    [ -z "$(git -C "$1" status --porcelain --untracked-files=no)" ] || printf '+dirty'
}
REV=$(revision "$ROOT")
SIMREV=$(revision "$SIMDIR")
if [ -z "$OUT" ]; then
    case "$REV $SIMREV" in
    *+dirty*) echo "soak: uncommitted changes: name a new folder with -o" >&2; exit 2 ;;
    esac
    OUT=$TARGET/soak/$REV-$SIMREV
fi
mkdir -p "$OUT"

# Build the test binary once and find it.
BIN=$(cargo test --release -p sharc-cc --test random --no-run --message-format=json 2>/dev/null |
    sed -n 's/.*"executable":"\([^"]*random[^"]*\)".*/\1/p' | tail -1)
[ -x "$BIN" ] || { echo "soak: cannot build the random test binary" >&2; exit 2; }

# Preflight: the simulator and sir::arith must share the RECIPS seed model (sharc_isa::seed;
# the toolchain's random programs use div.fast). A skewed pair (e.g. a simulator from before
# the shared model) would report wrong results for every program with a fast division, so the
# soak refuses to start instead. SOAK_NO_PREFLIGHT=1 skips it (debugging only).
if [ -z "${SOAK_NO_PREFLIGHT:-}" ]; then
    if ! cargo test -q --release -p sharc-cc --test arith_vs_sim recips_and_fast_division \
        > "$OUT/preflight.log" 2>&1; then
        echo "soak: the simulator ($SIMREV) and sir::arith disagree on RECIPS / fast division" >&2
        echo "soak: (different seed models: update the simulator or the toolchain); $OUT/preflight.log" >&2
        exit 3
    fi
fi

IR0=${IR%%:*}; IRN=${IR##*:}
SIM0=${SIM%%:*}; SIMN=${SIM##*:}
SCHUNK=$((CHUNK / 20))
[ "$SCHUNK" -ge 1 ] || SCHUNK=1

# Job list: "kind mode first count".
JOBLIST="$OUT/jobs.txt"
: > "$JOBLIST"
for m in $MODES; do
    s=$IR0
    while [ "$s" -lt $((IR0 + IRN)) ]; do
        n=$CHUNK; [ $((s + n)) -le $((IR0 + IRN)) ] || n=$((IR0 + IRN - s))
        echo "ir $m $s $n" >> "$JOBLIST"; s=$((s + n))
    done
    s=$SIM0
    while [ "$s" -lt $((SIM0 + SIMN)) ]; do
        n=$SCHUNK; [ $((s + n)) -le $((SIM0 + SIMN)) ] || n=$((SIM0 + SIMN - s))
        echo "sim $m $s $n" >> "$JOBLIST"; s=$((s + n))
    done
done

SELF=$(cd "$(dirname "$0")" && pwd)/$(basename "$0")
xargs -P "$JOBS" -L 1 env SOAK_ONE=1 OUT="$OUT" BIN="$BIN" sh "$SELF" < "$JOBLIST"

SUM="$OUT/summary.txt"
total=$(wc -l < "$JOBLIST")
done_n=$(cat "$OUT"/*.result 2>/dev/null | wc -l)
fails=$(cat "$OUT"/*.result 2>/dev/null | grep -c '^FAIL' || true)
{
    echo "sharc-cc soak $(date -u +%Y-%m-%dT%H:%M:%SZ) at $REV, simulator $SIMREV"
    echo "modes: $MODES; IR seeds $IR; simulator seeds $SIM; chunks $total, finished $done_n, failed $fails"
    grep -h '^FAIL' "$OUT"/*.result 2>/dev/null || true
} > "$SUM"
cat "$SUM"
[ "$fails" = 0 ] && [ "$done_n" = "$total" ]
