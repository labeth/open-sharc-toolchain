#!/bin/sh
# ENGMODEL-OWNER-UNIT: FU-TC-BENCH
# Starts a resumable bug-hunt campaign as a transient systemd user unit (README.md).
# Usage: run.sh UNIT OUTDIR BINDIR [hunt.py options...]
set -eu
[ $# -ge 3 ] || { echo "usage: run.sh UNIT OUTDIR BINDIR [hunt.py options]" >&2; exit 2; }
unit=$1 out=$2 bins=$3
shift 3
mkdir -p "$out"
here=$(cd "$(dirname "$0")" && pwd)
exec systemd-run --user --unit="$unit" --collect -p Nice=10 \
  --setenv=PATH="$HOME/.local/bin:/usr/bin:/bin" \
  -p StandardOutput="append:$out/log.txt" -p StandardError="append:$out/log.txt" \
  python3 "$here/hunt.py" --out "$out" --bins "$bins" "$@"
