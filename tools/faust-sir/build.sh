#!/bin/bash
# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-BENCH
# Builds Faust 2.79.3 with the SIR backend (`faust -lang sir`), tools/faust-sir/README.md.
#
#   tools/faust-sir/build.sh [OUT]       (default OUT: target/faust-sir in the repository)
#
# Fetches Faust's sources at the pinned tag (a public, read-only git clone), checks the commit,
# applies patches/*.patch, copies src/ in as compiler/generator/sir, and builds the faust
# executable with the C, FIR and SIR backends (cmake, no LLVM; `-include cstdint` because Faust
# 2.79.3 uses uint64_t without it, which GCC 15 rejects). Also fetches faustlibraries at the
# commit Faust pins it to. Results:
#   OUT/bin/faust       the compiler
#   OUT/bin/faust-sir   the compiler with -I OUT/share/faust (its libraries)
# Environment: JOBS (make -j, default 2), FAUST_GIT (clone URL), DEV=1 (link src/ instead of
# copying it, for work on the backend).
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
OUT=$(mkdir -p "${1:-$ROOT/target/faust-sir}" && cd "${1:-$ROOT/target/faust-sir}" && pwd)
JOBS=${JOBS:-2}

. "$HERE/source.sh"

cmake -S "$SRC/build" -B "$OUT/build" -C "$HERE/cmake/backends.cmake" \
    -C "$HERE/cmake/targets.cmake" -DCMAKE_BUILD_TYPE=Release -DINCLUDE_LLVM=off \
    -DUSE_LLVM_CONFIG=off -DCMAKE_CXX_FLAGS="-include cstdint" > "$OUT/cmake.log"
make -C "$OUT/build" -j"$JOBS" faust > "$OUT/make.log" 2>&1 || {
    tail -40 "$OUT/make.log" >&2
    die "make failed (log: $OUT/make.log)"
}

mkdir -p "$OUT/bin" "$OUT/share"
exe=$(find "$OUT/build" "$SRC/build/bin" -type f -name faust -perm -u+x 2>/dev/null | head -1)
[ -n "$exe" ] || die "no faust executable in $OUT/build or $SRC/build/bin"
cp "$exe" "$OUT/bin/faust"
rm -rf "$OUT/share/faust"
cp -R "$SRC/libraries" "$OUT/share/faust"
# as Faust's install (build/CMakeLists.txt, FAUSTDSPLIBS): the old libraries flat beside the others
cp "$SRC"/libraries/old/*.lib "$OUT/share/faust/"
cat > "$OUT/bin/faust-sir" <<EOF
#!/bin/sh
exec "$OUT/bin/faust" -I "$OUT/share/faust" "\$@"
EOF
chmod +x "$OUT/bin/faust-sir"
"$OUT/bin/faust" --version | head -1
echo "built $OUT/bin/faust-sir"
