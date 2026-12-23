#!/bin/bash
# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-FAUST-SIR
# Builds Faust 2.79.3 with the SIR, C and WebAssembly backends as a WebAssembly module for a web
# page (docs/wasm.md), from the source tree of build.sh.
#
#   tools/faust-sir/build-wasm.sh [OUT]      (default OUT: target/faust-wasm in the repository)
#
# Needs Emscripten's emcc (4.0.23 is the version used) and node on PATH, and the native Faust of
# build.sh from the same sources, built by GCC. The module is delivered only if both write the
# same for the bench programs and all of Faust's examples (test.mjs). Results in OUT/dist:
#   libfaust-wasm.mjs, libfaust-wasm.wasm   the compiler, with Faust's own JavaScript bindings
#   libfaust-wasm.data                      the pinned libraries (the .lib files)
#   faust.mjs                               the entry points for SIR, C and WebAssembly output
#   COPYING.txt, SOURCE.txt                 Faust's licence and the exact source of this build
# Ship all of them together: the compiler is under the LGPL (docs/third-party.md).
# Environment: JOBS (make -j, default 2), FAUST_GIT (clone URL), FAUST_SIR (the native Faust,
# default target/faust-sir/bin/faust-sir), FAUST_PROGRAMS (more directories with programs to
# compare, with ':' between them: your own library of programs, before a new Faust or a changed
# patch is used for it).
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
OUT=$(mkdir -p "${1:-$ROOT/target/faust-wasm}" && cd "${1:-$ROOT/target/faust-wasm}" && pwd)
JOBS=${JOBS:-2}
FAUST_SIR=${FAUST_SIR:-$ROOT/target/faust-sir/bin/faust-sir}
. "$HERE/source.sh"
command -v emcc > /dev/null || die "no emcc on PATH (Emscripten)"
command -v node > /dev/null || die "no node on PATH"
[ -x "$FAUST_SIR" ] || die "no native Faust at $FAUST_SIR (build.sh)"
# Emscripten is clang: two builds by clang would agree whatever a call's arguments do.
if grep -aq 'clang version' "$(dirname "$FAUST_SIR")/faust"; then
    die "$FAUST_SIR is built by clang; the comparison needs GCC (delete build/ to change the compiler)"
fi

# EMCC selects Faust's code without threads and with the error text kept for JavaScript.
emcmake cmake -S "$SRC/build" -B "$OUT/build" -C "$HERE/cmake/backends.cmake" \
    -C "$HERE/cmake/targets.cmake" -C "$HERE/cmake/wasm.cmake" -DCMAKE_BUILD_TYPE=Release \
    -DINCLUDE_LLVM=off -DUSE_LLVM_CONFIG=off \
    -DCMAKE_CXX_FLAGS="-include cstdint -DEMCC" > "$OUT/cmake.log"
make -C "$OUT/build" -j"$JOBS" staticlib > "$OUT/make.log" 2>&1 || {
    tail -40 "$OUT/make.log" >&2
    die "make failed (log: $OUT/make.log)"
}

rm -rf "$OUT/share" "$OUT/dist" "$OUT/unchecked"
mkdir -p "$OUT/share/faust" "$OUT/unchecked"
cp "$SRC"/libraries/*.lib "$SRC"/libraries/old/*.lib "$OUT/share/faust/"
inc=()
for d in "$SRC"/architecture "$SRC"/compiler $(find "$SRC/compiler" -type d); do inc+=("-I$d"); done
em++ -O3 -std=c++17 -include cstdint -DEMCC -DFAUST_LIB -DWASM_BUILD "${inc[@]}" \
    "$SRC"/compiler/generator/wasm/bindings/*.cpp "$SRC/build/lib/libfaust.a" \
    --bind --preload-file "$OUT/share@usr/share" -o "$OUT/unchecked/libfaust-wasm.mjs" \
    -sMODULARIZE=1 -sEXPORT_ES6=1 -sEXPORT_NAME=FaustModule -sDYNAMIC_EXECUTION=0 \
    -sALLOW_MEMORY_GROWTH=1 -sSTACK_SIZE=8MB -sDISABLE_EXCEPTION_CATCHING=1 \
    -sENVIRONMENT=web,worker,node \
    -sEXPORTED_FUNCTIONS=_malloc,_free,_emscripten_stack_get_current,__emscripten_stack_restore \
    -sEXPORTED_RUNTIME_METHODS=FS,UTF8ToString,stringToUTF8
cp "$HERE/faust.mjs" "$SRC/COPYING.txt" "$OUT/unchecked/"
cat > "$OUT/unchecked/SOURCE.txt" << EOF
libfaust-wasm.wasm, .mjs and .data are the Faust compiler $FAUST_VERSION and its libraries
(LGPL-2.1-or-later, COPYING.txt; each library file states its own licence), built from
  $FAUST_GIT at commit $FAUST_COMMIT
  its submodule libraries at commit $(git -C "$SRC/libraries" rev-parse HEAD)
with the patches and the SIR backend of tools/faust-sir in open-sharc-toolchain
(commit $(git -C "$ROOT" rev-parse HEAD)), by tools/faust-sir/build-wasm.sh there with
  $(emcc --version | head -1)
EOF
FAUST_WASM="$OUT/unchecked" FAUST_SIR="$FAUST_SIR" \
    FAUST_PROGRAMS="$SRC/examples:${FAUST_PROGRAMS:-}" \
    node --test --test-reporter=tap "$HERE/test.mjs" > "$OUT/test.log" || {
    grep -A25 '^not ok' "$OUT/test.log" >&2
    die "the page's Faust and $FAUST_SIR differ (log: $OUT/test.log; README.md, Upgrading Faust)"
}
mv "$OUT/unchecked" "$OUT/dist"
ls -l "$OUT/dist"
