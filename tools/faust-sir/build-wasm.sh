#!/bin/bash
# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-FAUST-SIR
# Builds Faust 2.79.3 with the SIR, C and WebAssembly backends as a WebAssembly module for a web
# page (docs/wasm.md), from the source tree of build.sh.
#
#   tools/faust-sir/build-wasm.sh [OUT]      (default OUT: target/faust-wasm in the repository)
#
# Needs Emscripten's emcc on PATH (4.0.23 is the version used). Results in OUT/dist:
#   libfaust-wasm.mjs, libfaust-wasm.wasm   the compiler, with Faust's own JavaScript bindings
#   libfaust-wasm.data                      the pinned libraries (the .lib files)
#   faust.mjs                               the entry points for SIR, C and WebAssembly output
#   COPYING.txt, SOURCE.txt                 Faust's licence and the exact source of this build
# Ship all of them together: the compiler is under the LGPL (docs/third-party.md).
# Environment: JOBS (make -j, default 2), FAUST_GIT (clone URL).
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
OUT=$(mkdir -p "${1:-$ROOT/target/faust-wasm}" && cd "${1:-$ROOT/target/faust-wasm}" && pwd)
JOBS=${JOBS:-2}
command -v emcc > /dev/null || { echo "build-wasm: no emcc on PATH (Emscripten)" >&2; exit 1; }
. "$HERE/source.sh"

# EMCC selects Faust's code without threads and with the error text kept for JavaScript.
emcmake cmake -S "$SRC/build" -B "$OUT/build" -C "$HERE/cmake/backends.cmake" \
    -C "$HERE/cmake/targets.cmake" -C "$HERE/cmake/wasm.cmake" -DCMAKE_BUILD_TYPE=Release \
    -DINCLUDE_LLVM=off -DUSE_LLVM_CONFIG=off \
    -DCMAKE_CXX_FLAGS="-include cstdint -DEMCC" > "$OUT/cmake.log"
make -C "$OUT/build" -j"$JOBS" staticlib > "$OUT/make.log" 2>&1 || {
    tail -40 "$OUT/make.log" >&2
    die "make failed (log: $OUT/make.log)"
}

rm -rf "$OUT/share" "$OUT/dist"
mkdir -p "$OUT/share/faust" "$OUT/dist"
cp "$SRC"/libraries/*.lib "$SRC"/libraries/old/*.lib "$OUT/share/faust/"
inc=()
for d in "$SRC"/architecture "$SRC"/compiler $(find "$SRC/compiler" -type d); do inc+=("-I$d"); done
em++ -O3 -std=c++17 -include cstdint -DEMCC -DFAUST_LIB -DWASM_BUILD "${inc[@]}" \
    "$SRC"/compiler/generator/wasm/bindings/*.cpp "$SRC/build/lib/libfaust.a" \
    --bind --preload-file "$OUT/share@usr/share" -o "$OUT/dist/libfaust-wasm.mjs" \
    -sMODULARIZE=1 -sEXPORT_ES6=1 -sEXPORT_NAME=FaustModule -sDYNAMIC_EXECUTION=0 \
    -sALLOW_MEMORY_GROWTH=1 -sSTACK_SIZE=8MB -sDISABLE_EXCEPTION_CATCHING=1 \
    -sENVIRONMENT=web,worker,node -sEXPORTED_FUNCTIONS=_malloc,_free,_emscripten_stack_get_current,__emscripten_stack_restore \
    -sEXPORTED_RUNTIME_METHODS=FS,UTF8ToString,stringToUTF8
cp "$HERE/faust.mjs" "$SRC/COPYING.txt" "$OUT/dist/"
cat > "$OUT/dist/SOURCE.txt" << EOF
libfaust-wasm.wasm, .mjs and .data are the Faust compiler $FAUST_VERSION and its libraries
(LGPL-2.1-or-later, COPYING.txt; each library file states its own licence), built from
  $FAUST_GIT at commit $FAUST_COMMIT
  its submodule libraries at commit $(git -C "$SRC/libraries" rev-parse HEAD)
with the patches and the SIR backend of tools/faust-sir in open-sharc-toolchain
(commit $(git -C "$ROOT" rev-parse HEAD)), by tools/faust-sir/build-wasm.sh there with
  $(emcc --version | head -1)
EOF
ls -l "$OUT/dist"
