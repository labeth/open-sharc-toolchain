#!/bin/bash
# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-EMBED
# Builds the compiler, assembler, linker and WCET analyser as one WebAssembly module
# (crates/sharc-embed, docs/wasm.md).
#
#   tools/sharc-wasm/build.sh [OUT]      (default OUT: target/sharc-wasm in the repository)
#
# Result: OUT/sharc.wasm and OUT/sharc.mjs. Needs `rustup target add wasm32-unknown-unknown`.
# The module's own stack is 32 MB of its linear memory (the compiler is recursive).
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
OUT=$(mkdir -p "${1:-$ROOT/target/sharc-wasm}" && cd "${1:-$ROOT/target/sharc-wasm}" && pwd)
cd "$ROOT"
RUSTFLAGS="-C link-arg=-zstack-size=33554432" cargo rustc --quiet -p sharc-embed --lib \
    --crate-type cdylib --features exports --profile wasm --target wasm32-unknown-unknown
cp "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/wasm/sharc_embed.wasm" "$OUT/sharc.wasm"
cp tools/sharc-wasm/sharc.mjs "$OUT/sharc.mjs"
ls -l "$OUT/sharc.wasm"
