# open-sharc-toolchain

An open-source toolchain for Analog Devices SHARC DSPs (first target: ADSP-2146x): assembler,
linker, boot-stream builder, and a compiler (C first, then a DSP dataflow language), written in
Rust from public documentation. See `docs/architecture.md`. Licences: below.

## Licences

- **The tools are GPL-3.0-or-later** (`LICENSE`): the compiler, assembler, linker, boot-stream
  builder, analysers, the in-toolchain simulators, tests and scripts.
- **Everything that ends up inside a user's program is MIT** (`LICENSES/MIT.txt`), so a product
  built with the toolchain is never bound by the GPL. Each such file says
  `SPDX-License-Identifier: MIT`:
  - `crates/libsharc-rt` (the run-time library: start-up code and interrupt dispatch, helpers,
    libm, DSP library, SHARC+ support);
  - `crates/cfront/src/headers.rs` (the compiler's built-in C headers);
  - `crates/sharc-ld/mem/*.mem` (default memory descriptions);
  - `crates/sharc-ldr/kernel/spi_slave.s` (the boot kernel written into every boot stream);
  - the prelude and harness texts that `scripts/faust/faust2sharc.py` and
    `scripts/faust/difftest.py` paste into generated C (marked in those scripts).
- **Output exception** (`LICENSES/GPL-3.0-output-exception.txt`, an additional permission under
  GPLv3 section 7, in the manner of Bison's parser-skeleton exception): the GPL covers the tools,
  not what they produce. The source, assembly, object code, executables and boot streams the tools
  generate from your input, including any of the tools' own code they copy into it, may be used
  under terms of your choice, together with the MIT run-time parts linked into them
  (ADR-TC-LICENCE-GPL).
- Third-party code keeps its own licence (`docs/third-party.md`). GPL-3.0-compatible copyleft code
  may enter the tools, never the run-time parts.
