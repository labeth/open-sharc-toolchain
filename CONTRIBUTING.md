# Contributing

## Provenance (non-negotiable)

This toolchain is written only from public documentation:

- Analog Devices: SHARC Processor Programming Reference rev 2.4, ADSP-214xx Hardware Reference
  rev 1.1, ADSP-21467/21469 data sheet, the public loader manual; for SHARC+: SHARC+ Core
  Programming Reference rev 1.5 (cited as `PRM`), ADSP-2156x Hardware Reference, the
  ADSP-21562..21569 and ADSP-21593/SC594 data sheets, EE-447.
- Public standards: ELF (System V gABI), DWARF, ISO C11.

Never in this repository: vendor tools or their output (object files, libraries, headers,
linker description files, run-time sources), vendor firmware or anything derived from it, and
vendor symbol names. Compatibility with public syntax (instruction mnemonics and register names
as printed in the manuals) is fine.

Facts learnt by observing how the vendor's tools behave (results of their simulator, or the
layout of files they write) may be implemented, provided no vendor code, headers, libraries,
linker files, disassembly or copied tables enter this repository. Every such fact must be
marked in code and documentation as observed, naming the tool and version, and stating that it
is not in a public manual and not confirmed on hardware.

Every encoding or behaviour cites its manual page in a comment (e.g. `// PGR 10-12`).
Ambiguities go to `docs/open-questions.md` with the page.

## Dependencies and licences

- The tools are GPL-3.0-or-later; everything that ends up inside a user's program (libsharc-rt,
  cfront's built-in headers, default memory descriptions, the boot kernel, text pasted into
  generated code) is MIT and marked `SPDX-License-Identifier: MIT` (README, Licences;
  ADR-TC-LICENCE-GPL). A new file of that kind gets the MIT header too.
- Any dependency or third-party code under a licence compatible with GPL-3.0-or-later may be used
  in the tools when it gives a clear advantage: MIT, BSD, Apache-2.0 (with or without LLVM
  exception), ISC, zlib, Unicode, CC0, BSL-1.0, NCSA, MPL-2.0, LGPL-2.1/3.0, GPL-2.0-or-later and
  GPL-3.0 (`deny.toml`). Record it in `docs/third-party.md` (name, version, licence, source, why).
- The MIT run-time parts take only permissive third-party code, never GPL, LGPL or MPL code.
- GPL-2.0-only, AGPL (without a decision) and non-free code stay out.

## Conventions

- Rust stable, `cargo fmt`, `cargo clippy -D warnings`, `cargo test` green at every step.
- Every architectural choice with a reasonable alternative is a decision in `model/decisions.yml`
  (engineering model, `model/engmod.yml`).
- Comments hold durable reasons, not progress notes or dates.

## Searching the history

Commits 4175b9c, 8026cf1 and 03e474e of 25 December 2026 do not build alone, and others beside them
may not either: with `git bisect run`, let the script end with status 125 when the build fails, so
that the search skips them.
