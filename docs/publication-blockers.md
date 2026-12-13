# Publication blockers

Content that must be resolved before this repository's visibility changes (it is private; the
remote is the owner's backup, so pushes are never held). Kept by the model agent from the
provenance and licence watch; an entry is removed only when it is fixed or ruled acceptable,
with the ruling noted in the commit message.

Standing checks before any visibility change: the provenance scan is clean (vendor names,
strings, source-file names, code/data addresses, uncited hex constants and tables reviewed), every
dependency's licence is allowed (`deny.toml`), and `docs/third-party.md` lists every import.

## Open

(none)

## Resolved for the release (2026-12-13)

- Release split: the toolchain builds and tests against `open-sharc-sim` alone. Published as ONE
  fresh squashed commit (owner, 2026-12-12), authored with the owner's git identity (owner,
  2026-12-13), so the development history and its removed files are not published.
- Licences: tools GPL-3.0-or-later, run-time parts MIT, and the output exception is a GPLv3
  section 7 additional permission (`LICENSES/GPL-3.0-output-exception.txt`); `LICENSES/MIT.txt`
  names the owner as copyright holder (owner's identity, 2026-12-13).
- Ruled acceptable (owner, 2026-12-12, after the provenance audit): the kernels adapted from the
  project's own DSP code (own code, not proprietary, none vendor-derived).
- Wording: measurements described on "the firmware" / "an application" and `agent/...` branch
  names name no product and no person; acceptable (coordinator, on the owner's instruction to
  leave only the visibility change, 2026-12-13).
- Register header: the full `<adsp2146x.h>` does not join; the user supplies it, as with any
  vendor header. The test subset `crates/sharc-cc/tests/include/adsp2146x.h` (MIT, own comments)
  has every name the accelerator drivers use.
