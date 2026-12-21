# repo-policy

Tests that check this repository against its own rules (`CONTRIBUTING.md`), run by `cargo test`
in CI. Owned by the model agent; functional unit `FU-TC-POLICY` in the engineering model.

| test | rule |
|---|---|
| `licence_fields` | the workspace licence is GPL-3.0-or-later and every crate inherits it, except the run-time crate libsharc-rt, which is MIT |
| `runtime_parts_mit` | every file that ends up inside a user's program (libsharc-rt, cfront's built-in headers, default memory descriptions, the boot kernel) is marked `SPDX-License-Identifier: MIT`, and `LICENSES/MIT.txt` exists |
| `dependencies_recorded` | every registry crate in `Cargo.lock` is listed in `docs/third-party.md` here or, when a sibling repository's path dependency brings it in, in that sibling's |
| `no_vendor_names` | no tracked text file contains a vendor or vendor-product name (checked by hash, so the names do not appear here either) |
| `no_firmware_or_content_files` | no tracked firmware images, vendor tool output, captures, impulse responses or build directories |
| `hardware_loop_check_not_disabled` | no build script, CI workflow or tool call switches off the hardware-loop restriction check, except a line naming a reviewed PGR exception |
| `only_the_release_job_writes`, `release_rust_is_ci_rust`, `packaged_tools_exist` | the release workflow: only its release job has `contents: write`, it builds with ci.yml's `RUST_VERSION`, and every tool it packages is a binary of the workspace (REQ-TC-1410) |
| `behaviour_files_cite_sources` | every source file of the modelling crates cites its source document (exempt list in the test, each with its reason) |

A failure names the file and the rule. Fix the file; change the rule only with the
coordinator.
