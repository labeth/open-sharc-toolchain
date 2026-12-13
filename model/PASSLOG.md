# Model pass log

One entry per pass of the model agent: model changes, coverage per functional unit, the
provenance scan and the push.

## Pass 1 (2026-11-26)

- Model created (schema v2, tier prototype, strict requirement links): 10 functional units in
  4 groups (one per crate), 8 capabilities, 24 EARS requirements, 8 decisions (ADR-TC-001 own
  compiler infrastructure, ADR-TC-002 C first then a dataflow language, ADR-TC-003 ELF32 with
  private e_machine 0x9053, ADR-TC-004 own boot kernel, ADR-TC-005 MIT, ADR-TC-006 provenance,
  ADR-TC-007 ISA shared with the simulator, tier), 4 verification controls, 2 risks.
  `model/generate.sh` validates (0 errors) and regenerates `model/generated/`.
- The simulator model depends on this model's publication `public`
  (FU-SHARC depends on tc::FU-TC-ISA); local resolution through the workspace file.
- Coverage: sharc-isa (registers, conditions, compute fields, instruction forms, disassembly),
  sharc-obj (ELF32 objects); other crates are placeholders. 0 of 24 requirements linked from code.
- Provenance scan: clean.
- Push: main pushed after a clean scan.
- Push: CI workflow and SDK workspace entry pushed after a clean scan.

## Pass 2 (2026-11-26)

- Coverage per FU updated: sharc-as (PGR syntax, directives, relocations), cfront (parser and
  semantics to typed AST), sharc-cc (isel, allocation, frames, mirsim, simulator end-to-end tests
  passing), sir, ld/ldr in progress, binutils and libsharc-rt skeletons. Open questions: 8.
- New decision ADR-TC-008: own word-addressed C ABI (docs/abi.md).
- Worktrees: 3 agent branches, all merged.
- Provenance scan: clean (review hit 0x0008_C100 is the first address after the IVT, HWR).
- Licence policy ADR (MIT while no copyleft is needed; GPL-2.0-only excluded), deny.toml + CI deny job, docs/publication-blockers.md.

## Pass 3 (2026-11-27, overnight)

- Tier raised to product (foundation + security); repo-policy tests; third-party table; POA&M deferrals with reasons.

## Pass 4 (2026-11-27)

- Deferrals pruned from the trace (requirements now linked from tests leave POA&M); 0 errors at the product tier.
- CI green on main with deploy-key sibling checkouts (rust, deny, model).
- Provenance scan clean; commit-message and vendor-firmware wording checks added.

## Pass 5 (2026-11-27)

- Quiet pass: provenance scan clean, no stale branches, deferrals pruned from the trace; CI green on all five repositories.

## Pass 6 (2026-11-27)

- Quiet pass: scan clean, no new review hits, no stale branches, CI green on all five; deferrals pruned.

## Pass 7 (2026-11-27)

- Scan clean; one new wording item (armv7m PROGRESS) sent to its owner. Deferrals pruned.

## Pass 8 (2026-11-27)

- Quiet pass: scan clean, no new review hits, CI green on all five; deferrals pruned.

## Pass 9 (2026-11-27)

- Quiet pass: scan clean, no new review hits, CI green on all five; deferrals pruned.

## Pass 10 (2026-11-27)

- Quiet pass: scan clean, no new review hits, CI green on all five; deferrals pruned.

## Pass 11 (2026-11-27)

- Scan clean, no new review hits; simulator CI red on an adsp2146x fmt diff already fixed on main; deferrals pruned.

## Pass 12 (2026-11-27)

- Quiet pass: scan clean, no new review hits, CI green on all five; deferrals pruned.

## Pass 13 (2026-11-27)

- Scan clean, no new review hits, CI green; deferrals pruned.

## Pass 14 (2026-11-27)

- Quiet pass: scan clean, no new review hits, CI green on all five; deferrals pruned.

## Pass 15 (2026-11-27)

- Renders policy: model/generated/ no longer committed; CI uploads it as the artifact model-docs (ADR-*-MODEL-RENDERS). Publication-gate control added; docs written tonight referenced from their functional units. 0 errors.

## Pass 16 (2026-11-27)

- Scan, model refresh and push; see the summary sent to the coordinator. Model errors: 0.

## Pass 17 (2026-11-27)

- Scan, model refresh and push; see the summary sent to the coordinator. Model errors: 0.

## Pass 18 (2026-11-27)

- Scan, model refresh and push; see the summary sent to the coordinator. Model errors: 0.

## Pass 19 (2026-11-27)

- Scan, model refresh and push; see the summary sent to the coordinator. Model errors: 0.

## Pass 20 (2026-11-27)

- Scan, model refresh and push; see the summary sent to the coordinator. Model errors: 0.

## Pass 21 (2026-11-27)

- Scan, model refresh and push; see the summary sent to the coordinator. Model errors: 0.

## Pass 22 (2026-11-27)

- Scan, model refresh and push; see the summary sent to the coordinator. Model errors: 0.

## Pass 23 (2026-11-28)

- Scan, model refresh and push; see the summary sent to the coordinator. Model errors: 0.

## Pass 24 (2026-11-28)

- Scan, model refresh and push; see the summary sent to the coordinator. Model errors: 0.

## Pass 25 (2026-11-28)

- Scan, model refresh and push; see the summary sent to the coordinator. Model errors: 0.
- Local CI: ci-local open-sharc-toolchain 2b0bd1d: 4 pass (1 with an installer missing here), 2 fail, 0 skipped; FAILED: ci.yml:rust, ci.yml:coverage

## Pass 26 (2026-11-28)

- Scan, model refresh and push; see the summary sent to the coordinator. Model errors: 0.

## Pass 27 (2026-11-28)

- Scan, model refresh and push; see the summary sent to the coordinator. Model errors: 0.
