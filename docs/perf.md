# Compiler performance (simulator cycles)

Measured with `cargo test -p sharc-cc --test dsp_sim bench -- --nocapture`: each kernel from
`crates/libsharc-rt/src/dsp.c` compiled by sharc-cc, run in the `sharc` simulator (cycles
include stalls), minus an empty `main`. Lower is better. Every row is produced by code that
passes the differential tests (sir interpreter vs mirsim vs the simulator).

| step | FIR fract 64x16 | biquad float 64x4 | FFT float 64 |
|---|---|---|---|
| initial backend (instructions, not cycles) | 51 256 | 19 190 | 31 776 |
| + mem2reg fix, loop constant hoisting, `Rn = Rx + 1`, `DM(Mx, Ix)`, accumulator spilling, hardware DO loops | 42 953 cycles (41.9/tap) | 11 210 (43.8/section) | 25 647 (133.6/butterfly) |
| + compute/dual-move packing (multifunction types 1, 3, 4, 5) | 38 118 (37.2/tap) | 10 186 (39.8/section) | 24 432 (127.2/butterfly) |
| + in-place loop-carried accumulators, dead block-parameter removal | 22 583 (22.1/tap) | 8 511 (33.2/section) | 20 753 (108.1/butterfly) |
| + address strength reduction (pointer induction variables, post-modify `DM(Ix, 1)`), in-place loop updates, LICM, dead DO counters; FIR kernel rewritten branch-free | 9 758 (9.5/tap; inner loop 3 instructions/tap) | 7 553 (29.5/section) | 20 122 (104.8/butterfly) |
| + modulo scheduling of DO-loop bodies, multiplier/ALU multifunction bundles, type 1 dual moves through the constant M registers, short loops without NOP padding, `acc.zero` for `0.0k`, inlining of small functions, `u32` and negated-index strength reduction | 7 755 (7.6/tap; inner loop 2 instructions/tap, both operands in DM) | 7 617 (29.8/section) | 20 026 (104.3/butterfly) |
| + copy coalescing (block-parameter and accumulator copies), scaled-index strength reduction (`c + 5 * s`), modulo scheduling with eviction (Rau's IMS), base-register offsets adjusted across the pointer step, memory disambiguation by base and offset | 6 445 (6.3/tap) | 6 019 (23.5/section) | 19 657 (102.4/butterfly) |

Dot products with one operand in PM (`crates/sharc-cc/tests/dsp_sim.rs` `bench_kernels`,
256 taps, `x` in DM block 1, `h` in PM block 2; the kernel is one multifunction instruction,
`F12 = F1 * F4, F8 = F8 + F12, R1 = DM(I4, M6), R4 = PM(I12, M14)` or
`MRB = MRB + R1 * R2 (SSF), R1 = DM(I4, M6), R2 = PM(I12, M14)`):

| step | float `s += x[k] * h[k]` | fract `__builtin_mac` |
|---|---|---|
| modulo scheduling + multifunction (before: `float __pm h[N]` was placed in DM, so DM and PM hit one block, +1 stall per tap) | 540 (2.11/tap) | 555 (2.17/tap) |
| + `__pm` arrays placed in PM data (cfront: the qualifier of the element type) | 280 (1.09/tap) | 295 (1.15/tap) |

User kernels after copy coalescing, scaled strength reduction and IMS: biquad cascade 7 142,
bq_block 3 586, SVF 25 514, FIR 36 619, node mix 39 816, LSTM 1 428 256, WaveNet
4 532 771, partitioned conv 127 611. The biquad loops are not pipelined: coefficient and
state pointers may alias in C, so each state store orders the next section's loads.

After SIMD vectorisation of element-wise loops and complete unrolling of loops of at most 4
iterations: biquad cascade 7 106, bq_block 3 486, SVF 25 518, FIR 34 503 (2.1/tap), node mix
37 392 (its `accumulate` runs in PEx/PEy; the gain ramp and crossfade carry a float
recurrence and stay scalar), LSTM 1 428 230, WaveNet 4 526 815, conv 127 604.

After the faster correctly rounded `__sharc_fdiv` (float reciprocal estimate, exact integer
remainder correction; about 230 cycles per call including the call, was about 450): node mix
27 504, LSTM 887 073 (25.5 per gate MAC), WaveNet 3 399 502 (25.5 per MAC); the others
unchanged.

With `-ffast-math` (`SHARC_CC_BENCH_FAST=1`: `float` division as RECIPS + two Newton
steps inline, at most 3 ulp, still bit-exact against the interpreter): node mix 20 014,
LSTM 347 543 (10.0 per gate MAC), WaveNet 3 683 110 (27.7 per MAC); the others unchanged.

User kernels (table below, `bench_users`) after modulo scheduling and inlining: biquad cascade 7 142,
bq_block 4 234 (u32 index strength-reduced), SVF 31 515 (inlined), FIR 36 619 (2.2/tap,
was 8.2), node mix 43 691, LSTM 1 626 890, WaveNet 4 749 485, partitioned conv 127 167.

Next steps (in order): pointer induction variables with post-modify addressing, compute +
dual-move packing, SIMD for 2-lane vectors, modulo scheduling. Hand-written SHARC FIR inner
loops reach 1 cycle per tap (PGR multifunction compute with dual moves): that is the target.

## Benchmark harness: accepted cycles

`crates/sharc-bench` (README.md there) runs every kernel below in the simulator. It checks the
results bit for bit against the `sir` interpreter and against an x86 build of the same C
(default and `-Os` builds). It checks `-ffast-math` builds against the interpreter within 1e-4.
`cargo test` fails when a kernel's cycles or stack accesses exceed the accepted value below by
more than 5 %.

The table is generated from `crates/sharc-bench/budgets.toml` by
`cargo run -p sharc-bench --release -- --update-budgets`, and a test fails when the two differ.
It shows simulator cycles of `bench_run()` (stalls included) and the instructions of it that
access the stack. The first twelve rows are the kernels of the sections below; the
`kernels/` rows are the research kernel set, the clean-room piano kernels and the math-library
kernels (libm and its fast tier, docs/libm.md). The sections
after this one are the history of individual optimisation steps. Their `cargo test -p sharc-cc
--test bench_users` commands now correspond to `cargo test -p sharc-bench -- --nocapture`, which
runs the same kernels with the same checks and gives the same cycles; `SHARC_CC_BENCH_FAST=1` and
`SHARC_CC_BENCH_OS=1` correspond to `sharc-bench --all --set fast` and `--set Os`.

<!-- bench:begin -->
| kernel | file | -O2 cycles | per inner-loop unit | -O2 stack accesses | -ffast-math cycles | -Os cycles |
|---|---|---|---|---|---|---|
| biquad cascade (struct), 32 samples x 8 sections | `biquad_cascade.c` | 1 574 | 6.1 per section | 46 | 1 574 | 6 978 |
| bq_block (locals), 8 filters x 32 samples | `bq_block.c` | 1 622 | 6.3 per sample | 27 | 1 622 | 3 309 |
| SVF tick, 16 voices x 32 samples | `svf_voices.c` | 6 526 | 12.7 per voice-sample | 27 | 6 526 | 39 460 |
| FIR float, 32 samples x 512 taps | `fir_cab.c` | 17 116 | 1.0 per tap | 17 | 17 122 | 34 238 |
| FIR float, 32 samples x 512 taps, coefficients in PM | `fir_cab_pm.c` | 8 924 | 0.5 per tap | 17 | 8 930 | 17 888 |
| graph node: gain ramp + crossfade + accumulate, 24 nodes x 32 | `node_mix.c` | 8 825 | 11.5 per node-sample | 37 | 7 182 | 17 104 |
| LSTM H=16, 32 samples | `lstm_cell.c` | 183 564 | 5.3 per gate MAC | 4 651 | 165 780 | 438 590 |
| WaveNet C=16 K=3, 4 layers x 32 frames | `wavenet_layers.c` | 468 788 | 3.5 per MAC | 21 803 | 430 933 | 1 905 971 |
| partitioned conv complex MAC, 64 partitions x 34 bins | `conv_cmac.c` | 17 264 | 7.9 per bin-partition | 46 | 17 264 | 31 868 |
| WaveNet residual 1x1 alone, C=16, 32 frames | `wn1x1.c` | 22 792 | 2.8 per MAC | 15 | 22 792 | 22 817 |
| WaveNet 1x1, two channels per pass in C, paired weights in PM | `wn1x1_pair.c` | 11 469 | 1.4 per MAC | 19 | 11 469 | 13 561 |
| WaveNet 1x1, input-major weights in PM | `wn1x1_io.c` | 11 806 | 1.4 per MAC | 32 | 11 806 | 22 815 |
| FIR float, 128 taps, doubled history, 8 x 32 samples | `fir128.c` | 71 256 | 2.2 per tap | 21 | 42 853 | 72 141 |
| chorus: modulated delay, linear interpolation, 8 x 32 samples | `chorus.c` | 8 266 | 32.3 per sample | 231 | 8 266 | 10 241 |
| waveshaper, 2x oversampled (polyphase FIRs), 8 x 32 samples | `shaper_os2.c` | 63 964 | 249.9 per sample | 2 999 | 40 324 | 91 571 |
| waveshaper, 4x oversampled (polyphase FIRs), 8 x 32 samples | `shaper_os4.c` | 119 283 | 465.9 per sample | 6 335 | 73 118 | 170 947 |
| NAM WaveNet layer, C=4 K=3 dilation 8, rational tanh, 8 x 32 samples | `nam_layer.c` | 140 754 | 549.8 per sample | 10 757 | 99 183 | 281 374 |
| FDN reverb, 8 lines, Hadamard mix, 8 x 32 samples | `fdn8.c` | 44 802 | 175.0 per sample | 263 | 44 802 | 123 060 |
| piano waveguide strings: 4 notes x 3 strings, 12 dispersion allpasses, 8 x 32 samples | `piano_string.c` | 323 779 | 105.4 per string-sample | 26 653 | 323 779 | 447 245 |
| piano longitudinal modes: 2 notes x (16 + 12) resonators, 8 x 32 samples | `piano_longit.c` | 112 814 | 220.3 per voice-sample | 163 | 72 446 | 116 422 |
| waveshaper 2x oversampled, tanhf (libm), 8 x 32 samples | `shaper_tanh.c` | 68 817 | 134.4 per tanh | 6 477 | 68 817 | 78 960 |
| waveshaper 2x oversampled, tanhf_fast, 8 x 32 samples | `shaper_tanh_fast.c` | 78 951 | 154.2 per tanh | 10 823 | 78 951 | 126 300 |
| compressor, dB gain computer by log10f / expf (libm), 8 x 32 samples | `comp_db.c` | 36 882 | 144.1 per sample | 3 417 | 36 882 | 37 370 |
| compressor, dB gain computer by gain_to_dbf / db_to_gainf, 8 x 32 samples | `comp_db_fast.c` | 15 271 | 59.7 per sample | 27 | 15 271 | 38 391 |
| 2 sine voices, per-sample vibrato by exp2f / sinf (libm), 8 x 32 samples | `osc_vibrato.c` | 121 090 | 236.5 per voice-sample | 15 423 | 121 090 | 129 497 |
| 2 sine voices, per-sample vibrato by exp2f_fast / sin2pif_fast, 8 x 32 samples | `osc_vibrato_fast.c` | 47 795 | 93.3 per voice-sample | 1 747 | 47 795 | 108 333 |
| EQ, 8 peaking sections recomputed per block by powf / sinf / cosf, 8 x 32 samples | `eq_setup.c` | 73 167 | 1143.2 per section set-up | 6 839 | 47 145 | 104 788 |
| Faust: Schroeder reverb (4 combs, 2 allpasses), 8 x 32 samples | `faust_schroeder.c` | 14 763 | 57.7 per sample | 494 | 14 763 | 32 084 |
| Faust: high-pass, 2 peaking EQs, 4th-order low-pass, Moog ladder, 8 x 32 samples | `faust_eqchain.c` | 22 115 | 86.4 per sample | 5 038 | 22 115 | 29 591 |
| Faust: compressor, dB gain computer (log10f, powf), 8 x 32 samples | `faust_comp.c` | 69 797 | 272.6 per sample | 7 129 | 68 038 | 85 391 |
| Faust: plucked-string waveguide (fractional delay, loss filter), 8 x 32 samples | `faust_string.c` | 5 637 | 22.0 per sample | 558 | 5 637 | 13 047 |
<!-- bench:end -->

### Rises against the old field-by-field rows (2026-12-14)

When the rows became single measurements (ADR-TC-BUDGET-ROWS), five rows showed small rises
against the old file. Each old row was a real measurement, of code from before the public
import; the builds in between were measured on the same simulator to find where each moved:

| row | old row | now | where it moved | verdict |
|---|---|---|---|---|
| `-O2`/fast `biquad_cascade.c` | 1 602 cycles, 44 stack | 1 590, 46 | multiplier/ALU partner order and the least-recently-freed register order | trade: -12 cycles for 2 reloads |
| `-O2`/fast `conv_cmac.c` | 17 782, 44 | 17 266, 46 | the least-recently-freed order decided on the finished code (17 656, 46), later passes | trade: -516 cycles |
| `-O2`/fast `faust_eqchain.c` | 22 987, 5 045 | 22 147, 5 054 | the modify-register rotation change (22 979, 5 054), later passes | trade: -840 cycles |
| `-O2` `eq_setup.c` | 87 075, 6 541 | 86 635, 6 547 | rotation (86 881, 6 475), then the least-recently-freed order (86 769, 6 547) | trade: -440 cycles |
| `-O2` `shaper_os2.c` | 65 756, 2 983 | 65 769, 2 999 | 66 281 / 2 999 with rotation, 65 740 / 2 719 after the register-order work, 65 769 / 2 999 when the DAG stall model counted B and L writes and dead immediates went | estimate tie |

shaper_os2's last step comes from more exact estimates, not from a worse mechanism: with the
model change reverted, the old allocation (65 740, 2 719) returns. The allocation choices of
`_ws_process` are within a few estimate units of each other (least-recently-freed order 2 756
against 2 752; multiplier/ALU pairs tied), and a reload in the oversampling loop decides 29 cycles
(0.04 %). The estimate cannot tell these apart better until it models the PM-bus conflicts of that loop.

### Combined compiler after the 2026-12-03 integration

agent/perf-bench2, agent/simd, agent/loops, agent/libm and agent/model-up merged into main;
`--update-budgets` on the result gives the best value of each branch for every kernel (the
improvements add up; budgets.toml was already at those values). Cycles of `bench_run()`:

| kernel | -O2 798a290 | -O2 now | -ffast-math 798a290 | -ffast-math now | -Os 798a290 | -Os now |
|---|---|---|---|---|---|---|
| `biquad_cascade.c` | 5 993 | 1 733 (-71.1 %) | 5 993 | 1 733 (-71.1 %) | 7 192 | 7 192 |
| `bq_block.c` | 1 949 | 1 774 (-9.0 %) | 1 949 | 1 774 (-9.0 %) | 3 708 | 3 541 (-4.5 %) |
| `svf_voices.c` | 7 985 | 7 938 (-0.6 %) | 7 985 | 7 938 (-0.6 %) | 43 108 | 43 061 (-0.1 %) |
| `fir_cab.c` | 17 648 | 17 648 | 30 368 | 17 656 (-41.9 %) | 36 228 | 36 228 |
| `fir_cab_pm.c` | 9 459 | 9 459 | 30 362 | 9 465 (-68.8 %) | 19 830 | 19 830 |
| `node_mix.c` | 13 493 | 13 493 | 10 042 | 10 042 | 24 206 | 24 206 |
| `lstm_cell.c` | 393 832 | 372 328 (-5.5 %) | 230 597 | 204 997 (-11.1 %) | 494 205 | 468 605 (-5.2 %) |
| `wavenet_layers.c` | 790 575 | 774 191 (-2.1 %) | 719 413 | 698 933 (-2.8 %) | 2 247 037 | 2 226 557 (-0.9 %) |
| `conv_cmac.c` | 25 570 | 25 570 | 25 570 | 25 570 | 41 604 | 41 604 |
| `wn1x1.c` | 28 279 | 28 279 | 35 961 | 35 961 | 28 308 | 28 308 |
| `wn1x1_pair.c` | 14 537 | 14 830 (+2.0 %) | 14 537 | 14 830 (+2.0 %) | 36 298 | 36 589 (+0.8 %) |
| `wn1x1_io.c` | 19 036 | 19 036 | 19 036 | 19 036 | 30 319 | 30 319 |
| `fir128.c` | 76 241 | 75 473 (-1.0 %) | 51 411 | 50 643 (-1.5 %) | 77 585 | 76 561 (-1.3 %) |
| `chorus.c` | 9 662 | 8 915 (-7.7 %) | 9 662 | 8 915 (-7.7 %) | 13 364 | 13 364 |
| `shaper_os2.c` | 102 491 | 83 331 (-18.7 %) | 70 806 | 53 882 (-23.9 %) | 110 502 | 103 334 (-6.5 %) |
| `shaper_os4.c` | 187 499 | 178 539 (-4.8 %) | 116 886 | 102 806 (-12.0 %) | 205 238 | 191 926 (-6.5 %) |
| `nam_layer.c` | 321 495 | 292 823 (-8.9 %) | 265 268 | 243 492 (-8.2 %) | 390 711 | 394 526 (+1.0 %) |
| `fdn8.c` | 174 577 | 104 955 (-39.9 %) | 174 577 | 104 955 (-39.9 %) | 155 335 | 145 095 (-6.6 %) |
| `piano_string.c` | 397 047 | 396 023 (-0.3 %) | 397 047 | 396 023 (-0.3 %) | 532 264 | 532 264 |
| `piano_longit.c` | 123 431 | 115 831 (-6.2 %) | 94 255 | 86 663 (-8.1 %) | 123 666 | 123 666 |

Two kernels (four entries) are slower than at 798a290, both from agent/loops, all within the +5 % budget:

- `wn1x1_pair.c`, +293 cycles at -O2 and -ffast-math, +291 at -Os: `canon_loops` gives the
  strided output-channel loop (`o += 2`, 8 trips) a new `u32` trip counter (ADR-TC-LOOP-CANON),
  but the backend keeps that middle loop a compare-and-branch loop, so the counter costs an
  increment and a copy per pass and two more callee-saved registers. Measured with the pass
  switched off: 14 537 / 36 298 cycles, the 798a290 values. Fix: skip the rewrite when the old
  counter stays live and the loop does not become a DO loop (open, owner of agent/loops).
- `nam_layer.c` at -Os, +3 815 cycles: the stall-aware scheduler latencies (sched
  `stall_lat`). Without them -Os would be 382 519 cycles, but -O2 and -ffast-math would
  lose 18 432 cycles each (311 255 / 261 924), so they stay; why they lengthen the -Os
  schedule is open (owner of agent/loops).

### Lane pairing before iteration pairing (`-ffast-math` FIR)

With `-ffast-math`, the user FIR kernels ran slower than in the default build: `fir_cab.c` took
30 368 cycles against 17 648, and `fir_cab_pm.c` took 30 362 against 9 459. In both, sir's
`jam_outer_pairs` computes two output samples per pass of the tap loop. The default build runs
the two samples in PEx and PEy (lane pairing, `slp.rs`): one broadcast coefficient load and
one downward history stream, 2 instructions for 2 taps. With reassociation allowed,
`simd::vectorize` first tried iteration pairing (`simd.rs`, taps 2k and 2k + 1) on the same
jammed body. That gave 4 partial sums, two offset loads of the history stream plus a
`MODIFY(I4, -2)`, and an index-register stall on the next load: 5 instructions plus 2 stall
cycles for 4 taps. `vectorize` now tries lane pairing first. Lane pairing is bit-exact and
needs no tail loop or fallback loop.

| kernel, `-ffast-math` | before | after |
|---|---|---|
| `fir_cab.c` | 30 368 | 17 656 |
| `fir_cab_pm.c` | 30 362 | 9 465 |

Every other kernel in every flag set has the same cycles as before. The per-push test
`kernels::fast_guards` keeps the two `-ffast-math` budgets.

### Iteration pairing by work (`-ffast-math` WaveNet 1x1)

With `-ffast-math`, `wn1x1.c` took 35 961 cycles against 28 279 in the default build. Its
inner loop is a 16-tap dot product of 6 operations that pipelines to 2 cycles per tap.
Iteration pairing (`simd.rs`) halves the 16 iterations, but costs more in set-up around each
paired loop than that saves: the pair count and its test, the M registers, MODE1 on and off,
the partial sums combined, and the odd-count test. This happens 512 times per block.

`simd.rs` now pairs a loop whose trip count is a constant only when half the trip count times
the body length (the operations saved) is at least `MIN_PAIRED_WORK`. Loops with an unknown
count are paired as before. Measured over every kernel at -O2 and `-ffast-math` for limits 0
(before), 33, 49 and 65:

- **Slower when paired:** the 16-tap dot products (work 48) and the 8-tap phases of the
  waveshapers (work 24).
- **Faster when paired:** 32 iterations of 4 operations (work 64, the FIR block copies) and the
  piano resonators (work 72 to 88).
- **Limit 49** keeps every gain except one: a 16-iteration loop of 4 operations in the biquad
  cascade (work 32), +35 cycles.
- **A trip count alone** (no pairing below 24 iterations) cost `piano_longit.c` 34 %.

The table below lists the kernels that changed (`SHARC_CC_SIMD_MIN_WORK=0` gives the
"before" column):

| kernel | set | before | after |
|---|---|---|---|
| `wn1x1.c` | -ffast-math | 35 961 | 28 279 |
| `wavenet_layers.c` | -ffast-math | 698 933 | 668 024 |
| `shaper_os2.c` | -ffast-math | 53 882 | 50 188 |
| `shaper_tanh.c` | -ffast-math | 89 335 | 85 495 |
| `shaper_tanh_fast.c` | -ffast-math | 96 454 | 95 278 |
| `eq_setup.c` | -ffast-math | 159 580 | 159 508 |
| `eq_setup.c` | -O2 | 197 756 | 197 684 |
| `svf_voices.c` | -O2, -ffast-math | 7 938 | 7 934 |
| `wavenet_layers.c` | -O2 | 774 191 | 774 738 |
| `biquad_cascade.c` | -O2, -ffast-math | 1 733 | 1 768 |

`wn1x1.c` is in `kernels::fast_guards` too.

## User kernels

Hot C kernels of the project's own DSP code (the function each follows is named in each file
under `crates/sharc-cc/tests/bench/`), at the sizes an application runs them (32-sample blocks at
48 kHz; budget 300 000 cycles per block per DSP at 450 MHz). Measured with
`cargo test -p sharc-cc --test bench_users -- --nocapture`: simulator cycles of
`bench_run()` (stalls included), every result checked bit for bit against the `sir`
interpreter (unoptimised and optimised IR). Code generation is deterministic (ordered
containers only in the compiler passes; `tests/determinism.rs` compares objects from separate
processes byte for byte), so the counts are reproducible.

| kernel | file | cycles | per inner-loop unit |
|---|---|---|---|
| biquad cascade (struct), 32 samples x 8 sections | `biquad_cascade.c` | 7 134 | 27.9 per section |
| bq_block (locals), 8 filters x 32 samples | `bq_block.c` | 6 631 | 25.9 per sample |
| SVF tick, 16 voices x 32 samples | `svf_voices.c` | 44 898 | 87.7 per voice-sample |
| FIR float, 32 samples x 512 taps | `fir_cab.c` | 134 494 | 8.2 per tap |
| graph node: gain ramp + crossfade + accumulate, 24 nodes x 32 | `node_mix.c` | 60 302 | 78.5 per node-sample |
| LSTM H=16, 32 samples | `lstm_cell.c` | 1 790 122 | 51.4 per gate MAC |
| WaveNet C=16 K=3, 4 layers x 32 frames | `wavenet_layers.c` | 4 873 069 | 36.6 per MAC |
| partitioned conv complex MAC, 64 partitions x 34 bins | `conv_cmac.c` | 165 152 | 75.9 per bin-partition |

Hand-written references (the project's own assembly generators): biquad 8 cycles per
section and sample (target for compiled C: 12), FIR 0.5 cycle per tap, partitioned
convolution 2.0 cycles per bin and partition, WaveNet (K C + 4) cycles per output-channel pair
and frame (about 0.5 cycle per MAC), LSTM about (H + 4) cycles per gate-row pair, tanh 10
cycles per value.

What costs most, in order:

- Float division is the correctly rounded bit-serial `__sharc_fdiv` (libsharc-rt `rt.c`, a
  26-step loop), roughly 450 cycles per call: most of the LSTM row (5 divisions per unit and
  sample), a large part of WaveNet (16 per layer and frame) and of the graph-node row (one per
  ramp). The hand-written kernels use RECIPS plus two Newton steps (about 1 ulp).
- More pointer streams than DAG1 index registers: the convolution MAC walks six arrays, and
  three of its pointers live in the frame, each reloaded, post-modified and stored back every
  iteration (I8-I15 are not used for DM data); `p % P` is an `__sharc_srem` call.
- No inlining, not even of `static inline`: `svf_tick`, `dm_fabs`, `sigmoid_dsp`,
  `tanh_dsp` stay calls (frame, argument and spill traffic per sample).
- An `unsigned` loop index is not strength-reduced: `bq_block` with `uint32_t i` indexes
  through `M4 = i` every iteration (25.9 cycles/sample); with `int i`, 17.9.
- No SIMD or multifunction MAC in the FIR/WaveNet/LSTM inner loops (8.2 cycles per tap vs 0.5).

## Second optimisation phase (user kernels, `bench_users`)

Cycles of `bench_run()` per kernel (same programs and checks as the table above; fast-math
rows are checked within a tolerance of the in-order result instead of bit for bit, see
below).

| step | biquad cascade | bq_block | SVF | FIR | node mix | LSTM | WaveNet | conv |
|---|---|---|---|---|---|---|---|---|
| start of the phase (modulo scheduling, SIMD element-wise loops, DAG2 pointers) | 7 106 | 3 461 | 22 243 | 34 503 | 27 248 | 830 721 | 3 287 630 | 85 303 |
| + inlining passes arguments directly (address-taken locals stay promotable), redundant load elimination, `/` and `%` by constant powers of two as shifts and masks | 7 103 | 3 421 | 14 551 | 34 503 | 26 551 | 830 721 | 3 287 630 | 26 092 |
| + run-time alias checks: loops versioned so the modulo scheduler may overlap iterations through pointers that may alias | 7 103 | 3 421 | 14 551 | 34 503 | 24 751 | 830 721 | 3 287 630 | 26 092 |
| + `(i + c) % P` wraparound counters, type-punning locals in registers (`__sharc_fdiv` 210 cycles per call, was 231) | 7 103 | 3 421 | 14 551 | 34 503 | 23 839 | 782 081 | 3 248 718 | 26 092 |
| `-ffast-math`, start of the phase (`div.fast` only) | | | | | 20 014 | 347 543 | 3 683 110 | |
| `-ffast-math` + reassociated reductions (PEx/PEy partial sums) and the steps above | 7 103 | 3 421 | 14 551 | 34 503 | 16 775 | 313 885 | 2 557 186 | 26 092 |

- The crossfade loop (`o[k] = o[k] * w + dry[k] * (1 - w)`, `o` loaded and stored through
  two pointer registers) went from 7 to 4 instructions per sample; the check is
  `b2 - b1 == c` (same iteration, in place) or `|b2 - b1 - c| > (stages - 1) |step|`.
- bq_block and the biquad cascade are bound by their state recurrence, not by aliasing; the
  cascade also reloads `bq->nsec` per section (the state stores may alias the struct).
- FIR (`acc += h[k] * p[-k]`) walks its operands in opposite directions, which the SIMD
  pairing (implicit word at address + 1) cannot split; it stays at 2 instructions per tap.
- The fast-math results differ from the in-order ones by at most 1.3e-7 relative to the
  largest output (LSTM 3.0e-8, WaveNet 1.3e-7, all others 0).

`__sharc_fsqrt` (correctly rounded): float reciprocal-square-root estimate and an exact
integer remainder correction, 199 cycles per call including the call (was 1 135, the
27-step bit-serial loop; `rt_sim` `float_sqrt_many_cases`, 5 015 inputs).

## Third optimisation phase (determinism, downward SIMD streams, loop memory promotion, division)

`bench_users` cycles of `bench_run()` (same programs and checks as above; code generation
is now deterministic, so repeated runs give the same counts). Default build, bit-exact
against the interpreter:

| step | biquad cascade | bq_block | SVF | FIR | node mix | LSTM | WaveNet | conv |
|---|---|---|---|---|---|---|---|---|
| start of the phase (end of the second phase) | 7 103 | 3 421 | 14 551 | 34 503 | 23 839 | 782 081 | 3 248 718 | 26 092 |
| + deterministic codegen, SIMD with downward pointers (complement registers; M2/M10 saved where used) | 7 103 | 3 421 | 14 551 | 34 503 | 23 844 | 782 088 | 3 248 721 | 26 100 |
| + scalar promotion of loop memory (struct state and invariant fields in registers) | 7 103 | 3 421 | 11 615 | 34 503 | 23 844 | 777 672 | 1 695 569 | 26 100 |
| + equal entry-block constants merged | 7 103 | 3 397 | 10 563 | 34 497 | 19 947 | 772 581 | 1 762 222 | 26 091 |
| + `__sharc_fdiv` fast path in assembly (~75 cycles per call, was 210) | 7 103 | 3 397 | 10 563 | 34 497 | 13 779 | 447 480 | 1 502 680 | 26 091 |
| + loop versioning on the reloaded section count (biquad cascade) | 6 421 | 3 397 | 10 563 | 34 497 | 13 779 | 447 480 | 1 502 680 | 26 091 |

`-ffast-math` (reductions reassociated, `div.fast`; within the documented tolerance):

| step | biquad cascade | bq_block | SVF | FIR | node mix | LSTM | WaveNet | conv |
|---|---|---|---|---|---|---|---|---|
| start of the phase | 7 103 | 3 421 | 14 551 | 34 503 | 16 775 | 313 885 | 2 557 186 | 26 092 |
| + SIMD with downward pointers (FIR `h[k] * p[-k]` two taps per pass) | 7 103 | 3 421 | 14 551 | 19 087 | 16 780 | 313 889 | 2 557 189 | 26 100 |
| end of the phase (all steps above) | 6 421 | 3 397 | 10 563 | 19 081 | 11 877 | 297 790 | 1 354 210 | 26 091 |

- FIR under `-ffast-math`: the inner loop is `F8 = F12 * F3, R12 = DM(I4, M4);`
  `F0 = F0 + F8, S3 = DM(I0, M2);` (two taps per two instructions; `S3 = DM(..)` loads PEy's
  F3 from `p - 2j - 1` and PEx's from `p - 2j`, PGR 6-27). The default build keeps the
  in-order float sum (2 instructions per tap); one instruction per tap there needs `h` in
  another memory block (`__pm`), since a DM and a PM access to the same block in one cycle
  stall (PGR 4-110).
- WaveNet and SVF: the promoted words are per-channel/per-voice state and coefficients
  addressed from one struct or array base, the other streams being different globals.
- Biquad cascade with loop versioning on its reloaded bound (`version_loop_bounds`: entry
  test that the state stores cannot reach `bq->nsec`, then a counted DO loop): 7 103 ->
  6 421 cycles (25.1 per section). The section loop is not yet software-pipelined, and the
  entry test (about 30 instructions per sample, i1 arithmetic through conditional
  increments) runs once per sample: next targets.
- `dsp_sim` kernels (`cargo test -p sharc-cc --test dsp_sim bench -- --nocapture`): FIR
  fract 6 061, biquad float 6 019, FFT 64 points 18 779 cycles (was 19 709), dot products
  283 cycles for 256 taps.
- `__f40` division and square root (`__sharc_fdiv40`, `__sharc_fsqrt40`, C with 64-bit
  integer arithmetic): about 6 300 cycles per call (`f40_c` many-cases test).
- 64-bit multiplication inline (the multiplier's 32 x 32 -> 64 integer product,
  `MRF = Rx * Ry (UUI)`, plus cross terms; none for a zero-extended operand) instead of a
  `__sharc_mul64` call: `__sharc_fdiv40` 372 -> 348 cycles, `__sharc_fsqrt40` 476 -> 445,
  `__sharc_mul64` itself 105 -> 76 (one call each from the simulator, operands 1.5 / 3.0;
  their 64-bit remainder steps use it).
- Compile time: the modulo scheduler skips initiation intervals below the recurrence bound
  (Bellman-Ford positive-cycle test), biquad cascade 2.1 s -> 0.5 s (same code).

## Loops: canonical counted loops, if-conversion, unrolling (kbench)

Cycles of `bench_run()` of the piano-dsp research kernels (`kbench`: each kernel compiled
by sharc-cc -O2, run in the `sharc` simulator, `bench_init` subtracted; 8 blocks of 32
samples), per sample in brackets. Every column adds one change to the one before it; every
kernel's output is bit-identical in every column.

| kernel | main 34c99ec | + canonical counted loops, inner DO levels kept | + if-conversion | + conditional compute, shared compares, flag groups, late if-conversion | + full unrolling of nested constant loops, scheduler size cap | + stall latencies in the modulo scheduler |
|---|---|---|---|---|---|---|
| string (6 polarisations) | 2 155 184 (8 419) | 1 603 240 (6 263) | 1 593 256 (6 224) | 1 593 256 | 1 593 256 | 1 385 896 (5 414) |
| string2 | 2 152 079 (8 407) | 1 569 935 (6 133) | 1 559 183 (6 091) | 1 529 999 (5 977) | 1 529 999 | 1 526 927 (5 965) |
| longit | 760 891 (2 972) | 520 731 (2 034) | 520 731 | 520 731 | 520 731 | 501 931 (1 961) |
| fdn | 174 577 (682) | 174 577 | 163 316 (638) | 163 316 | 105 471 (412) | 104 955 (410) |
| nam | 321 495 (1 256) | 321 495 | 311 255 (1 216) | 311 255 | 311 255 | 292 823 (1 144) |
| shaper2 / shaper4 | 102 491 / 187 499 | same | 98 395 / 179 307 | 97 627 / 178 539 | 83 331 / 178 539 | same |
| chorus | 9 662 (37.7) | 9 662 | 9 662 | 9 662 | 9 662 | 8 915 (34.8) |
| biquad / fir | 48 201 / 76 241 | same | same | 48 201 / 75 473 | 48 156 / 75 473 | same |
| k-simd (bq1_mono, bq1_st_il, bq_secmajor, bq_st_il, bq_st_jam, op_mono, op_st_il, svf_pair) | 24 728, 17 891, 13 995, 62 346, 79 391, 23 641, 12 112, 18 194 | same | same | same | bq_st_jam 77 487, op_mono 21 795, others same | same |

- Canonical counted loops (sir `canon_loops`, decision ADR-TC-LOOP-CANON): `k <= f->n`,
  `k != n`, downward and strided loops become `i < n` loops, so the runtime-order filter
  taps of string/longit become DO loops and are software-pipelined (a tap was about 16
  cycles of compare, branch and integer work; now 7, still with two DAG load stalls). The
  research estimate from a hand rewrite of the source was 6 336 cycles per sample.
- In nests deeper than three DO levels the outermost loops stay branch loops; the
  innermost three keep their DO (it was the other way round).
- If-conversion (sir `if_convert`, decision ADR-TC-IFCONV): FDN's ring wrap
  `p == len ? 0 : p`, the shapers' and NAM's clamps and the string kernel's bridge choice
  become selects; their loops are one block (pipelinable). The selects are still a move
  plus a conditional move each, with a 0/1 materialisation when one compare feeds two.
- Conditional compute (isel): `select c, x op y, b` with the operation used only there is
  `Rd = b; IF cc Rd = x op y` (PGR 4-91); every select of one compare in a block reuses the
  compare (re-emitted only after a flag write). The modulo scheduler tracks the ALU,
  multiplier and shifter flag groups separately (PGR A-17, tables 3-8 and 4-37), so a
  multiply may sit between a compare and its conditional instruction. If-conversion also
  runs after loop-memory promotion and treats two `addr @g` of one global as one word
  (shaper's `yp == 0 ? NT - 1 : yp - 1` on a promoted global).
- Full unrolling (sir `full_unroll`, decision ADR-TC-UNROLL): loops holding inner loops
  are unrolled outer first when the copies fit (16 trips, 256 instructions per loop); the
  inner bounds then fold to constants. FDN's Hadamard butterfly (`h *= 2`, `a += 2 * h`,
  `j < a + h`) becomes 12 straight-line butterflies (-35 %, 412 cycles per sample; the
  research measured 436 with the butterfly written out by hand and 412 with the ring wrap
  branch-free as well), shaper2's two polyphase branches become two copies of the tap loop
  (-15 %). Each round removes the dead copies, folds and hoists the new constant bounds and
  hands the small inner loops to `unroll_small_loops`.
  Chains of up to 4 trips stay with the old unroller's 96-instruction budget: unrolling
  NAM's 4-trip channel loops beyond it measured 1 % slower (straight-line code is not
  software-pipelined). `split_slots` gives each word of a local array its own slot once
  all its indices are constants (none of these kernels reaches that yet).
- The modulo scheduler skips loop bodies over 96 operations (`sched::MAX_PIPELINE_OPS`):
  a fully unrolled 8-line FDN body kept it busy for over 15 minutes.
- Stall latencies (sched `stall_lat`, the rules of sharc-wcet `pipe.rs`): a dependence from
  a write of an I or M register to an address generation through it gets latency 3 (two
  stall cycles next to it, one with an instruction between, PGR 4-111..4-113 table 4-53),
  a multiplier whose two operands were both just computed gets 2 (PGR 4-111). Latencies
  are costs only; the order constraints are unchanged. The string kernel's masked tap
  `M4 = R14; R14 = DM(M4, I3)` no longer stalls (-13 %), NAM -6 %, chorus -8 %. The float
  multiply before a fixed-point compute (PGR 4-118) is a resource hazard, not a dependence,
  and is not modelled yet; the hard-wired M4/M12 (plan step S1) still serialise the masked
  accesses of a loop.
- `remove_dead_cycles`: a strided counter (`o += 2`) that a trip counter replaced and
  strength reduction emptied is removed (wn1x1_pair 14 830 -> 14 532, 37 -> 29 stack
  accesses).
- Allocatable M registers (plan step S1), measured and not adopted: classes M1 = M4, M0,
  M1, M3 and M2 = M12, M8, M9, M11 for the variable index and step of `DM(Mx, Iy)` /
  `MODIFY(Iy, Mx)` (allocated, spilled through a data register, callee-saved ones saved by
  the frame). chorus 8 915 -> 8 435 (-5.4 %), but nam_layer 292 823 -> 308 039 (+5.2 %,
  stack accesses 33 541 -> 37 709): the masked accesses of the pipelined channel loops
  overlap, which keeps more data registers live and spills outside the loop. With two M
  registers per DAG nam_layer is 342 022 and chorus 11 240 (M spills). Needs register
  pressure in the pipelining decision first; the patch is kept with the research notes
  (piano-dsp/m-alloc-experiment.patch).
- Allocatable M registers, adopted with a trial allocation: a function that uses virtual M
  registers is also selected with M4/M12 hard-wired, both are allocated, and the one with
  fewer estimated executed instructions (regalloc::frequencies over the allocated code) is
  kept. chorus 8 915 -> 8 435 (-5.4 %), nam_layer keeps the hard-wired variant (unchanged),
  every other kernel unchanged. A whole-function max-live gate was tried first and could
  not tell the two apart (I1 is over its 6 registers either way).

## Register allocation: lifetime holes, splitting around loops (idea 4, second step)

`bench_users` cycles of `bench_run()` and its stack accesses (as in the first step below),
default build, bit-exact against the interpreter, on main eb7dfff (sim fc77143). Each row adds
one change to the one above it.

| kernel | main | + lifetime holes | + pipelining by spill cost | + splitting around loops | + weighted spill choice | stack accesses (main -> now) |
|---|---|---|---|---|---|---|
| biquad cascade | 6 027 | 5 993 | 5 993 | 5 993 | 5 993 | 27 -> 25 |
| bq_block | 3 209 | 3 170 | 1 979 | 1 971 | 1 949 | 59 -> 31 |
| SVF | 10 354 | 10 349 | 7 983 | 7 985 | 7 985 | 33 -> 81 |
| FIR | 17 684 | 17 648 | 17 648 | 17 648 | 17 648 | 19 -> 15 |
| FIR, coefficients in PM | 9 495 | 9 459 | 9 459 | 9 459 | 9 459 | 21 -> 19 |
| node mix | 13 495 | 13 493 | 13 493 | 13 493 | 13 493 | 373 -> 371 |
| LSTM | 412 211 | 395 752 | 395 752 | 395 752 | 393 832 | 37 361 -> 34 509 |
| WaveNet | 904 496 | 828 397 | 828 397 | 811 693 | 790 575 | 77 837 -> 35 179 |
| conv | 25 568 | 25 570 | 25 570 | 25 570 | 25 570 | 34 -> 36 |
| WaveNet 1x1 alone | 28 279 | 28 279 | 28 279 | 28 279 | 28 279 | 21 -> 21 |
| WaveNet 1x1, paired weights | 15 051 | 14 537 | 14 537 | 14 537 | 14 537 | 35 -> 33 |
| WaveNet 1x1, input-major weights | 20 836 | 19 036 | 19 036 | 19 036 | 19 036 | 35 -> 27 |

`dsp_sim`: FFT 18 341 -> 18 059 cycles, the others within 2 cycles; with `-fegraph
-fproven-peep` biquad 5 625 -> 5 439 and FFT 17 736 -> 16 987.

An application build: block 0 26 288 -> 25 762 and block 1 15 216 -> 14 550 instructions;
its rendered outputs bit-identical to the previous toolchain's; DSP loads 0.1 to 1.5 percentage
points lower.

- Lifetime holes. Two values conflict only where both are live (exact live segments), not
  where their linear-scan hulls overlap: a value can take a register in another's hole,
  typically the paths of a pipelined loop's prologue, kernel and short-trip fallback, and
  if/else arms. That alone lets many loops allocate without spills (WaveNet -8 %, LSTM -4 %).
- Pipelining by spill cost. The pipelining decision kept a loop only if allocation needed no
  more spill slots. SVF's state-update loop (II 11, 18 instructions unpipelined) and
  bq_block's loop (II 5) were rejected for a few cheap spills outside the loop (entry
  constants used after the outer loop, the outer counter). A loop is now also kept when
  the spill code it adds costs less than half of what the shorter loop saves, each
  instruction weighted 10^(loop depth) (`regalloc::spill_cost`, `SHARC_CC_PIPE_SPILL_COST=0`
  off). SVF -23 %, bq_block -38 %. The SVF stack accesses rise (33 -> 81): the spill code is
  outside the inner loop.
- Splitting around loops (regalloc `apply_splits`). Where the linear scan must free a
  register inside a loop, a value live through that loop without a reference in it is split
  rather than spilled: stored after each of its definitions (a constant needs no store),
  reloaded at each loop exit where it is live, and kept in its register outside. With
  lifetime holes the loop then uses that register. A preferring interval (multifunction
  groups) whose group is full may split a group-register occupant out of its loop the same
  way. `SHARC_CC_NO_SPLIT=1` turns it off.
- Weighted spill choice. The spilled interval is the one with the fewest references per
  position, each weighted 10^(loop depth) (it was the one ending last). It measured slower
  before; with holes and splitting it is faster everywhere it changes anything, so it is the
  default now (`SHARC_CC_SPILL_WEIGHT=0` off).
- Reloads hoisted before loops (`SHARC_CC_SPILL_HOIST=1`) still lose on LSTM (+1.4 %), and
  group preferences for hoisted constants (`SHARC_CC_HOIST_PREFS=1`) gain 16 cycles in SVF
  only: both stay off.
- The missed group preferences of svf_voices and bq_block named in the first step came from
  these rejected pipelined trials; in the kept allocations the remaining split bundles are
  values whose preferences conflict between two bundles (a multiplier operand in one, an
  ALU operand in another), which needs a copy, not an allocation choice.
- `dagsplit::fold` no longer joins a pointer move into a post-modify-by-immediate access:
  `PM(I12, 1) = I5` has no encoding (type 4 takes data registers only). The new allocation
  put such a pointer store into DAG2 in an application's graph code, where the base never had.
- The allocation checker now covers the rewriting too (docs/translation-validation.md).
- Code size: conv_cmac `-O2` 407 -> 530 units (the pipelined scalar fallback of its versioned
  SIMD loop, no spills needed any more), `dsp.c` with the flags 435 / 483 -> 519 / 573; the
  other files shrink. Budgets updated (code_size.rs).

## Division by a constant (sir `div_const`)

In functions compiled for speed, `x / d` and `x % d` for a 32-bit constant `d` that is not a
power of two (those are shifts, `div_pow2`) are a multiply by a magic number instead of a call
of `__sharc_udiv` / `__sharc_sdiv` / `__sharc_urem` / `__sharc_srem` (about 80 cycles):
Granlund and Montgomery's sequences, exact for every dividend (`sir` tests/div_const.rs against
the interpreter's division). The high word of the product is the multiplier's 32 x 32 -> 64
integer product (`MRF = Rx * Ry (UUI)`, read from MR1F; 64-bit shifts by a constant are now
inline). Unsigned `x / 10`: `MRF = R4 * R0 (UUI)` with `R0 = 0xCCCCCCCD`, `R0 = MR1F`,
`R0 = LSHIFT R0 BY -3`, four instructions; divisors without a short magic number (7) take
three more, signed ones about eight. Functions compiled for size keep the shorter call.

In an application's C (profile build), 8 call sites still divide by a variable (tempo and
sequencer lengths and counts); 11 constant divisions sit in functions compiled for size.

## Code size: `-Os` and `-O2`

Instruction units (48-bit words of the code sections) per file compiled to an object,
measured by `cargo test -p sharc-cc --test code_size -- --nocapture`; the test fails if a
file grows more than 5 % past these sizes, or if `-Os` gets larger than `-O2`. `-Os`: no
unrolling, no loop versioning (sir), inlining only of callees of at most 6 IR instructions,
no SIMD loop copies, software pipelining only where it adds at most 4 instructions. Per
function, `__attribute__((hot))` / `__attribute__((optimize("O2")))` select speed in an
`-Os` file and `cold` / `optimize("Os")` size in an `-O2` one.

| file | -Os | -O2 | -Os cycles (`bench_run`) | -O2 cycles |
|---|---|---|---|---|
| `biquad_cascade.c` | 249 | 490 | 7 166 | 6 421 |
| `bq_block.c` | 339 | 461 | 3 727 | 3 397 |
| `conv_cmac.c` | 247 | 407 | 48 687 | 26 091 |
| `fir_cab.c` | 179 | 424 | 69 142 | 34 497 |
| `lstm_cell.c` | 424 | 752 | 556 881 | 447 480 |
| `node_mix.c` | 342 | 653 | 23 812 | 13 779 |
| `svf_voices.c` | 390 | 455 | 40 111 | 10 563 |
| `wavenet_layers.c` | 692 | 1 004 | 2 829 565 | 1 502 680 |
| libsharc-rt `dsp.c` | 479 | 533 | | |
| libsharc-rt `rt.c` | 2 631 | 3 545 | | |
| libsharc-rt `softdouble.c` | 3 648 | 5 866 | | |
| total | 9 620 | 14 590 | | |

`-Os` cycles: `SHARC_CC_BENCH_OS=1 cargo test -p sharc-cc --test bench_users -- --nocapture`
(still bit-exact).

Run-time library as the driver links it (fourth phase): built with `-Os`, the hot routines
marked `__attribute__((hot))` (integer and 64-bit division and multiplication, `fsqrt`,
`fdiv40`/`fsqrt40` and their static helpers; `__sharc_fdiv` is assembly; in `dsp.c` and
`accel.c` the block kernels):

| file | as linked (`-Os` + hot) | all `-O2` |
|---|---|---|
| libsharc-rt `rt.c` | 3 095 (3 253 with the faster f40 helpers) | 3 545 (3 703) |
| libsharc-rt `softdouble.c` | 3 648 | 5 866 |
| libsharc-rt `dsp.c` (kernels hot; not linked by default) | 503 | 533 |

Cycles of every `bench_users` kernel and `dsp_sim` kernel are unchanged by this (the hot
helpers are the ones they call); `__sharc_fdiv` 89 and `__sharc_fsqrt` 180 cycles per call
in the `rt_sim` loops, f40 division/sqrt as before. Software double (`-fdouble64`) is now
the `-Os` build.

## Fourth optimisation phase

`bench_users` cycles (default build, bit-exact; code size in instruction units from
`tests/code_size.rs`, `-O2`):

| step | biquad cascade | bq_block | SVF | FIR | node mix | LSTM | WaveNet | conv | `biquad_cascade.c` size |
|---|---|---|---|---|---|---|---|---|---|
| start of the phase | 6 421 | 3 397 | 10 563 | 34 497 | 13 779 | 447 480 | 1 502 680 | 26 091 | 490 |
| + run-time library at `-Os` with hot helpers | 6 421 | 3 397 | 10 563 | 34 497 | 13 779 | 447 480 | 1 502 680 | 26 091 | 490 |
| + versioning entry test as a compare-and-branch chain (was i1 arithmetic) | 6 097 | 3 397 | 10 563 | 34 497 | 13 779 | 447 480 | 1 502 680 | 26 091 | |

- Promotion through unrelated pointer parameters (versioned on a span check per struct and
  pointer): `svf_run(svf_t *f, const float *in, float *o, int n)` (state `f->ic1`, `f->ic2`
  and coefficients in registers in the copy, 7 instead of 14 instructions per sample),
  10 calls x 32 samples with its driver: 7 810 -> 7 630 cycles (the check and the extra copy
  cost about 15 cycles per call). The `bench_users` kernels address their state through
  globals, so their counts do not change; code size `-O2` total 14 590 -> 14 711 units.
- f40 division and square root (`f40_c` many-cases test, 900 divisions and 1 007 square
  roots): 12 069 696 -> 3 469 216 cycles (about 1 800 per call, was 6 300): a 40-bit float
  estimate (float reciprocal or square root plus one Newton step) and an exact remainder in
  64-bit words, instead of 64-bit long division and a bit-serial square root.
- f40 stack arguments and `u32` conversions added (no cycle change elsewhere).
- Biquad cascade section loop: the modulo schedule reaches II 15 (12 with the scheduler's
  whole-range alias check, which needs the coefficient step 5 handled by a multiply). That
  variant gave 5 905 cycles here but made `dsp_sim`'s `sharc_biquad_f` (4 sections) slower
  (6 019 -> 7 049): the check runs once per sample and costs more than three instructions
  per section saved, so it is not kept. The bound is memory traffic (7 loads and 2 stores per
  section on one DM bus, plus two pointer MODIFYs): next, post-modify addressing by an M
  register for the step-5 coefficient pointer, the coefficients on the PM bus, and the
  checks hoisted out of the sample loop when their inputs are invariant there.

## Two processing elements on independent outputs (idea 5)

The two processing elements compute two independent results, each in its original order,
so the default build stays bit-exact (no `-ffast-math`):

- `sir::jam` (`jam_outer_pairs`): unroll-and-jam by two of an outer loop around one inner
  loop (two output channels, two FIR outputs per pass), only where every inner-loop load
  of the second iteration reads the first one's word or the next word.
- `sir::opt::merge_pointer_ivs`: the two iterations' pointers into one stream become one
  pointer at offsets 0 and 1; strength reduction of `c * i + k` indices (`w[2 * i + 1]`).
- sharc-cc `slp`: the fused body's two lanes run in PEx and PEy; a word both lanes read is
  a broadcast load (I1 with BDCST1, I9 with BDCST9, PGR 6-28), words at address and
  address + 1 move in one SIMD access (PGR table 6-4). Every pairing is proven by `slp_tv`.
- isel: constant-trip hardware loops skip the entry test, and the pipeliner skips its
  short-trip fallback for them; no in-place pointer step while a pointer derived from it
  is used later in the block (a latent miscompile the merged pointers exposed).

The `-ffast-math`-free FIR gain comes from two outputs per pass (the taps broadcast); the
WaveNet layers gain mostly from the strength-reduced tap pointers (`w[i * K + t]`, one
pointer at offsets 0..2). The rest of the WaveNet layer kernel keeps its row-major
weights, which the processing elements cannot share.

`bench_users` cycles (default build, bit-exact against the interpreter):

| kernel | main (f34a6ff) | these passes | per unit |
|---|---|---|---|
| biquad cascade | 6 106 | 6 027 | 23.5 per section |
| bq_block | 3 406 | 3 209 | 12.5 per sample |
| SVF | 10 572 | 10 354 | 20.2 per voice-sample |
| FIR (`fir_cab.c`) | 34 504 | 17 684 | 2.1 -> 1.1 per tap |
| FIR, coefficients `__pm` (`fir_cab_pm.c`, new) |  | 17 671 | 1.1 per tap |
| node mix | 13 788 | 13 610 | 17.7 per node-sample |
| LSTM | 447 870 | 413 494 | 12.9 -> 11.9 per gate MAC |
| WaveNet layers | 1 547 453 | 911 726 | 11.6 -> 6.8 per MAC |
| conv | 26 101 | 25 568 | 11.8 per bin-partition |
| WaveNet 1x1 (`wn1x1.c`, new) | 35 972 | 28 279 | 4.4 -> 3.5 per MAC |
| WaveNet 1x1 two channels per pass (`wn1x1_pair.c`, new) | 63 220 | 18 633 | 7.7 -> 2.3 per MAC |
| WaveNet 1x1 input-major (`wn1x1_io.c`, new) | 80 523 | 24 416 | 9.8 -> 3.0 per MAC |

The WaveNet 1x1 kernels: `wn1x1.c` is the reference loop (weights `[o][i]`, neighbouring
channels C words apart, which the processing elements cannot share without moving data);
`wn1x1_pair.c` is the same loop written two channels per pass with the weights stored as
pairs in PM, the layout of the hand-written generator; `wn1x1_io.c` stores the weights
input-major, `[i][o]`, so the compiler pairs the plain loop itself.

Still open:

- The SIMD multiply-accumulate loops are scheduled at one instruction per pair of MACs,
  but the allocator does not yet give the multiplier operands registers from R0-R3 and
  R4-R7, so the multifunction instruction is split in two (register allocation, tc-idea4).
  With it, the inner loops run 2 MACs (or 2 taps) per cycle.
- Per output pair the jammed outer loop still spends about 30 cycles outside the inner
  loop (outer control, the SIMD switch and its copies, the stores): the next step is to run
  the outer body in SIMD too, which halves the pre- and post-loop loads and stores.
- Data placement: `__pm` places an array in block 2 (PM data). Automatic placement is not
  done: the application's own memory maps decide what fits in block 2.

## Section-major cascades (plan r2 step S3)

`sir::interchange` (pass `interchange_cascades`) turns a filter cascade written sample-major
(`for i { x = in[i]; for k { x = f_k(x, state_k) } out[i] = x }`) into section-major order
(`for k { for i { out[i] = f_k(src[i], state_k) } src = out }`). Each section's state and
coefficients are then invariant words of the sample loop, which promotion keeps in
registers: the biquad's sample loop is five instructions (the multiplier bound), the same
loop as the hand rewrite `bq_secmajor.c`. Bit-exact: every value is computed by the same
operations from the same operands.

The legality test runs once per call in front of the interchanged nest (the original nest is
the fallback): at least one sample, 1 <= sections < 2^20, the spans the sections touch (one
per base pointer, `base + step * t + offset`), the output, the input and the words the
original reloads per sample (section count, coefficient and state pointers) pairwise disjoint
where one of them is stored, and the input equal to or disjoint from the output. What it
proves is handed to `promote_loop_memory` (the versioning assumptions), so no second test
per section is needed.

The bases are per symbol (REQ-TC-1160): the natural form `st[s][0]`, `c[s][3]` over global
arrays reaches the pass with one `addr @st` per access, and with one group per address
value the load group and the store group of the same state words needed a run-time test
that never passed (about 400 instructions of dead interchanged code per function). Worse,
the facts of that test called the two groups disjoint, so had the test passed, promotion
would have kept the first sample's state for the whole block. `addr @sym+off` now maps to
the first such address met plus the offset difference, so the state of one section is one
group and its load and store a recurrence within the section.
`crates/sharc-cc/tests/interchange_biquad.rs` runs DF2 and TDF2 with S = 1, 4 and 8 on both
CPUs, with the run-time test and with the interchanged copy forced, against the interpreter.
On SHARC+ the wavefront pairing (REQ-TC-570) takes the matched nest first; its run-time test
needs two sections, so a constant single section (S = 1) now gets the plain interchange
instead (REQ-TC-1161), which the pairing's test would otherwise always send to the original nest.

Pass order (agreed with the sibling plan's unrolling and if-conversion work):
`licm` -> `interchange_cascades` -> `version_loops` -> `promote_loop_memory` -> ... ->
`jam_outer_pairs`. `unroll_small_loops` runs before `licm` and skips the section loop of
every nest the interchange matches (`interchange::section_loops`), so a short section loop
keeps its trip count whatever limit complete unrolling uses (decision
ADR-TC-SECTION-MAJOR). The sample loop that the interchange creates is an ordinary
innermost loop afterwards: unrolling, if-conversion, pipelining and lane pairing apply to it.

Kernel runner (outside this repository; cycles of `bench_run`, output words hashed and
equal before and after):

| kernel | main (34c99ec) | section-major | per unit |
|---|---|---|---|
| `k/biquad.c` (8 sections, `c[k].b0`, 8 blocks of 32) | 48 201 | 14 779 | 23.5 -> 7.2 per section-sample (hand rewrite `bq_secmajor.c`: 13 995, 6.8) |
| `bench_users` `biquad_cascade.c` (struct of pointers, 32 x 8) | 5 993 | 1 733 | 23.4 -> 6.8 per section-sample |
| `k/fdn.c`, `k/nam.c`, `k/fir.c`, `k/chorus.c`, `k-simd/*` (other), `svf_voices.c` | | unchanged | no cascade nest |

The run-time test costs about 100 cycles per call (8 span pairs for the struct-of-pointers
cascade): the difference between 7.2 and the hand rewrite's 6.8 per section-sample.

Still open: wavefront pairing of two sections in PEx/PEy one sample apart (plan step S7).
A version that links the two sections through the output buffer in place (lane B reads
`out[i - 1]`, which lane A stored one iteration earlier; both halves pair as adjacent words)
is paired by `slp` and scheduled at II 6 for two section-samples, but the allocator does not
give its multiplier and ALU operands registers from their groups in SIMD loops (PGR figure
3-9), the bundles are split and the loop runs at 10 instructions: 14 561 on `k/biquad.c` and
1 963 on the bench cascade, no gain. It waits for the multiplier operand classes in SIMD
loops (plan step S11).

Multiplier/ALU operand groups (first S11 step, decision ADR-TC-OPERAND-GROUPS): the pipeliner
asked for the groups by operand position, which over-subscribes R0-R3 when one value
multiplies several coefficients written first. Where the positional groups overflow, the
operand pairs of the loop are now two-coloured (commutative operations may swap):
`svf_voices.c` 7 938 -> 6 850 cycles (-13.7 %), every other sharc-bench kernel unchanged.
Parked (plan steps S7, S13, S5):

- S7, wavefront pairing, does not pay at 32-sample blocks. With a split that
  reloads a value after the SIMD region instead of inside it (patch kept in the research
  notes, neutral on all sharc-bench kernels alone), the pair loop of a standalone cascade
  function runs at 7 instructions for two section-samples (3.5 per section-sample against
  5), but each pair of sections adds about 100 cycles of fixed cost: the SIMD switch and its
  copies, the one-sample prologue and epilogue, and the state loads and stores of two
  sections. Over 32 samples that cancels the saving: `k/biquad.c` 14 779 -> 14 516 (-1.8 %).
  Inlined into a caller (sharc-bench `biquad_cascade.c`) the loop also keeps three
  coefficient copies and loop counters live across the multiplier group, its bundles split,
  and it loses (1 741 -> 1 963). It needs longer blocks or one SIMD region around the whole
  section loop (S13, merged regions and pair loads instead of `Sx = Rx` copies) to win; the
  code is on the local branch `agent/simd2-s7-wip`.
- S5, planar stereo streams paired through a 2x2 transpose (one dual DM + PM load and one
  `Rx <-> Sy` swap per two samples, the swap of decision ADR-TC-SIMD-SWAP), needs `slp` to
  accept two pointers at the same offset when the loop is unrolled by two (even trip count
  or a SISD tail) and `slp_tv` to model the transpose (its test exists in
  `tests/swap.rs`). No sharc-bench kernel is a planar stereo recurrence; the research
  kernels `bq1_mono.c` and `op_mono.c` are the measure (expected 1.8-2x).

## Independent recurrences in nests of their own (`-fsplit-streams`, off by default)

The interchange above matches a nest that carries one value through its sections. A stereo
cascade written with both channels in one sample-major nest (`l` and `r` through one section
loop, `st`/`c` and `stR`/`cR` per channel), or a bank of filters run side by side, carries
several, so it stayed sample-major: every section's state and coefficients reloaded for
every sample, 14.2 / 12.6 cycles per channel-section on the 2146x / 2156x against
5.3 / 7.3 for the same channels written as two nests. `sir::streams` (pass `split_streams`,
REQ-TC-1220 to 1227) splits such a nest into one nest per independent recurrence, and the
copies are then interchanged (and paired on SHARC+) like the hand-split source.

The pass builds a dependence graph of the nest: its values and block parameters (so the
recurrences carried in registers are edges), its stores, and memory, where two accesses
through one base (a pointer from before the nest, or one global symbol) are one dependence
unless their constant word ranges are apart. Values every copy may recompute are left out:
pure arithmetic on induction variables and invariants, and loads of words no store through
the same base reaches (coefficients). The connected groups with a store are the streams;
each copy of the nest keeps one stream's stores, in stream order, and what they need, so
every value is computed by the same operations from the same operands (bit-exact).

That is the original program when no store of one stream touches a word another stream
reads or writes. Every address must be `base + invariants + c * t` over the iteration
numbers `t` of the nest's counted loops (`for (k = k0; k < K; k++)` with `k0`, `K`
invariant), so each access has one span over the whole run; pairs are disjoint by symbol,
object or constant range, or tested at run time in front of the copies (trip counts in
`1..2^20`, then two compares per pair), with the unchanged nest as the fallback. Declined:
calls, volatile accesses, integer division, values used after the nest, a branch that
depends on a stream, one stream or more than eight, and nests whose copies the interchange
would not match (`interchange::section_loops` on a trial copy), so the split is never an end
in itself. It runs after the first cleanup and before complete unrolling, which skips the
copies' section loops and unrolls the original nest kept as the fallback.

Experiment kit `biquads/` (four TDF2 sections per channel, different coefficients per
channel, two calls carrying the state, outputs and state equal to the host): cycles per
channel-section, the measured region divided by 16 N.

| N | CPU | joint, off | joint, `-fsplit-streams` | split by hand (`split.c`) | interleaved SIMD scratch (`zip.c`) |
|---:|---|---:|---:|---:|---:|
| 32 | 2146x | 14.92 | 7.56 | 7.13 | 6.21 |
| 32 | 2156x | 13.41 | 9.54 | 9.15 | 7.24 |
| 256 | 2146x | 14.22 | 5.32 | 5.27 | 4.71 |
| 256 | 2156x | 12.61 | 7.30 | 7.26 | 5.72 |

At 256 samples the split joint nest is within 1 % of the hand split on both CPUs (the
copies' sample loops are allocated a little differently inside the larger function: one on
the 2156x has one bundle more than in `split.c`). At 32 samples it pays a run-time test that
the hand split does not have: `biquad_block` takes four pointers, so each channel's output
and state must be tested against the other channel's input, output, state and coefficients
(the state and coefficient arrays are globals that a pointer argument may point into). That
is nine pairs, two compares and a taken branch each, about 110 cycles a call.

Pairing the two streams in SIMD lanes is the next section. Not done: a module-level proof
that no pointer argument reaches a static array whose address is never taken, which would
leave only the three output-against-input/output pairs to test.

## Independent streams side by side in the two processing elements (`-fpair-streams`, off by default)

The split above gives each channel of a joint stereo cascade a nest of its own, and the
interchange then runs each nest section-major in one processing element. `sir::pairstreams`
(REQ-TC-1240 to 1248) instead runs the two channels side by side, the left in PEx and the
right in PEy, the form of the hand-written interleaved SIMD scratch (`zip.c`). It takes a
nest the split divides into exactly two streams whose copies the interchange matches over
the same samples and sections, with section bodies of the same operations in the same order
(the coefficient and state words may differ), and replaces it by one section-major nest over
a private 128-word stack buffer: per tile of up to 64 samples the left samples are copied to
the even words and the right to the odd words, every section runs over the buffer (each
sample loop holds both channels' bodies with their accesses at words 2j and 2j + 1, the shape
the backend's lane pairing runs in SIMD), and the results are copied out. Every value is
computed by the same operations from the same operands, and each section sees its samples in
order (bit-exact).

On SHARC+ two sections are also jammed one sample apart: one sample loop runs section t on
sample j and section t + 1 on sample j - 1, whose input is section t's output of the
iteration before, carried in a register of its own lane. That gives the scheduler two
independent chains for the two-cycle compute latency. On the 2146x (one-cycle latency) one
chain is already not the loop's bound, and two sections' twenty invariants of both lanes do
not fit the sixteen registers: the jammed loop reloads its coefficients from the invariant
pool every sample (14 instructions for four channel-sections, as many as two single-section
loops) and pays a longer prologue, so the 2146x does not jam (measured 5.71 against 4.55
cycles per channel-section at 256 samples).

Legality: the split's run-time test (no store of one channel touches a word of the other;
else the original nest), then per channel the interchange's test (at least one sample,
1 <= sections < 2^20, the channel's section words, input, output and reloaded words
pairwise disjoint where one is stored, the input equal to or disjoint from the output; else
the two split copies). The proof goes to promotion as for the interchange, so each sample
loop keeps both channels' state and coefficients in registers. The pairing runs first in
`interchange_cascades`; with the option, `split_streams` leaves a nest the pairing may take
whole, and complete unrolling keeps its section loops. `SIR_PAIR_STREAMS_DEBUG=1` prints why
a nest is not paired. Test switches: `pair_streams_no_alias_test` (the per-channel pairs left
out, the mutation `tests/pair_streams.rs` observes), `pair_streams_no_skew`.

Experiment kit `biquads/` as above (four sections per channel; `mono.c` is the left channel
of `split.c` alone), cycles per channel-section, outputs and state equal to the host:

| N | CPU | joint, off | joint, `-fsplit-streams` | joint, `-fpair-streams` | `zip.c` | mono, off and on |
|---:|---|---:|---:|---:|---:|---:|
| 32 | 2146x | 14.92 | 7.56 | 6.80 | 6.21 | 7.90 |
| 32 | 2156x | 13.41 | 9.54 | 8.47 | 7.24 | 9.81 |
| 256 | 2146x | 14.22 | 5.32 | 4.55 | 4.71 | 5.36 |
| 256 | 2156x | 12.61 | 7.30 | 5.66 | 5.72 | 7.33 |

At 256 samples the joint nest now beats the hand-interleaved `zip.c` on both CPUs: its
sample loop is the same SIMD loop (seven instructions per stereo section on the 2146x), and
it copies a tile once in and once out instead of per call through the caller's arrays. At 32
samples the run-time tests (the split's nine pairs and each channel's own) and the tile's
prologue weigh more. ADI's hand SIMD biquad (2.5 per channel-section) keeps the multiplier busy
every cycle: it loads the coefficients every sample over both data buses, which the
compiler's invariant pool does over one, and the 2146x loop still carries two register
copies of its recurrence. Mono (one stream) is unchanged; pairing its pipeline halves (the
first and second half of the sections in the two lanes, one tile apart) is not done.
Specialised copies (`ipcp`) that rebuild a pointer argument from a global are not paired:
the interchange does not match their copies.

## SIMD loops at their bound, invariant pools (research compiler-ideas/simd X1, X2, X6)

- **Strides of SIMD regions**: the dependence test now knows the M registers the code before
  a loop loads with constants (lane pairing steps its pointers by M4 = 2), so the accesses of
  a SIMD loop get offsets and alias checks instead of "may alias always". In SIMD mode every
  access also moves the word at address + 1 (PGR table 6-4): offsets conflict within one
  word, and the run-time alias checks widen by one word.
- **Carried copies** (`x = y` that carries a recurrence's value) are coalesced, and an
  in-place body whose pointer step closed a recurrence through the whole data path reads
  through a twin pointer; each variant is kept only if it gives a shorter kernel.
- A multiplier/ALU bundle whose halves share an operand register cannot get registers from
  the groups (PGR figure 3-9): the scheduler no longer forms it (the packer split it again).
- **Invariant pool**: a lane-paired loop whose allocation fails keeps its lane-pair and
  shared invariants in a stack pool (lane 0 at word 2j, lane 1 at 2j + 1, written before
  the region) and re-loads them with a SIMD load before each use; `slp_tv` models the pool.
- `SHARC_CC_SLP_DEBUG=1` prints why each loop is not paired or why its SIMD trial is
  dropped; accesses at computed addresses (gathers) are never paired.

Cycles of `bench_run` (sharc-bench -O2, outputs bit-identical, base agent/fgap 7a18324):

| kernel | before | after |
|---|---|---|
| `simd/repro/st_il.c` (stereo one-pole + ramp, interleaved) | 1 671 | 1 315 (II 5 -> 3) |
| `simd/repro/fbank_pairs.c` (two SVF bands per pass) | 33 475 | 18 323 (now paired) |
| `simd/repro/fdn8_pairs.c` | 46 416 | 45 058 |
| `k-simd/op_st_il.c` (in-place stereo one-pole) | 12 112 | 8 410 |
| `k-simd/op_mono.c` (in-place one-pole, SISD) | 21 795 | 14 446 |
| `node_mix.c` | 13 493 | 12 216 |
| new-fx port `shimmer` | 277 473 | 275 921 |
| other sharc-bench kernels, `bq1_*`, `svf_pair.c` | | unchanged |

`svf_pair.c` stayed SISD here: its bus words `busp[i][0]`, `busp[i][1]` were read and
written through four pointer IVs, so lane 1 was not at lane 0's pointer + 1 (one pointer and
paired since the next section).

## Paired outer iterations with alias tests, dual add/subtract (research compiler-ideas/simd X3a, X4a)

- **Run-time alias test for unroll-and-jam** (`sir/src/jamdep.rs`): the jam runs `Pre` and
  the inner loop of iteration `o + 1` before the `Post` stores of iteration `o`. Pairs it
  cannot prove apart (different globals, or affine addresses over the same leaves whose
  difference no inner step in range bridges) are tested in the jammed pass: the stored word
  differs from each early `Pre` load and lies outside each inner load stream's span
  `[first, first + step (T - 1)]`; otherwise that pass runs iteration `o` alone, as before.
  Lane 1's `Pre` loads of words lane 0 already loaded reuse lane 0's values, so both lanes
  start their streams at one pointer (a broadcast). This pairs the hand-written `amp_fir` shape
  (output, history and coefficient pointers from a struct).
- **Stores in the inner loop** (X3a): the jam pairs nests whose inner body stores, when every
  reordered pair is proved apart (constant trip counts bound the span); a store pairs only at
  lane 0's word + 1. Lane pairing (`slp`, `slp_tv`) treats pointers rooted at different
  globals (`ptr_roots.rs`: every definition an `I = _sym`, a copy or MODIFY of such a
  register, or a post-modify step) as different words.
- **One pointer per global stream**: `merge_pointer_ivs` compares entry values with every
  `addr @g+off` replaced by the first `addr @g` (two `addr` instructions of one global
  started separate pointer IVs): `svf_pair.c`'s bus words are now one pointer and pair.
- **Alias test at the loop entry** (REQ-TC-421, `sir/src/jamhoist.rs`): when every tested
  address steps by a constant per outer iteration and the inner trip count does not depend on
  the outer one, the per-pass test is replaced by one test before the outer loop that covers all
  passes, recorded as a disjoint guard for sharc-wcet. `sir/src/jamsplit.rs` then copies the
  jammed nest (at most `SPLIT_MAX` instructions): the entry chooses once between the copy whose
  passes go straight into the fused inner loop and the original loop (the guard's fallback).
- **Dual add/subtract** (X4a, `Ra = Rx + Ry, Rs = Rx - Ry`, PGR 12-13): an addition and a
  subtraction of the same operands share one compute field (any registers, float or fixed),
  in SISD and SIMD code alike; the scheduler and the packer form them like multiplier/ALU
  pairs.

Cycles of `bench_run` (sharc-bench -O2, outputs bit-identical, base main c84e241):

| kernel | before | after |
|---|---|---|
| asm-vs-c `fir_c.c` (`amp_fir`, 64 taps; hand asm 22K) | 45 701 | 34 029 (paired, alias test) |
| k-simd `svf_pair.c` | 16 634 | 8 466 (one bus pointer, paired) |
| simd/repro `fdn8_pairs.c` | 40 518 | 23 126 (dual add/sub, stack accesses 5 042 -> 794) |
| simd/repro `fdn8_rows.c` | 26 695 | 24 671 (dual add/sub) |
| asm-vs-c `rvmix_c.c` (reverb Hadamard mix) | 25 288 | 21 240 |
| `wn1x1_pair.c` / `wavenet_layers.c` | 13 764 / 755 864 | 13 437 / 737 177 |
| `lstm_cell.c` (-O2 / fast) | 297 669 / 204 997 | 298 469 / 207 333 (+0.3 % / +1.1 %) |
| `fir128`, `conv_cmac`, `fdn8`, rv damp/ap/out, ports | | unchanged (+-3 cycles) |

All 93 sharc-bench kernel/flag runs bit-identical. Proven WCET of an application's blocks: reverb
29 699 -> 29 155, rotary UNBOUNDED -> 22 658 (the constant pool no longer holds hardware-loop
counts), no block higher. The dual pairs come from the scheduler only: the packer would
change the order of ALU status writes that the MIR validator follows.

Not done (next steps): the row-pair layout transform of scratch matrices (X3b; FDN line rows
`v[k][i]` stay 32 words apart, so the FDN damping loops still do not pair), cross-lane
butterflies (X4b), planar L/R transposes (X5).

## Register allocation: rematerialisation (idea 4, first step)

`bench_users` cycles of `bench_run()` and the stack accesses it executes (instructions with a
DM/PM access through I6 or I7, counted in the simulator by program address: spills,
reloads, locals in memory, saves and restores). Default build, bit-exact against the
interpreter.

First step on main f34a6ff (before the paired outputs):

| step | biquad cascade | bq_block | SVF | FIR | node mix | LSTM | WaveNet | conv |
|---|---|---|---|---|---|---|---|---|
| baseline: cycles | 6 106 | 3 406 | 10 572 | 34 504 | 13 788 | 447 870 | 1 547 453 | 26 101 |
| baseline: stack accesses | 31 | 93 | 83 | 21 | 379 | 55 733 | 224 431 | 40 |
| + spilled constants rematerialised at each use: cycles | 6 106 | 3 402 | 10 572 | 34 504 | 13 788 | 448 161 | 1 543 133 | 26 101 |
| stack accesses | 31 | 59 | 83 | 21 | 379 | 37 365 | 79 439 | 40 |
| + once per loop entry (innermost loop holding the uses): cycles | 6 106 | 3 402 | 10 572 | 34 504 | 13 788 | 448 161 | 1 479 325 | 26 101 |
| stack accesses | 31 | 59 | 83 | 21 | 379 | 37 365 | 79 855 | 40 |

With the group-preference handling, on main cfc91fd (paired outputs, sim 56886ff):

| kernel | main | this step | stack accesses |
|---|---|---|---|
| biquad cascade | 6 027 | 6 027 | 27 |
| bq_block | 3 209 | 3 209 | 59 |
| SVF | 10 354 | 10 354 | 33 |
| FIR | 17 684 | 17 684 | 19 |
| FIR, coefficients in PM | 17 671 | 9 495 | 21 |
| node mix | 13 610 | 13 495 | 373 |
| LSTM | 413 494 | 412 211 | 37 361 |
| WaveNet | 911 726 | 904 496 | 77 837 |
| conv | 25 568 | 25 568 | 34 |
| WaveNet 1x1 alone | 28 279 | 28 279 | 21 |
| WaveNet 1x1, paired weights | 18 633 | 15 051 | 35 |
| WaveNet 1x1, input-major weights | 24 416 | 20 836 | 35 |

`dsp_sim`: dot product float 270 -> 273 cycles, the others unchanged (dot product fract
269, FIR fract 5 997, biquad float 5 499, FFT 18 341). An application build: block 0
26 783 -> 26 546 instructions, block 1 16 243 -> 16 249; NAM models -3 cycles per block,
same output.

- A spilled register whose every definition is one immediate load (`R4 = 0x3`) is
  recreated instead of stored and reloaded (regalloc.rs `spill_split`). Uses inside a loop
  share one load at the end of each block that enters the loop's header from outside. Other
  uses get one load each. Inside SIMD regions nothing is rematerialised.
- Rematerialising at each use alone removes most of the stack traffic (WaveNet -65 %,
  LSTM -33 %) but hardly any cycles: an immediate load costs the same cycle as the reload it
  replaces. The gain comes from the loop-entry placement. WaveNet's convolution loop keeps
  its constants 2 and 3 in registers (22 -> 19 instructions per 3 MACs), -4.4 %.
- LSTM: its stack traffic is values live across the five `__sharc_fdiv` calls per unit
  (callee-saved registers run out), not constants. Per-callee clobber sets (whole-program
  mode, idea 3) are the lever there.
- WaveNet's convolution loop still computes `w[i*K + t]` for t = 1, 2 as `i*3 + t` with an
  integer multiply in every iteration. Offsets 1 and 2 from the stepped pointer would save
  about 8 of its 19 instructions (sir strength reduction, not the allocator).
- Reloading a spilled slot once before a loop that does not define the value is also
  implemented. It is off by default (`SHARC_CC_SPILL_HOIST=1`): LSTM 450 017, WaveNet
  1 486 141 cycles with it. The reloaded register lives across the whole loop, so other
  values spill instead. Live-range splitting has to choose which values those are.
- Multifunction group preferences (R0-R3 / R4-R7 multiplier operands, `mf.prefs`) were
  lost to long-lived values that took those registers first, e.g. entry-block constants.
  Now reloads keep a value's preference, a preferring interval whose group is full moves a
  non-preferring occupant (or evicts a constant), and other intervals take the free
  register the fewest overlapping preferring intervals want. That keeps the paired MAC
  loops at one instruction (`F14 = F0 * F5, F9 = F9 + F14, R5 = DM(I1, M6), R0 = PM(I9,
  M12)`). `SHARC_CC_PREFS_TRACE=1` lists missed preferences.
- The software-pipelining and SIMD decisions (`pipeline_and_allocate`) count a
  rematerialised value like a spill slot, so they are unchanged. Counting them as free
  accepted more pipelined loops in cold code (FIR `-O2` 446 -> 497 units, no cycle change).
- `regalloc::check_assignment` checks every allocation in debug builds and with
  `SHARC_CC_CHECK_RA=1` (docs/translation-validation.md).

## Per-callee clobber sets (`-fipa-ra`, idea 3, second part)

The functions of a run are compiled callees first. Each caller then knows which caller-saved
registers its compiled callees write (sharc-cc `ipra`, docs/abi.md). The option is on by
default with `--whole-program` and off per file, so default builds and the sharc-bench
budgets do not change.

An application's DSP C was compiled with the same compiler in every variant. The test image
is its test image (built without cross-file `static inline` helpers, so cross-file inlining
matters more there than in the product image), compiled through one `--units` run. The table
gives the budget test's cycles per block, summed over its 26 blocks, and the test image's
`.text` + `.text2` words.

| build | cycles (sum) | code words |
|---|---|---|
| per file (today) | 278 763 | 41 616 |
| per file, `-fipa-ra` (a file's own callees only) | 278 757 | 41 613 |
| whole program, inlining off, `-fipa-ra` | 277 682 (-0.39 %) | 41 392 (-224) |
| whole program, `-fno-ipa-ra` | 264 412 (-5.1 %) | 45 891 (+4 275) |
| whole program (inlining and `-fipa-ra`) | 263 916 (-5.3 %) | 45 801 (+4 185) |

- The sets alone save the most in a synth block (-478 cycles per block), chorus and the
  delays (-60 to -107) and a gate (-109). They come from callers that keep loop indices and pointers
  in R1, R4, R8, R12, I4 and M4 across calls to small C callees, instead of in callee-saved
  registers they would have to save. Code shrinks with them in every variant.
- Product image (`--units` with the same per-file options):
  - Sets only: block 0 25 390 -> 25 335 instructions, block 1 14 256 -> 14 207.
  - Inlining and sets: block 0 25 945 (+555), block 1 14 536 (+280).
- Renders on that image: both variants give outputs bit-identical to the per-file build,
  with DSP loads unchanged or up to 0.1 percentage points lower.
- Calls to assembly kernels, run-time helpers and through pointers (a graph's `run_node`)
  keep the ABI set. `__sharc_fdiv` writes every caller-saved data register
  anyway, so a declared set for it would not help LSTM.

## Branch layout and bool arithmetic (selects/DESIGN.md steps 1-2, 2026-12-04)

`sharc-cc` `branch.rs` (after allocation): `IF cc JUMP L1; JUMP L2; L1:` inverted, jump
threading, loop exits moved out of line (the body is entered by falling through), and
unconditional jumps take their delay slots from the target. Every rewrite keeps or lowers the
cycles of each path. `sir` `boolarith.rs` + `isel_chain.rs`: 0/1 products of compares become
`i1` logic and flag chains (`COMP; IF NOT cc d = d - d`), no multiplies.

Cycles per sample (sharc-bench `--hot`, 21469), base = agent/fgap 7a18324; outputs
bit-identical in every column:

| program | base O2 / fast | branch layout | + bool arithmetic |
|---|---|---|---|
| hand ptrack_c (trk_block) | 614.6 / 614.7 | 526.0 / 526.1 (-14.4 %) | 522.0 / 522.1 (-15.1 %) |
| trk (Faust) | 1924.9 / 1527.2 | 1924.6 / 1526.0 | 1872.6 / 1481.0 (-2.7 / -3.0 %) |
| shimmer | 1632.7 / 1614.5 | 1632.8 / 1614.6 | 1592.8 / 1574.8 (-2.4 %) |
| flanger | 266.2 / 264.2 | 261.4 / 261.4 (-1.8 / -1.1 %) | 261.4 / 261.4 |
| rotary | 1192.6 / 1194.9 | 1189.7 / 1194.9 | 1189.4 / 1194.8 |
| tape_echo | 1004.1 / 843.0 | 1001.5 / 843.3 | 1002.9 / 844.8 (+0.2 % fast) |
| crybaby | 32.6 / 30.7 | 32.5 / 30.6 | 32.5 / 30.6 |

sharc-bench kernels (93 runs, branch layout): no rise, geometric mean -1.4 % (wn1x1* -4.5 to
-5.5 %, svf_voices -Os -3.5 %, shaper_tanh -1.5 %).

Tried and dropped: placing every natural loop's body after its header in isel (geomean -3.1 %
and ptrack -16 %, but via a different allocation: trk -O2 +1.4 %, nam_layer +4.2 %,
shaper_tanh_fast +3.9 %). Bool arithmetic gains less than estimated on trk (-45 instead of
-120 cycles): most of its 0/1 values are loop-carried header parameters (`iRec1[1]`), which
the `conv a`-based rules do not see.

Translation validation: `branch_layout` changes the branch structure, so sharc-cc-tv now keeps
branch and trip-count decisions across product steps; loop functions whose two sides drift
apart end UNKNOWN (no counterexample on the reproducers, ptrack_c, d_layout, s_sah,
k_boolarith).

## Unswitching, held-state memoisation, late select regions (selects/DESIGN.md steps 3-4, 2026-12-05)

`sir` `unswitch.rs` (after the first promotion round): an innermost loop that tests a
loop-invariant `i1` (Faust bypass switches, `iSlowN ? a : b`) runs as one copy per value; a
header parameter whose latch arguments are all one constant (Faust's first-sample pulse
`iVec0[1]`) gets a steady-state copy entered when the entry value already equals it. Caps: 2
conditions, 600 SIR instructions for all copies of a loop; off at `-Os` and
`-fno-version-loops`. `memo.rs` gives values of large loop bodies (over 96 SIR instructions)
that only change when held state (`x = c ? new : x`) changes a carried copy, recomputed under
the change predicate; `sink.rs`/`region.rs` move the selects whose condition implies a
predicate, with the pure work only they need, into an inline region (`cbr C, R, J`): the
skipping path pays one taken jump, the region path a not-taken one, so with at least 8
cycles of moved work no path is slower than the if-converted block. `ifconv.rs` converts arms
over its fixed limits (4, 16 in loops) when the selects beat the branch on average and on the
slower path. Toggles: `SIR_UNSWITCH=0`, `SIR_MEMO=0`, `SIR_SINK=0` (trace `SIR_SINK_TRACE=1`).

Cycles per sample (sharc-bench `--hot`, 21469), base = main c84e241; outputs bit-identical in
every column:

| program | base O2 / fast | after O2 / fast |
|---|---|---|
| trk (Faust) | 1824.7 / 1469.0 | 1230.9 / 1092.2 (-32.5 / -25.6 %) |
| crybaby (bench: bypass half the time) | 32.1 / 30.6 | 27.1 / 25.6 (-16 %) |
| crybaby, effect on (fast) | 30.6 | 26.6 (-13 %) |
| flanger (bench) | 235.4 / 230.3 | 221.3 / 220.8 (-6 / -4 %) |
| flanger, effect on (fast) | 246.3 | 220.2 (-10.6 %) |
| rotary, tape_echo, shimmer | 1126.5 / 1083.9, 881.0 / 810.4, 1252.8 / 1201.8 | unchanged |

An application (21469 renders + sharc-wcet): all 11 renders bit-identical; proven bounds
fall by 99 to 180 cycles on most configurations and stay equal on the rest. Unswitching
skips loops with calls: in per-channel loops around block calls the entry test did not pay
back (+11 cycles on five bounds before that rule).

Attribution (fast): crybaby and flanger gain from unswitching (flanger also from its steady
copy); trk gains from memo + regions together (with `SIR_MEMO=0` the region planner forms
no region on trk: the triggers' selects cannot be separated from the work that uses them). Sinking 8-cycle cones under a condition of
unknown probability cost flanger 10 cycles per sample, hence the 24-cycle minimum without a
held-state trigger.

## Latch copies: one memory home per two-slot recursion (GAP2 row D, 2026-12-06)

`sir` `latch.rs` (`coalesce_latches`, last pass of the per-function pipeline): Faust keeps each
recursion in two struct words and copies `x[0]` into `x[1]` every sample. Promoted words lose the
copy in the register allocator (sharc-cc `carried.rs`); words that stay in memory (interleaved
lane pairs, words only event regions touch) kept a load and a store per word and sample, on trk
in two extra SIMD regions. The pass keeps such a recursion in `x[1]`'s word alone inside an
innermost loop left from its header: `x[0]`'s stores and reads move to `x[1]`, reads of the old
value after the new one use a load of it from before the first store, the copies go, and a
block on the exit edge stores `x[1]` into `x[0]` if the loop ran (the header's test on the entry
values). Afterwards the held arm of Faust's event form (`x[0] = x[1]`) stores nothing, empty
arms fold, and a three-slot recursion's `x[2] = x[1]` moves up to right after the last read of
`x[2]`. Conditions and proof sketch: module documentation; decision ADR-TC-LATCH-HOME. Toggle:
`SIR_NO_LATCH=1`.

SIR path (faust-sir lanes), cycles per sample, 256 samples, `-O2 -ffast-math`, base = main
54b5c3d; output words identical in every row:

| program | base | after |
|---|---|---|
| trk | 716.1 | 660.7 (-7.7 %) |
| rotary | 1012.4 | 952.7 (-5.9 %) |
| tape_echo | 788.6 | 692.0 (-12.2 %) |
| shimmer | 1114.6 | 1029.6 (-7.6 %) |
| crybaby | 20.4 | 16.6 (-18.6 %) |
| flanger | 142.7 | 142.7 |

trk's hot loop: 25 memory-to-memory copy pairs (16 of them SIMD in two extra regions) -> none; 3
SIMD regions -> 2 (the band-pair signal regions). The C path is unchanged (its recursions are
promoted; trk C keeps 5 spilled carried copies at the latch that `carried.rs` does not split,
730.2).
## Faust lane SIMD in stages (agent/lanesimd, 2026-12-06)

`slpblock` (REQ-TC-175) now cuts a run's lane pairing into convex stages, each its own region
and trial (REQ-TC-350), seeds pairings also from two stored values of the same shape
(REQ-TC-351), pairs delay-line taps read at each lane's own index as gathers through PEy's
next-word access and a lane exchange (REQ-TC-353), orders run memory by address spans and
noalias extents (REQ-TC-352), and keeps an unpaired operation on its side of the region (only
what the region needs moves above it). The lane work of a later run moves into an earlier run
it executes exactly when, above the code between, when nothing there conflicts (REQ-TC-356):
trk's two band pairs share one region across the first pair's crossing bookkeeping. The
allocator reloads a spilled region input once before the region instead of dropping the region
(REQ-TC-355). Decision ADR-TC-LANESIMD-STAGES.

Cycles per sample, 256 samples, `-O2 -ffast-math`, base = main 54b5c3d; output words identical
in every row (SIR path: faust-sir with lanes facts; C path: Faust's C output):

| program | SIR base | SIR after | C base | C after |
|---|---|---|---|---|
| trk | 716.1 | 664.4 (-7.2 %) | 730.2 | 730.2 |
| lanes_svf | 132.7 | 123.7 (-6.8 %) | 139.1 | 139.1 |
| AdditiveSynth | 459.4 | 444.4 (-3.3 %) | 300.9 | 300.9 |
| filterBank | 1906.3 | 1895.3 (-0.6 %) | 2159.0 | 2159.0 |
| graphicEqLab | 5305.0 | 5292.0 (-0.2 %) | 4315.5 | 4315.5 |
| rotary | 1012.4 | 1011.4 | 1009.5 | 1008.5 |
| tape_echo, shimmer, crybaby, flanger, dbmeter, fourSourcesToOcto | | unchanged | | unchanged |

trk: the second band-pair region allocates now (it was dropped: the reorder had hoisted the
independent bookkeeping above it, and a spilled input was reloaded inside it), and both pairs'
signal work runs in one region (180 paired operations), the two latch-copy groups in a second.
Merged with latch coalescing (agent/latchcoal, ADR-TC-LATCH-HOME; trial merge, not committed) trk
runs at 620.9 (latchcoal alone 660.7): there the fused band region does not allocate and the
trial keeps the two band-pair regions without the move (NOFUSE), the latch regions are gone. rotary: the L/R
mic and drum/horn pairings form (up to ~100 paired operations per stage, taps as gathers) but
do not allocate in its loop of 106 spill slots, so only the old 36-operation region stays; the
hand assembly runs the whole loop in SIMD mode with interleaved state (research
asm-ref/rotary/REPORT.md). PEYEN cannot stay set across code with stores or branches (a SISD
store in SIMD mode also writes the next word, a branch in SIMD mode tests both PEs), hence the
move of the lane work instead of a longer region.

## SHARC+ (`-mcpu=adsp-2156x`, sharcplus_cycles, 2026-12-05)

`sharc-bench` SHARC+ runs (`sim::run_on_sharc_plus`) now link as `-mcpu=adsp-2156x` links:
ADSP-21569 memory map, SHARC+ crt0, run-time library and libm, F1-active loops; the simulator
(open-sharc-sim) charges loop exits by loop mode. Every kernel at -O2,
outputs equal the sir interpreter bit for bit; full tables in docs/sharc-plus.md.

| measurement | before (21469 layout) | now (21569 layout) |
|---|---|---|
| 2146x schedule -> SHARC+ schedule, 20 kernels | 3686389 -> 3414192 (-7.4 %) | 3106842 -> 2921787 (-6.0 %) |
| 2146x schedule -> SHARC+ schedule, all 31 kernels | wavenet_layers stopped (0xBC000) | 4045412 -> 3810847 (-5.8 %) |
| E2-active -> F1-active loops (SHARC+ schedule) | 3275253 -> 3129812 (-4.4 %, 29 kernels, scratch simulator) | 4003259 -> 3810847 (-4.8 %, 31 kernels) |

Largest SHARC+ schedule gains: faust_schroeder -38.1 %, fir_cab -31.7 %, fir128 -30.6 %,
faust_string -20.9 %, wn1x1 -19.8 %. Slower: wavenet_layers +1.8 %, wn1x1_pair +1.5 %,
node_mix +0.5 %, fir_cab_pm +0.1 %. The 2146x production target and its golden output are
unchanged (golden_2146x).

## Small code-generation items (off by default, 2026-12-19)

The defaults have changed since: filled toggles, post-modify past pointer steps and shared
offsets are on for both CPUs (REQ-TC-1335), and steady re-entry too (REQ-TC-1335 on the
adsp-2156x, REQ-TC-1372 on the adsp-2146x). `sir::clock::settings::CODEGEN` holds the current
defaults (docs/design/clocking.md 4.25).

General mechanisms against inefficiencies that a Faust rotary speaker showed next to its
hand-written assembly, each behind its own setting and off by default (with them off, 0 of
192 listings differ).

- **Filled SIMD toggles** (`SHARC_CC_MODE_FILL=1`, crate `modefill`, REQ-TC-1280). A SIMD
  region starts `BIT SET MODE1 PEYEN; NOP` and ends `BIT CLR MODE1 PEYEN; NOP`, because the
  instruction after a MODE1 write still runs in the old mode (PGR A-31). A DAG `MODIFY` of an
  index register other than I6/I7 does the same in either mode (PGR 6-26, sharc-as H4-H6),
  even when an interrupt between the two lets it run in the new mode. So the nearest such
  `MODIFY` before or after the toggle can take the NOP's place if nothing it passes depends
  on it. The run after the slot is then reordered again (crate::dagdist). The fill is kept
  only if the DAG and result stalls around it do not grow and no more PM-bus conflicts miss
  the instruction cache. The toggle is marked filled and emitted without its NOP. The final
  check (crate::loopcheck) requires a mode-free instruction after a filled toggle. Code that
  runs from external memory is left alone (two instructions of effect latency there).
- **Post-modify past other pointer steps** (`SHARC_CC_POSTMOD_PAST=1`, peep
  `find_post_modify`, REQ-TC-1281). The fold of `DM(0, Ix)` and a later `MODIFY(Ix, c)` into
  `DM(Ix, c)` stopped at the first `MODIFY` of any register. A loop's pointer steps are often
  adjacent (`MODIFY(I8, 1); MODIFY(I9, 1)`), so only the first store folded. The scan now
  passes a `MODIFY` of another register. It still stops at anything that touches `Ix`, at a
  branch, at a label and at raw code.
- **Shared tap offsets** (`SIR_SHARE_OFFSETS=1`, sir `reassoc::share_offsets`, right after
  `delay_taps`, REQ-TC-1282). The delay-line taps of one write position compute
  `((x - y) + c) & mask`, with the same `x` and `c` for a whole group. Two or more such
  wrapping chains become one `s = x + c` and one `s - y` per chain. The `s = x + c` goes
  right before the first chain, in the block that dominates all of them. Placed at `x`'s
  definition it lengthened live ranges and cost spills (+2 / +3 instructions in rotary's
  steady loop). The rewrite is exact in wrapping arithmetic.
- **Steady copies entered after the first iterations** (`SIR_STEADY_REENTRY=1`, sir
  `unswitch` and `steadymem`, REQ-TC-1283). A loop can be versioned on a steady state: a
  header parameter that every latch sets to one constant, or memory words that every
  iteration stores one constant to. Until now its general copy ran the whole first call. Now
  the general copy's back edges go to the steady copy. For a parameter they go there
  directly, since it holds the constant after one iteration. For memory they go after a test
  of the words, and only when every word is stored in a block that dominates each latch, so
  the words settle. The general copy then runs only Faust's first sample.

Rotary (Faust, `-O2 -ffast-math`, outputs bit-identical, hash a038b3a2): cycles per sample of
the compute function on the adsp-2146x / adsp-2156x, and the number of the 192 identity
listings that change with the setting:

| setting | cycles per sample | listings changed |
|---|---|---|
| none (main) | 542.5 / 582.6 | 0 |
| `SHARC_CC_MODE_FILL=1` | 545.6 / 584.8 | 13 |
| `SHARC_CC_POSTMOD_PAST=1` | 540.4 / 585.4 | 93 |
| `SIR_SHARE_OFFSETS=1` | 541.2 / 580.9 | 12 |
| `SIR_STEADY_REENTRY=1` | 557.9 / 577.8 | 8 |
| all four | 545.0 / 576.9 | - |
| all but re-entry | 537.2 / 586.9 | - |
| post-modify and shared offsets | 539.3 / 580.9 | - |

Filled toggles shorten rotary's loops by 2 / 1 instructions (2146x 540 / 504 -> 538 / 503,
2156x 572 / 533 -> 571 / 532), but the simulator charges more than that saves. On the 2146x,
five PM-bus loads of the steady loop miss the instruction cache on every iteration (about
1100 stall cycles more per run): the NOP's word is gone, so the code after it moves up.
The compiler's cache estimate (crate::lib `pm_cached`) sees no new miss there, probably
because it places each conflict by the loop's static instruction positions and the loop
has inner jumps. Before the cache check was added, a fourth fill cost 548.3 cycles per
sample. On the 2156x, the PM loads after a fill stall where the compiler's DAG and result
stall estimate expects none. So the setting stays off until both estimates match the
simulator for code like this.

Post-modify stores save two instructions in rotary's steady loop on the 2146x
(540 / 504 -> 538 / 502). On the 2156x the allocator then picks another variant, whose
steady loop is one instruction longer (533 -> 534), and the result is +2.8.

Shared offsets shrink rotary's steady loop from 504 to 500 instructions on the 2146x and
from 533 to 532 on the 2156x.

Re-entry shortens the first call of rotary and gives the 2156x -4.8 cycles per sample. On
the 2146x, the allocation-variant cost model picks the struct-stream variant once the
general copy is no longer a DO loop (12531 against 12781 estimated). Its steady loop is
12 instructions longer (516 against 504), and the result is +15.4. The SIR of both steady
loops is the same, so the loss comes from that variant choice.

Together the effects do not add up, because each setting shifts the allocator's variant
choice and the code layout. With all four on, the 2156x gains 5.7 cycles per sample and
the 2146x loses 2.5. Without re-entry, the 2146x gains 5.3 and the 2156x loses 4.3.
Post-modify and shared offsets alone give -3.2 / -1.7. Every run gives the same
outputs.

## Cost model against the simulator (`SHARC_CC_COST_SIM=1`, off by default, 2026-12-20)

On by default for both CPUs since REQ-TC-1335 (the next section).

The compiler chooses between allocation variants, stream variants, slot fills and finish
orders by its cycle estimate (crate::lib `ordered_cost`). Several settings that shorten
rotary's loop did not lower its cycles because that estimate disagreed with the simulator.
Survey: research note survey-cost-model-2026-12-19.md (GCC DFA, LLVM SchedModel and
llvm-mca, I-cache placement, iterative compilation): on an in-order single-issue machine the
estimate is one cycle per issued word plus stalls plus front-end effects, so the errors are
missing terms, and the way to find them is per-address validation against an exact oracle.

**Measurement.** `SHARC_CC_COST_DUMP=<file>` (crate::costdump, REQ-TC-1310) appends, for each
emitted function, every instruction's word offset, its estimated executions and the terms of
the estimate, both as the settings have them and with the terms below. The simulator's
`sharc-bench --hot` profile gives the cycles and counts per address. Weighting the estimate
per execution with the simulator's counts leaves only the cycles beyond one per instruction
to compare. Rotary's `_computerotary` (main, `-O2 -ffast-math`), cycles beyond issue:

| | simulator | plain estimate | with the terms |
|---|---:|---:|---:|
| adsp-2146x, whole function | 9011 | 6280 (-1.97 % of its cycles) | 9281 (+0.19 %) |
| adsp-2146x, steady loop, per pass | 32.2 | 24.0 | 33.5 |
| adsp-2156x, whole function | 11474 | 9976 (-1.00 %) | 12148 (+0.45 %) |
| adsp-2156x, steady loop, per pass | 45.0 | 38.0 | 48.0 |

Summed over groups of equal counts, the absolute error falls from 2731 to 482 cycles
(2146x) and from 2330 to 722 (2156x). What the plain estimate got wrong:

- **Word offsets** (REQ-TC-1312). `emitted_words` counted the `;` between statements, so
  a SIMD toggle with its NOP was one word, and every PM-bus access after a SIMD region sat one
  word early per toggle in the instruction-cache estimate (`pm_cached`): up to ten words in
  rotary's steady loop. This is why the rot3 agent's filled toggles looked free to the
  compiler while five loads missed the cache: the cache estimate was right in principle but
  computed on the wrong addresses. The NOPs and the S copies were not counted as cycles
  either.
- **Mode writes and whole-instruction hazards** (REQ-TC-1313), from sharc_isa::machine: the
  SIMD toggle's extra cycle (2146x), a conditional branch right after a compute (PGR 4-115),
  a fixed-point compute after a float multiply (PGR 4-118), and the multiplier-operand stall
  when the two computes of one multifunction instruction wrote both operands (PGR 4-111; the
  scheduler's latency looks at one compute at a time). The 2146x estimate had no result
  stalls at all.
- **Taken branches** (REQ-TC-1314): sharc_isa::machine `flow_cost`, an unconditional or
  backward jump taken, a forward conditional one half the time. On SHARC+ the branch
  predictor learns a loop's branches, so jumps inside loops cost nothing there.
- **SHARC+ conflicting fetch** (REQ-TC-1315): the fetch five words after a PM-bus access
  follows the executed path, so near a hardware loop's end it is at the loop's top. Rotary's
  2156x steady loop had a two-entry set that was really three, missing every pass.
- **Frequencies** (not changed): every loop counts ten passes. Rotary's general copy (the
  first call's 32 samples) weighs as much as the steady copy (224); with re-entry it runs one
  sample and still weighs ten. A probability hint on steady-state version branches with a
  loop-entry factor in `regalloc::frequencies` was tried. It changed rotary's default code on
  neither CPU and made every re-entry combination on the 2156x slower (re-entry 581.9, with
  shared offsets 578.9, all four 588.7), so it was dropped. The re-entry choice on the 2156x
  is the one the frequencies still get wrong: re-entry's general copy runs once, and with
  both copies weighed ten the compiler picks an allocation 3.1 cycles per sample slower
  than the plain model's, which the new terms rank 30 estimate units cheaper.

Every constant comes from the target's timing model in sharc-isa, which the simulator
charges from too; no simulator code is used.

**Choices.** With the setting, rotary's default code is unchanged on both CPUs (identical
listings). With the small code-generation items of the previous section the choices change
(comp cycles per sample, outputs bit-identical, hash a038b3a2):

| setting | 2146x plain | 2146x with `SHARC_CC_COST_SIM=1` | 2156x plain | 2156x with |
|---|---:|---:|---:|---:|
| none | 542.5 | 542.5 | 582.6 | 582.6 |
| `SHARC_CC_MODE_FILL=1` | 545.6 | 542.2 | 584.8 | 582.6 |
| `SHARC_CC_POSTMOD_PAST=1` | 540.4 | 540.4 | 585.4 | 582.7 |
| `SIR_SHARE_OFFSETS=1` | 541.2 | 538.9 | 580.9 | 580.9 |
| `SIR_STEADY_REENTRY=1` | 557.9 | 557.9 | 577.8 | 580.9 |
| fill, post-modify, shared offsets | 537.2 | **534.5** | 586.9 | 578.3 |
| post-modify, shared offsets | 539.3 | 536.9 | 580.9 | 580.9 |
| fill, shared offsets | - | 536.4 | - | - |
| shared offsets, re-entry | - | - | - | **573.0** |
| all four | 545.0 | 544.1 | 576.9 | 573.0 |

The filled toggles no longer cost cycles: with the right word offsets the fill's cache check
refuses the fills that made PM loads miss (2156x: none kept, the code is main's). Post-modify
on the 2156x no longer picks the longer variant. With the new model, fill + post-modify +
shared offsets is the best setting that is the same on both CPUs: -8.0 / -4.3 cycles per
sample. trk (bench 118.5 / 135.0, held tone 139.3 / 159.5) is unchanged, outputs
bit-identical, with the new model alone and with those three items. Re-entry still costs
the 2146x 15 cycles: its steady loop is 516 instructions with every allocation tried (the
struct-stream variant the compiler takes, 516; without struct streams, 547), so that is the
allocation, not the choice.

## Cost model follow-ups (agent cost2, 2026-12-20)

What it took to make the cost model of the previous section the default, and what is left of
rotary's gap (target 526.3 / 565.0 comp cycles per sample).

- **`sharc-bench --all --cpu`** (REQ-TC-1330). `--all` measured every kernel on the default
  CPU whatever `--cpu` said; the 2156x numbers of earlier comparisons were 2146x numbers.
  Budgets are kept for the default CPU only, so another CPU reports "no budget" and does not
  fail.
- **Filled toggles at a loop's end** (REQ-TC-1331). With `SHARC_CC_MODE_FILL=1` a
  `MODIFY` could move into the slot of a toggle that was the last instruction of a hardware
  loop, which put the loop's end label before the toggle and left the `NOP` slot outside the
  loop (assembler: "compute or data move 1 instruction(s) after a MODE1 change"; biquad
  block, SVF voices, LSTM cell). Such a toggle is no longer filled, and loopcheck refuses it.
- **Close rotation choices** (`SHARC_CC_ROT_CLOSE=1`, REQ-TC-1332). The rotation variant
  tried the windows of regalloc::ROTATE_WINDOWS and kept the cheaper estimate. With the
  simulator's terms the Schroeder reverb's two windows were one unit apart before the finish
  passes (1234 / 1235) and 58 apart after them (1099 / 1041), so the 2156x took the worse one
  (+4.8 %). With the setting, every window whose estimate is within the runner-up margin is
  finished once (finish_function, without the stream variants); one whose finished code
  is cheaper beyond the same margin replaces the estimate's choice, and only that
  allocation goes on to the later variant choices (rotary's 2156x tie, 13931 against
  13933 finished, keeps the estimate's choice; a version taking any cheaper one sent the
  later choices 5.9 cycles a sample slower). A first version passed every close
  window on as a runner-up: each went through the hard-wired-M and multiplier/ALU searches
  and was finished with all stream variants, which made the clocking tests
  (clockk_sim `lean_calls`, `written_through`) 65 % slower and over CI's limit; decided
  where it is made, the setting adds 3 % there (`lean_calls` 678 s without it, 698 s with
  it, 1190 s with the first version; release build, one thread).
- **Multiplier-operand distance** (`SHARC_CC_MUL_DIST=1`, REQ-TC-1333, off). The post-pack
  reorder and the modulo scheduler count PGR 4-111's stall. It removes 6 of 19 such pairs from
  rotary's 2146x listing (the rest are in cold code) without changing its cycles. On SHARC+
  the stall is a result latency that the list scheduler already sees; counting it there too
  made rotary 1.2 cycles slower, so it does not act where crate::postsched runs.
- **One settings table** (REQ-TC-1334). The code-generation switches read
  sir::clock::settings CODEGEN, which can hold a default per CPU (`Setting::cpu`); the
  environment still overrides.
- **Stack budgets with the simulator's terms.** `node_mix -ffast-math` (31 to 103 stack
  accesses) and `piano_longit -ffast-math` (172 to 243) take the LRU allocation. node_mix
  reloads two constants that the register file cannot keep, three loads per pass over 24
  passes, each in an instruction that issues anyway: the estimate says 68 cycles fewer, the
  simulator 68 (7250 to 7182). piano_longit's `_longit_process` saves and restores five more
  callee-saved registers over its 8 calls (80 accesses, no stall) for a loop that is
  432 cycles shorter in all (72878 to 72446). Each access is counted, and no instruction
  stalls on one, so the budgets are re-accepted rather than the choice blocked.
- **Loop frequencies** (not changed). Every loop still counts ten passes. An exact-trip
  experiment that counted the general copy of a re-entered loop once made rotary's 2146x
  slower (550.0 against 544.1): with the general copy cheap, the allocator gave the steady
  copy the registers of the general one's spill code. A useful weighting needs the steady copy's
  share of the trips from the version structure, not only fewer passes for the other copy.
- **Re-entry on the 2146x** (not changed). With all of the above, re-entry's steady loop is
  508 instructions against 501 without it (52 stack accesses against 50). The general
  copy's back edges enter the steady copy, so its values must sit where the steady copy
  expects them, and the variant the compiler takes is the multiply-fused one, not the
  struct-stream one (interleave estimates 13043 against 12863 there; forced, it is also 508).
  That is the allocation of a loop with two entries.

**Defaults** (REQ-TC-1335). The simulator's terms, close rotation choices, filled toggles,
post-modify past pointer steps and shared offsets are on for both CPUs; steady re-entry is on
for the adsp-2156x only; the multiplier-operand distance stays off. Any of them at `0` in
the environment gives the earlier code. Rotary comp cycles per sample (outputs bit-identical,
a038b3a2):

| | adsp-2146x | adsp-2156x |
|---|---:|---:|
| target (hand assembly) | 526.3 | 565.0 |
| before | 542.5 | 582.6 |
| defaults | **534.5** | **573.0** |
| defaults with re-entry on the 2146x | 544.1 | - |
| defaults without re-entry on the 2156x | - | 578.3 |

trk is unchanged on both CPUs (bench 118.5 / 135.0, held tone 139.3 / 159.5, outputs
5e6318e4 / 008d70a0). Benchmark kernels, against the earlier defaults (all three flag sets,
oracles passing on both CPUs): 2146x 62 of 93 runs changed, sum 7383194 to 7359336 (-0.32 %);
2156x 43 changed, sum 7361639 to 7329530 (-0.44 %). The largest losses: 2146x
`nam_layer -ffast-math` +1.0 % and `faust_schroeder -Os` +0.65 %; 2156x `shaper_os2 -O2`
+0.67 % and `eq_setup -Os` +0.62 %. nam_layer's comes from post-modify past pointer steps:
the code is 1296 instructions shorter, but two PM-bus loads of a 1024-pass loop now stall
a cycle each, which the cache estimate predicts as hits. The budgets and the table above
were re-accepted with the defaults, including the two stack counts explained above.

## Repeated immediates along the control flow, loop hints in the estimate (agent cost3, 2026-12-20)

Rotary against its target (526.3 / 565.0 comp cycles per sample) after the cost2 defaults
(534.5 / 573.0). Survey first: research note survey-regalloc-spill-2026-12-20.md (GCC IRA/LRA
and post-reload CSE, LLVM's greedy allocator with region splitting and spill placement by
block frequency).

Where the cycles are (simulator `--hot`, cycles per pass of the steady loop): 2146x 496
instructions + 24.2 stalls (224 passes, the general copy runs the other 32 at 554.7), 2156x
531 + 30.2 (255 passes; with re-entry the general copy runs one sample). The steady loops
load 97 / 124 constant-pool words and make 50 / 88 stack accesses a pass; most of those
share an instruction with a computation, so they cost cycles only through the scheduling
freedom and the memory slots they take.

- **Repeated immediates along the control flow** (`SHARC_CC_IMM_FLOW=1`, REQ-TC-1350). The
  allocator recreates a constant at each use, and cpool's `drop_repeated_immediates` dropped
  a repeat only in straight-line code: it forgot every register at a label and at every
  multifunction instruction, so in rotary's steady loop a pool word was loaded into a
  register that already held it (2146x 7, 2156x 4 such loads a pass, two of them alone in
  their instruction). The setting runs the same removal as a forward must-analysis over the
  allocator's control-flow graph, as GCC's post-reload CSE does. `SHARC_CC_IMM_REUSE=1`
  also drops a load whose value another data register holds, when its readers up to the
  register's next write in the block can read that one (a multifunction instruction only
  from the same operand group).
- **Loop hints in the estimate** (`SIR_LOOP_TRIPS=1`, REQ-TC-1351). Every loop counted ten
  passes in the cycle estimate that picks between finished variants. With re-entry the
  general copy runs one sample of a run but weighed as much as the steady copy, and with the
  filled-in immediates on the 2156x the estimate took a variant whose general copy was 7
  cycles a pass cheaper and whose steady loop was 13 dearer (581.7 against 573.0; the estimate
  itself was right per pass for both). sir now hints a steady copy's entry test as taken seven
  times in eight (a Faust DSP's general copy runs on its first call; above the cold threshold,
  so the cold-code passes leave it alone) and the re-entry test as taken 999 times in 1000,
  and `sir::freq::loop_hints` turns back-edge shares into expected trips (`1 / (1 - P)`, Wu
  and Larus 1994, LLVM BlockFrequencyInfo) and entry edges into the share of runs that enter
  a loop. Only the estimate (`regalloc::estimate_frequencies`) uses them: in the allocator's
  own frequencies the same weights gave the steady copy a worse allocation (2146x with
  re-entry 550.0 against 544.1, 2156x 578.9 against 573.0), as cost1 and cost2 found.

Rotary comp cycles per sample (outputs bit-identical, a038b3a2):

| setting | adsp-2146x | adsp-2156x |
|---|---:|---:|
| target | 526.3 | 565.0 |
| defaults (cost2) | 534.5 | 573.0 |
| `SHARC_CC_IMM_FLOW=1` | 530.6 | 581.7 |
| `SIR_LOOP_TRIPS=1` | 534.5 | 573.0 |
| both | **530.6** | 571.9 |
| both and `SHARC_CC_IMM_REUSE=1` | 531.8 | **570.1** |
| re-entry on the 2146x, both | 543.2 | - |

The kernels with both settings (`bench --all`, -O2, -O2 -ffast-math and -Os, 93 runs per
CPU, every oracle passes; base the cost2 defaults):

| | adsp-2146x | adsp-2156x |
|---|---:|---:|
| kernels changed | 14 | 20 |
| sum of cycles | 3166577 -> 3165615 | 4036471 -> 4032383 |
| best | shaper_os2 -O2 -0.80% | faust_string fast -0.76% |
| worst | nam_layer -O2 +0.67% | shaper_os4 fast +0.01% |

trk with both settings (cycles per sample, outputs unchanged, 5e6318e4 / 008d70a0): 2146x
bench 118.5 -> 118.5, tone 139.3 -> 139.2; 2156x bench 135.0 -> 134.9, tone 159.5 -> 159.4.
With `SHARC_CC_IMM_REUSE=1` as well the 2156x is 135.0 and 159.7: tone gets slower, so
reuse stays off although it brings rotary on the 2156x to 570.1. With all settings off, 192
of 192 listings of the identity set match the cost2 defaults byte for byte.

nam_layer -O2 on the 2146x (145127 -> 146096) is the instruction cache, not the immediates:
the variant with fewer loads issues 560 fewer instructions, but a 768-pass inner loop
(`F8 = F2 * F4, DM(I1, M6) = R1, R0 = PM(I11, M14)` and its neighbours) now misses on its
PM-bus conflicts, 1.9 cycles a pass the estimate puts at 0 (it counts them as cached).
The cause is not pinned down: either the estimate's placement of the loop (instruction
offsets before the late passes) or its two-way LRU model of the sets. Checking the cache
verdict on the final layout (lead 3 of this round) is the next step; with the settings off
nothing changes.

- **Fix-up calls in the estimate** (`SHARC_CC_COST_FIXUP=1`, REQ-TC-1352). The simulator
  stalls a division fix-up's `IF GE CALL` right after a compute as it does a conditional
  jump (PGR 4-115); the estimate did not, 4 cycles a pass in nam_layer's 256-pass loop (1024
  of its 2097-cycle error). No rotary or nam_layer choice changes with it.

Not done: allocating the 2146x re-entry loop as one loop with two entries (re-entry stays
9-13 cycles worse there with every setting; the steady loop itself gets 7 instructions
longer and the cause is not found), and the redundant stack reloads (the survey's
post-reload CSE extended to memory slots, and rematerialisation of pool loads into free
memory slots).

## First misses of cached PM conflicts, loop-local window registers (agent cost4, 2026-12-20)

Rotary against its target (526.3 / 565.0 comp cycles per sample) after the cost2 defaults with
`SHARC_CC_IMM_FLOW=1` and `SIR_LOOP_TRIPS=1` (530.6 / 571.9).

- **First misses of cached PM-bus conflicts** (`SHARC_CC_PM_ENTRY=1`, REQ-TC-1370). The
  nam_layer -O2 loss of the previous section (2146x, 145127 -> 146096) was not the layout: the
  cost dump, taken on the emitted code, has the right word offsets and still calls the inner
  loop's conflicts cached. The model was wrong. Persistence (Ferdinand and Wilhelm, the
  `sharc_isa::icache::persistent` test) only says that an access misses at most once per
  *entry* of the loop that holds it, and the estimate counted that as never. nam_layer's inner
  loop runs three passes per entry, 256 entries, and the outer loop loads its sets again, so
  each of its five conflicts missed on every entry (256 x 3 = 768 cycles against an estimate
  of 0). The setting takes an access's loops from the inside out while the cache holds it in
  each, and charges one miss per estimated entry of the outermost one (entries: the header's
  estimated executions over the loop's trips, `regalloc::loop_entries`). On SHARC+ the
  conflicting fetch follows the executed path, so an access near an inner loop's end fetches
  the loop's top on its passes and the code after the loop on its last one; both load the
  cache, and the enclosing loop's test counts both (without that, shaper_os4 -O2 on the 2156x
  took a variant whose inner conflicts missed on every entry, +2.1 %; with it +0.2 %). In
  rotary the cached conflicts of the steady loop do miss about once per call, as the model
  now says; no choice changes on the 2146x, and on the 2156x one variant moves (571.9 ->
  571.8).
- **Loop-local window registers** (`SHARC_CC_WINDOW_LOOP=1`, REQ-TC-1371). Why re-entry made the
  2146x steady loop longer (lead 2 of cost2 and cost3): an index window (crate::window) took
  only registers that no instruction of the *function* names. With re-entry the general
  copy is no longer a DO loop; the allocator gives its tap pointers I1, so the steady loop
  lost a window (two instead of three) and twelve state accesses through I0 with offsets
  outside six bits went into instructions of their own (steady loop 505 instructions against
  493 without re-entry). It was neither the choice nor the allocation of the two-entry loop.
  With the setting a window may take a register that no instruction of its loop names and
  that is dead after its DO, the rule crate::sstream already uses for its stream registers:
  the re-entered steady loop is 483 instructions, ten fewer than without re-entry, and the
  general copy runs one sample instead of the first call's 32.

Where rotary's spill and reload cycles are (steady loop, simulator `--hot`, per pass): most
stack and pool accesses share an instruction with a computation. Those that issue alone are
6 pool loads, 2 slot loads, 1 slot store, 4 immediates and 1 move on the 2146x (about 12 c/s),
and 12 pool loads, 6 slot loads, 4 slot stores and 5 immediates on the 2156x (about 27 c/s).
Redundant reloads of a slot or pool word that a register still holds are 0-2 per pass on the
2146x and 1 same-register and 3 other-register slot reloads on the 2156x (13 pool words in
another register, which `SHARC_CC_IMM_REUSE` covers). So post-reload CSE over slots has little
to gain here. Only 5 instructions of the 2146x steady loop are on a path that never runs, so
splitting live ranges around cold paths has nothing to work on either. What the 2156x spends
is spread through the loop: 88 slot accesses a pass against 50 on the 2146x, 120 pool loads
against 93, 36 multiply/ALU pairs against 71, and 23 cycles a pass of two-cycle result
stalls. The list scheduler that SHARC+ needs (without it the estimate is 679 against 567
a pass) leaves more values live than the 16 data registers hold. The next step there is a
pressure-aware SHARC+ schedule or region splitting by frequency (survey item 4), not a slot
CSE.

Rotary comp cycles per sample (outputs bit-identical, a038b3a2; base: the cost2 defaults with
`SHARC_CC_IMM_FLOW=1` and `SIR_LOOP_TRIPS=1`):

| setting | adsp-2146x | adsp-2156x |
|---|---:|---:|
| target | 526.3 | 565.0 |
| base | 530.6 | 571.9 |
| `SHARC_CC_PM_ENTRY=1` | 530.6 (same code) | 571.8 |
| `SHARC_CC_WINDOW_LOOP=1` | 530.6 (same code) | 571.9 (same code) |
| re-entry (`SIR_STEADY_REENTRY=1`) on the 2146x | 543.2 | (on by default) |
| re-entry and `SHARC_CC_WINDOW_LOOP=1` | **507.8** | - |
| all three | **507.8** | 571.8 |
| cost2 defaults, re-entry and `SHARC_CC_WINDOW_LOOP=1` | 511.6 | - |

Benchmark kernels (`bench --all`, -O2, -O2 -ffast-math and -Os, 93 runs per CPU, every oracle
passes) with all three against the base: 2146x 5 runs changed, all faster (nam_layer -O2
-0.66 %, -O2 -ffast-math -0.50 %, fdn8 -Os -0.20 %, faust_eqchain -0.14 %); 2156x 12 changed,
sum +0.007 %, worst eq_setup -O2 -ffast-math +0.97 % and shaper_os4 -O2 +0.18 % (both from
`SHARC_CC_PM_ENTRY`), best faust_eqchain -0.13 %.

trk (cycles per sample, outputs 5e6318e4 / 008d70a0 unchanged, each run with a fresh clock
profile): 2146x bench 118.5 -> 118.6, held tone 139.2 -> 139.2; 2156x bench 135.0 -> 135.0,
held tone 159.4 -> 159.9. `SHARC_CC_PM_ENTRY` and re-entry change nothing in trk. With
`SHARC_CC_WINDOW_LOOP` `_computetrk` takes one window more: its own cycles stay the same, but
it is one word longer, and every function after it moves by a word. The clocked kernels
behind it are then slower with the same code (2146x `_ckcomputetrk_1q` +16 cycles in 256
samples; 2156x `_ckcomputetrk_1_exact` +1188 and `_computetrk` +747 in the held tone). That
is placement in the instruction cache across functions, which the estimate does not see
because it works per function.

**Defaults** (REQ-TC-1353). `SHARC_CC_IMM_FLOW` and `SIR_LOOP_TRIPS` are on for both CPUs;
`SHARC_CC_IMM_REUSE` and `SHARC_CC_COST_FIXUP` stay off. Either at `0` in the environment
gives the earlier code. Measured on the cost2 defaults (main d466797e), outputs bit-identical:

| | adsp-2146x | adsp-2156x |
|---|---:|---:|
| rotary comp, before | 534.5 | 573.0 |
| rotary comp, defaults | **530.6** | **571.9** |
| trk bench, before -> defaults | 118.5 -> 118.5 | 135.0 -> 134.9 |
| trk held tone, before -> defaults | 139.3 -> 139.2 | 159.5 -> 159.4 |

`SHARC_CC_IMM_FLOW` alone makes the 2156x slower (581.7): it is the loop hints that keep
the variant choice right, so the two go on together. `SHARC_CC_COST_FIXUP` changes no
rotary or trk choice and stays off. Benchmark kernels against main (all three flag sets,
every oracle passes on both CPUs): 2146x 14 of 93 runs changed, all-run sum 8799267 to
8796727 (-0.03 %); 2156x 20 changed, 10705940 to 10702332 (-0.03 %). The only losses:
2146x `nam_layer -O2` +0.67 % (the instruction cache verdict described above) and 2156x
`shaper_os4 -ffast-math` +0.01 %. The budgets and the table above were re-accepted with the
defaults; four stack counts fell (`shaper_os2 -O2` 2999 to 2735, `nam_layer -O2` 11789 to
9717, `nam_layer -ffast-math` 5829 to 5573, `eq_setup -ffast-math` 4279 to 3895), none rose.

Compile time: the two slowest clockk_sim tests take a quarter longer with the defaults
(CPU seconds, release, one thread: `lean_calls_match_the_interpreter` 685 to 863,
`written_through_records_match_the_interpreter` 706 to 879; with `SHARC_CC_IMM_FLOW=0`
647, with `SIR_LOOP_TRIPS=0` 867). It is not the analysis itself (cpool is under 1 % of
the samples) but the least-recently-freed probe (`lru_verdict`): the immediates dropped
along the control flow bring two of the test's four `f` programs from +1.37 % and +1.28 %
(far: allocation order only) to +0.94 % and +0.87 %, inside `LRU_MARGIN_PERMILLE`, so
`f` is compiled both ways (`modes_hand_off_at_every_sample_and_match_the_interpreter` 452
to 650 s).

**Defaults on the adsp-2146x** (REQ-TC-1372). Re-entry (`SIR_STEADY_REENTRY`),
`SHARC_CC_WINDOW_LOOP` and `SHARC_CC_PM_ENTRY` are on for the adsp-2146x; on the adsp-2156x
re-entry was already on and the other two stay off. Each at `0` in the environment gives the
earlier code. Measured against the REQ-TC-1353 defaults (main 954fa49b), outputs
bit-identical:

| | adsp-2146x | adsp-2156x |
|---|---:|---:|
| rotary comp, before | 530.6 | 571.9 |
| rotary comp, defaults | **507.8** | 571.9 (same code) |
| trk bench, before -> defaults | 118.5 -> 118.6 | 134.9 -> 134.9 |
| trk held tone, before -> defaults | 139.2 -> 139.2 | 159.4 -> 159.4 |

Re-entry alone makes the 2146x slower (543.2): the steady loop loses an index window to the
function-wide register rule, which `SHARC_CC_WINDOW_LOOP` lifts, so the two go on together.
The trk bench rise on the 2146x is placement only: `_computetrk` takes one more window and
is a word longer, every function after it moves, and `_ckcomputetrk_1q` runs the same code
16 cycles slower in 256 samples (see above). Benchmark kernels (all three flag sets, every
oracle passes on both CPUs): 2146x 5 of 93 runs changed, all faster (`nam_layer -O2`
-0.66 %, `-ffast-math` -0.50 %, `fdn8 -Os` -0.20 %, `faust_eqchain` -0.14 % twice), all-run
sum 8796727 to 8794950; 2156x unchanged. Two stack counts rose with fewer cycles:
`nam_layer -O2` 9717 to 11789 and `-ffast-math` 5573 to 5829, back to the variant taken
before REQ-TC-1353, whose inner-loop conflicts the first-miss term now charges.

## Rounding-mode placement (2026-12-22)

40-bit arithmetic needs MODE1 RND32 clear, `float` arithmetic needs it set, and the ABI has it
set at every call and return. Instruction selection puts each 40-bit operation in a window of its
own (`BIT CLR; NOP; op; BIT SET; NOP`). `crates/sharc-cc/src/rndmode.rs` takes the windows out
and places the switches for the whole function (REQ-TC-1540 to 1544).

**What needs which mode** (per instruction; the classes are checked against `sir::arith` in
`rndmode/tests.rs`):

| Instructions | Need |
|---|---|
| float add, subtract, multiply; 64-bit float operations (ADSP-2156x) | the mode of their type |
| `PASS`, negation, `ABS`, `MIN`, `MAX`, `CLIP`, `COPYSIGN`, `COMP`, `SCALB`, `FIX`, `TRUNC`, `MANT`, `LOGB`, `RECIPS`, `RSQRTS` | the mode of their type, none when every float operand is known to be a 32-bit value |
| `FLOAT` (rounds at the 40-bit boundary in either mode), `RND`, integer, shift and fixed-point operations, moves, memory accesses | none (PGR 3-37, 11-33) |
| calls, returns, assembly | RND32 set |

A load gives a 32-bit value unless its register is marked as 40 bits wide: a native 40-bit word
keeps its low bits. (v0.3.0 and v0.3.1 took every load for a 32-bit value.)

A `float` sum may not run in 40-bit mode with a `RND` behind it: that rounds twice, which in
general is harmless only if the first rounding keeps 2 * 24 + 1 = 49 bits (Figueroa 1995), and
the format has 32. A product has up to 48 bits, with the same result.

**Method.** With two modes the cheapest placement is a minimum cut: the operations are the two
terminals, the points between them and the control-flow edges the capacities (cycles of a switch
times the estimated executions; without profile hints every way out of a branch counts alike, so a
switch only one arm needs stands in that arm). Lazy code motion, which GCC's mode switching uses, does not put
a switch on a path that had none, and so cannot always leave a loop; here a switch has no effect
but on the mode, so the cut needs no such rule. Bank selection has the same form (Scholz,
Burgstaller and Xue, minimal placement of bank selection instructions). A switch costs its issue
cycle, the NOP of its effect latency (two in external memory) and what a MODE1 write stalls (one
cycle on ADSP-2146x, five on ADSP-2156x). A separate forward analysis then checks the mode of
every instruction on every path.

Before that, independent `float` and 40-bit operations of straight code are grouped by mode
(`rndmode/cluster.rs`), and a `float` operand of 40-bit arithmetic needs no `PASS`
(`isel/conv.rs`). The pass runs before the loop passes, so iteration pairing, the modulo
scheduler and the packer see a 40-bit loop as a `float` one.

**Cycles** of the programs of `crates/sharc-cc/tests/rnd40_programs`, 48 elements each, the
40-bit loads and stores (two words through PX) included. "float" is the same loop computed in
`float`, with its results still stored as 40-bit values. `rnd40_sim.rs` holds the budgets of the
dot product and the biquad.

| Loop | 2146x before | after | float | 2156x before | after | float |
|---|---|---|---|---|---|---|
| dot | 542 | 123 | 118 | 973 | 132 | 121 |
| dot of 40-bit arrays | 1022 | 738 | 835 | 1547 | 792 | 843 |
| biquad | 1191 | 726 | 667 | 1808 | 877 | 858 |
| gain | 733 | 403 | 446 | 1116 | 458 | 541 |
| float gain | 694 | 493 | 487 | 935 | 576 | 540 |
| nested | 6262 | 1322 | 1317 | 12022 | 2009 | 2096 |
| nested, float outside | 19130 | 3680 | 3098 | 37629 | 6109 | 5581 |
| mixed | 742 | 644 | 229 | 1222 | 1124 | 327 |
| interleaved | 1632 | 1344 | 1532 | 2544 | 1727 | 1966 |
| calls | 3689 | 3403 | 1929 | 5369 | 4731 | 2480 |
| divisions | 19513 | 18887 | 18883 | 21913 | 20709 | 20837 |
| break and continue | 1117 | 765 | 755 | 1683 | 781 | 763 |
| early return | 3091 | 3073 | 3287 | 4236 | 4024 | 4238 |
| arms of either type | 1097 | 1095 | 1130 | 1476 | 1474 | 1551 |
| cold float arm | 1136 | 858 | 1132 | 1456 | 857 | 1596 |
| volatile | 1797 | 1129 | 736 | 2576 | 1100 | 700 |
| float moves in 40-bit code | 934 | 219 | 211 | 1702 | 273 | 259 |

A loop that really needs both modes in every iteration ("mixed", "calls", "arms of either type")
keeps two switches per iteration. A 40-bit loop with accesses to 40-bit arrays is pipelined too:
its moves through PX are operations of the modulo scheduler ("40-bit memory" below). The 40-bit libm functions take up to
43 % fewer cycles (docs/libm.md).

## 40-bit memory (2026-12-22)

A 40-bit float is two words in memory, the long-word image of PX (docs/abi.md, "40-bit values in
memory"; ADR-TC-MEM40, REQ-TC-1520 to 1525, 1533). An aligned object whose address is certainly
in internal memory moves with `PX = DM(a) (LW)` and `Rn = PX`; a stack argument, a variadic
argument, a spilled value and an lvalue that may be in external memory (an object in a `.ext*`
section or of another translation unit, a pointer of which nothing is known) move through the two
halves of PX, as the long-word modifier does not apply to external memory. The moves through PX
are operations of the modulo scheduler, so a loop's loads and stores overlap with its
arithmetic, and a pointer through an array steps by 2 through a modify register that is loaded
before the loop ("Scheduling the moves through PX" below).

Cycles per element on the simulator (`crates/sharc-cc/tests/mem40_cycles.rs`: the difference of
two runs with 16 and 48 elements; every result equals the SIR interpreter's). Each kernel is
measured with the long-word move and again with every 40-bit access through the halves (the
same module with the alignment flags of its loads and stores dropped); the 32-bit column is the
same source with `-fdouble=32`. In brackets: before the moves through PX were scheduled as
below. The first layout (bits 39-8, then bits 7-0 in the low byte: four instructions a load or
store, PX outside the schedulers, the rounding-mode windows inside the loops) took 14 and 15
cycles an element on a hand-written dot product.

| Loop | per | 2146x long word | 2156x long word | 2146x halves | 2156x halves | 2146x 32-bit | 2156x 32-bit |
|---|---|---|---|---|---|---|---|
| dot product | element | 4 | 4 | 6 | 6 | 2 | 2 |
| biquad cascade, coefficients and state in a structure | section | 20 (39) | 21 (32) | 31 (39) | 30 (37) | 13 | 17 |
| FIR, 16 taps | sample | 76 (170) | 77 (219) | 108 (202) | 110 (270) | 18.5 | 9.25 |
| `double` times `float` | element | 5 | 5 (6) | 7 | 7 (8) | 1.5 | 1.5 |
| `double` in a structure with a `float` | element | 3 | 3 | 4 | 4 | 2 | 2 |
| `double` live across a call | element | 48 (52) | 66 (69) | 49 (53) | 67 (70) | 23 | 26 |
| copy | element | 4 | 4 | 6 | 6 | 1 | 0.16 |
| a x + y | element | 6 (7) | 6 (8) | 9 (10) | 9 (11) | 1.5 | 1.5 |
| dot product through pointers of which nothing is known | element | 6 | 6 | 6 | 6 | 2 | 2 |

The dot product's body is four instructions an element (`F1 = F2 * F4, PX = DM(I4, M4) (LW);
F0 = F0 + F1, R2 = PX; PX = DM(I0, M4) (LW); R4 = PX`): one PX, so two instructions a value
loaded, against one dual move for both values in the 32-bit build. That factor of two to four on
streaming loops is the cost of the default layout; it does not go lower with one PX. The
kernels of the table are static functions with one caller, which the whole-program
specialisation knows to work on global arrays; the last row is the same dot product called
through a function pointer, three instructions a value loaded.

### Scheduling the moves through PX

Where the cycles of the biquad, the FIR and a x + y went, and what was changed (REQ-TC-1560 to
1566, ADR-TC-PX-RESOURCE):

- **FIR: the index of a two-word element in a loop nest.** `x[j + i]` reaches strength reduction
  as `(j + i) * 2`; the pass matched a sum whose counter term carries the scale (`2 * j + i`)
  but not a scaled sum, so every tap multiplied, moved the address to an index register and
  stalled on it (9 instructions and two address-register stalls a tap on ADSP-2146x; the inner
  loop was never straight-line code). The scaled sum that addresses a 40-bit value is now a
  pointer stepped once per iteration (`sir/src/opt/iv.rs`, `scaled_sum`): four instructions a
  tap with the long-word move, six through the halves. For one-word elements the index stays
  as it was, so that code without 40-bit values does not change.
- **Biquad: one modify register per distinct step.** A move of PX has no immediate post-modify
  (type 4 takes data registers), so a post-modify chain over the nine operands of a section
  needed seven modify registers; the allocator has two free and loaded a constant before each
  access (five instructions an operand, and an address-register stall each on ADSP-2146x). The
  first access of such a chain now post-modifies by the whole step of the iteration and the
  others address by offset from the stepped pointer (`sched/postmod.rs`, `led`): one register,
  loaded before the outermost loop around the chain.
- **PX as a register.** PX1 and PX2 were registers with exact dependences, which chained every
  move of a body into one recurrence in the order of the source. A *web* is one value in one
  half of PX (its writer and its readers); between webs there is no order, only a reservation
  of the half from the writer to the last reader, modulo the kernel length (`sched/pxweb.rs`;
  the reservation of the dead flag writes). A body is planned both ways and the shorter kernel
  taken: a x + y is `PX = DM (LW); F = F * F, R = PX; PX = DM (LW); F = F + F, R = PX; PX = R;
  DM = PX (LW)` in two stages.
- **Straight-line code** (a biquad section outside a loop, the code around a call) had no
  scheduler: nothing shares an instruction with a move of PX in the order of the source. A run
  with such moves is scheduled by the modulo scheduler's search as a body that runs once
  (`sched/pxrun.rs`), before allocation and again after it, where the spills, reloads and stack
  arguments are. The moves keep their order unless any order is shorter and holds no more
  values in data registers than the run did or the ABI leaves unsaved.
- **Moves that repeat what PX holds** (`pxfwd.rs`): a value stored twice transfers once, and a
  reload of the words a half still holds is dropped.
- **Spill code.** With other work between a move of PX and its transfer, the reload or the
  store of a spilled 40-bit value could land where PX is held. It is placed where PX is free
  (`regalloc/pxsafe.rs`); a function with no such place is compiled again with every move of PX
  next to its transfer.

What is left:

- A copy keeps `R0 = PX; PX = R0` between the load and the store (two of its four
  instructions). `PX = R0` clears the 24 bits of PX1 below the value, which the layout has
  written as zero (REQ-TC-1520); PX loaded from memory may hold anything there. Storing PX as it
  was loaded would make a copy two instructions and needs that rule changed first.
- A value live across a call is saved through the halves (three instructions each way), as the
  parity of a frame offset is not known, and the callee-saved registers keep 32 bits. The
  32-bit build of that row takes 23 and 26 cycles: the call and the callee.
- The biquad section is at the floor of one PX: 18 of its 20 instructions are the moves of
  its nine memory operands with the long-word move (two each), 27 of 31 through the halves.
- The FIR's inner loop is not unrolled: four instructions a tap is the floor of a 40-bit
  product sum with one PX (the dot product above), so 64 of the 76 cycles a sample; the rest
  is the code around the inner loop.

Code without a 40-bit type changes only where a 40-bit value is spilled: the library's `float`
functions that compute in 40 bits are inlined at `-O2`, and their spill code is now scheduled
with the code around it, with moves that repeat what PX holds left out. Against the compiler
before this change the listings of six bench kernels differ, at `-O2` only, on both processors
(none at `-O2 -ffast-math` or `-Os`), and so do `rt/dsp.c` (`sharc_powf` and the other 40-bit
functions) and `rt/rt.c` among the library's hashes. Cycles before and after, outputs
bit-identical:

| Kernel at `-O2` | 2146x cycles | 2146x stack accesses | 2156x cycles | 2156x stack accesses |
|---|---|---|---|---|
| `eq_setup.c` | 73 167 to 70 607 | 6 839 to 5 559 | 86 254 to 84 844 | 7 795 to 6 515 |
| `nam_layer.c` | 140 754 to 136 658 | 10 757 to 8 709 | 153 651 to 149 299 | 8 933 to 6 885 |
| `piano_longit.c` | 112 814, as before | 163 | 135 751, as before | 179 |
| `shaper_os2.c` | 63 964 to 61 916 | 2 999 to 1 975 | 71 343 to 68 018 | 3 799 to 2 775 |
| `shaper_os4.c` | 119 283 to 115 187 | 6 335 to 4 287 | 134 338 to 129 700 | 5 311 to 3 263 |
| `svf_voices.c` | 6 526, as before | 27 | 8 626, as before | 555 |

Compile time: a loop or a run with moves of PX is planned twice (PX as a resource and as a
register), so a source that is mostly 40-bit loops takes about twice the time in the compiler
(the nine kernels of the table above in one file: 3.4 s to 7.3 s of processor time). A function
without a move of PX is not planned again.

### Native 40-bit objects

The same kernels with their arrays in native 40-bit objects (`__dm40` for the data, `__pm40`
for the coefficients; docs/abi.md, "Native 40-bit objects"; REQ-TC-1526 to 1530): one memory
word a value in a block the start-up code made 40 bits wide, one data-register move a load
or store. The third build of `mem40_cycles.rs`, with budgets of its own; the biquad there
keeps its five coefficients a section in a `__pm40` array and its two state words in a
`__dm40` array, as a native object is no structure member.

| Loop | per | 2146x native | 2156x native | 2146x default form | 2156x default form | 2146x 32-bit | 2156x 32-bit |
|---|---|---|---|---|---|---|---|
| dot product | element | 1 | 2 | 4 | 4 | 2 | 2 |
| biquad cascade | section | 12 | 17 | 20 | 21 | 13 | 17 |
| FIR, 16 taps | sample | 22.5 | 25.25 | 76 | 77 | 18.5 | 9.25 |
| `double` times `float` | element | 3 | 3 | 5 | 5 | 1.5 | 1.5 |
| copy | element | 2 | 2 | 4 | 4 | 1 | 0.16 |
| a x + y | element | 2 | 3 | 6 | 6 | 1.5 | 1.5 |
| `double` live across a call | element | 47 | 65 | 48 | 66 | 23 | 26 |

The native dot product and biquad are at the 32-bit build's cycles or below (the dot product
on ADSP-2146x is one cycle an element because data and coefficients are in different
memories, which the 32-bit source of the table does not ask for). The FIR is within a
quarter of the 32-bit build on ADSP-2146x; on ADSP-2156x the 32-bit build runs its inner
loop in SIMD, which 40-bit memory does not have (a SIMD access in an IMDW block makes only
the explicit access), and the same holds for copy and a x + y, where the 32-bit build moves
two lanes an instruction. `double` times `float` is three cycles as the `float` is converted
with a rounding instruction of its own. A value live across a call is saved through the
halves in both forms. The rows "double in a structure" and "any pointers" have no native
form.

A program with native objects has two memory blocks for the stack and the 32-bit data
where it had three, so the stack and `.data` share block 1 when `__dm40` data takes block 3.

The cycle table of "Rounding-mode placement" above was measured with the first layout. With this
one its biquad takes 541 cycles on ADSP-2146x and 692 on ADSP-2156x (726 and 877 there; the
budgets in `rnd40_sim.rs` are these numbers), its dot product of `float` arrays 123 and 132 as
before. Those programs read their 40-bit arrays from another translation unit, so they move
through the halves; with the arrays in the same unit the biquad takes 492 and 644.

**What changed for code without the option.** A source without a 40-bit type compiles as before
unless a 40-bit value reaches memory in it by another way: the library's `float` functions that
compute in 40 bits (`powf`, `tanhf`, `sinf`, `cosf` and others) are inlined at `-O2`, and where
such a value is spilled the spill is now three instructions (`PX = Rn; DM(a) = PX1;
DM(a + 1) = PX2`) where it was four, with the allocation around it changed. Of the 2146x output
hashes (`crates/sharc-bench/tests/golden_2146x.txt`, 114 entries) seven changed: `rt/rt.c` (the
40-bit helpers read the new words) and the `-O2` builds of `eq_setup.c`, `nam_layer.c`,
`piano_longit.c`, `shaper_os2.c`, `shaper_os4.c` and `svf_voices.c`; no `-ffast-math` or `-Os`
build of a kernel changed. The listings of the bench kernels for both processors at `-O2`,
`-O2 -ffast-math` and `-Os` were also compared with those of the compiler built from the base
commit: the same six kernels differ on ADSP-2156x, at `-O2` only. The outputs of every kernel are bit-identical
(`crates/sharc-bench/tests/kernels.rs`). Cycles of the changed kernels on ADSP-2146x:
`shaper_os2.c` 65 236 to 63 964 (stack accesses 2 735 to 2 999), `shaper_os4.c` 122 088 to
119 283 (6 575 to 6 335), `nam_layer.c` 145 127 to 140 754 (11 789 to 10 757), `eq_setup.c`
74 567 to 73 167 (6 767 to 6 839); `piano_longit.c` and `svf_voices.c` as before.

## 40-bit loops in both processing elements (2026-12-23)

A 40-bit access moves one value an instruction in SIMD mode as in SISD mode (a block of
40-bit words has only the explicit access, PGR 7-44; the long word of the default form goes
through the one PX register, PGR 7-48), so the vectoriser refused every loop that loads or
stores a 40-bit value. Such a loop is now built in two more forms, and kept in one of them
where its loop body comes out shorter (REQ-TC-1590 to 1597, ADR-TC-SIMD40; the survey, the
bound and the design are in docs/design/simd40.md):

- **lanes**: the computations of two iterations in PEx and PEy, every 40-bit value moved by
  an access of its own, PEy's through an exchange (`Rt <-> Sx`);
- **unrolled**: the body twice in SISD mode, with a partial sum for the second copy where
  the additions of a reduction may be reassociated. `-ffast-math` now says so for sums of
  40-bit floats, as it did for `float`; a 40-bit division stays correctly rounded.

The bound, in instructions an element: with `c` computation instructions (between the
larger of the multiplier and the ALU count, when every pair shares an instruction, and
their sum), `L` loaded and `S` stored values, a plain loop needs `max(c, m)` with `m` the
instructions that hold a memory move (native: one a value, or one for a DM and a PM value
together; default form: two a value), and a float sum adds a recurrence of one cycle
(ADSP-2146x) or two (ADSP-2156x, PRM table 4-36). The lanes form needs
`max(c, m + m') / 2` an element, with `m'` the moves of PEy's lane (native: two a value;
default form: three). It gains where the plain loop is as long as its computations.

Cycles an element on the simulator, before and now, ADSP-2146x / ADSP-2156x
(`crates/sharc-cc/tests/simd40_sim.rs`, which checks every word against the SIR interpreter
for trip counts 0, 1, 2, 3, 7, 8 and 33 and for pointers 0 to 3 elements apart, and keeps
the cycles as budgets; "before" is the same compiler with `SHARC_CC_NO_PAIR40=1`). The
bounds take the smallest `c`:

| Loop | c | L, S | native: bound SISD, paired | native before | native now | default: bound SISD, paired | default before | default now |
|---|---|---|---|---|---|---|---|---|
| polynomial, degree 7 | 5 to 8 | 1, 1 | 5, 3 | 8 / 15 | 5 / 8 | 5, 5 | 8 / 16 | 5 / 8 |
| the same, pointers into one array | 5 to 9 | 1, 1 | 5, 3 | 9 / 17 | 5.5 / 8.5 | 5, 5 | 9 / 18 | 6 / 9 |
| the same, unknown pointers | 5 to 9 | 1, 1 | 5, 3 | 9 / 17 | 5.5 / 8.5 | 6 (halves), 6 (unrolled) | 9 / 18 | 9 / 14 |
| two results, two invariants | 7 to 14 | 1, 2 | 7, 4.5 | 12 / 14 | 6.5 / 8.5 | 7, 7.5 | 12 / 15 | 9 / 10.5 |
| two neighbours of one stream | 5 to 9 | 2, 1 | 5, 4.5 | 7 / 8 | 5 / 6 | 6, 7.5 | 7 / 8 | 7 / 8 |
| clipped (two compares) | 7 to 11 | 1, 1 | 7, 3.5 | 10 / 10 | 5.5 / 5.5 | 7, 5 | 10 / 10 | 7.5 / 8 |
| sum of v v + v (x in DM, h in PM) | 2 to 4 | 2, 0 | 2, 2 | 3 / 5 | 3 / 3.5 | 4, 5 | 4 / 5 | 4 / 4 |
| dot product (x in DM, h in PM) | 1 to 2 | 2, 0 | 1 / 2, 2 | 1 / 2 | 1 / 2 | 4, 5 | 4 / 4 | 4 / 4 |

With `-ffast-math`, where it differs (the reductions; the other rows are as above):

| Loop | c | L, S | native: bound SISD, paired | native before | native now | default: bound SISD, paired | default before | default now |
|---|---|---|---|---|---|---|---|---|
| sum of v v + v (x in DM, h in PM) | 2 to 4 | 2, 0 | 2, 2 (two sums) | 3 / 5 | 2 / 3.5 | 4, 5 | 4 / 5 | 4 / 4 |
| dot product (x in DM, h in PM) | 1 to 2 | 2, 0 | 1 / 2, 1 (two sums) | 1 / 2 | 1 / 1 | 4, 5 | 4 / 4 | 4 / 4 |

- The loops as long as their computations run in 55 to 70 % of their cycles on the
  ADSP-2146x and in about half on the ADSP-2156x, where the plain loop also loses a cycle
  to every result its next operation reads at once and the second iteration fills those
  cycles. The results are bit-identical without `-ffast-math` (each value is computed by the
  source's operations in their order in one processing element).
- The native dot product on the ADSP-2156x reaches one cycle an element with `-ffast-math`
  (two partial sums in the unrolled form); without the option it stays at the two cycles of
  its recurrence.
- The gap to the bound of the native form is PEy's moves: two instructions a value where an
  explicit access of an S register would be one (docs/design/simd40.md, "Left out"), and
  multiplier/ALU pairs that the allocator's registers do not fit.

**Not gaining, and why.** The loops of "40-bit memory" above are as long as their memory
moves, and are compiled as before (the budgets of `mem40_cycles.rs` hold; the one row that
falls is the biquad cascade in the default form, see below): copy
(native 2 moves an element, 3 in lanes), a x + y (2 against 2.5), the dot product in the
default form (4 against 5) and in the native form on the ADSP-2146x (1 against 2), `double`
times `float` (32-bit accesses beside the 40-bit ones are not paired), the value live across a call (a call is
no straight-line body) and the FIR, whose inner loop of 16 taps is not bound by a
recurrence (25.25 cycles a sample is 1.6 a tap). The biquad cascade has no two independent
iterations (each section reads the result of the one before), so it has no lanes form; in
the default form its body unrolled is two instructions shorter than two plain ones, which
is 20 to 19 cycles a section on the ADSP-2146x, 21 to 19 on the ADSP-2156x and 30 to 28
there through the halves. A loop through pointers that may be in
external memory moves through the halves of PX, which pair in no SIMD form; it is unrolled
where that fills stall cycles (the polynomial through unknown pointers on the ADSP-2156x,
18 to 14).

**Choice.** The modulo scheduler plans the kernel of the plain loop and of both forms before
allocation; a form whose saving over the passes does not cover its set-up is not built.
The plan cannot know the registers, so after allocation the function is also compiled
without pairing, and a paired body that is not shorter than twice the plain one (in
instructions with the bundles split that the registers do not fit, plus SHARC+ result
stalls) is given up, for the other form or the plain loop. No loop measured here or in
`mem40_cycles.rs` got slower.

**Compile time.** A function with a loop that a form is planned to shorten is allocated
twice or more (paired, unpaired, and once more for each form given up); other functions
are compiled as before. The eight kernels of `simd40_sim.rs` in one file: 30 s to 55 s of processor time (native form, ADSP-2146x).
Code without a 40-bit access in a loop is not looked at.

## Two 40-bit channels in both processing elements (2026-12-23)

A recursive filter has no two independent iterations, so the forms above leave it alone.
Two channels through one filter are two results of one iteration computed by the same
operations; the lane pairer (`slp.rs`) now pairs them when their values are 40-bit ones
(`slp/lanes40.rs`, REQ-TC-1600 to 1606, ADR-TC-LANES40; bound and design in
docs/design/simd40.md, "Two results in one iteration"). One channel runs in PEx and the
other in PEy; every 40-bit value still moves by an access of its own, PEy's through an
exchange, and a value both channels read is loaded once (a broadcast load for a native
word, the transfer from PX for a long word).

Cycles for one stereo biquad section (five shared coefficients in PM, two states a
channel), unpaired and paired, `crates/sharc-cc/tests/stereo40_sim.rs` (budgets; "unpaired"
is the same compiler with the tests' switch `lanes40_off`):

| Cascade | ADSP-2146x native | ADSP-2146x default form | ADSP-2156x native | ADSP-2156x default form |
|---|---|---|---|---|
| a state array for each channel | 23 -> 21 | 42 -> 33 | 31 -> 22 | 48 -> 37 |
| interleaved state | 23 -> 21 | 42 -> 33 | 31 -> 22 | 48 -> 37 |
| state in structures (default form; coefficients native or default) | 32 -> 29 | 42 -> 33 | 42 -> 32 | 51 -> 37 |

- The default form gains most (about a fifth): the paired pass loads each coefficient once
  where the plain loop loads four of the five again for the second channel, and holds
  half the computations.
- The native form gains two instructions of 23 on the ADSP-2146x: the plain section is
  short already, and PEy's four state values cost an exchange each. On the ADSP-2156x the
  plain section also waits for results (31 cycles for 24 instructions), which the paired
  one mostly does not.
- By the bound the paired section is not below the best SISD one (12 against 10
  instructions native, 30 against 26 in the default form): the gain is against the code
  the compiler makes for eighteen computations in two recurrences. Explicit accesses of S
  registers would take the exchanges away (bound 10 native); they are not built.

**Not gaining.** A stereo FIR (2 instructions a tap native, 6 in the default form) and a
stereo gain (4 and 8 a frame) are as long as their moves; paired they would be 3 and 7 a
tap, 6 and 10 a frame. The planner leaves them alone. Channels through pointers that may
meet, or that may point into external memory, are not paired.

**Results** are the bits of the unpaired loop, with or without `-ffast-math`: the test
compares every word with the SIR interpreter for the program compiled as chosen, with the
pairing off and with every possible pairing kept (the FIR, the gain, a kernel with a
shared value behind another pointer and one with 32-bit weights included).

**Compile time.** As above: a function with a loop that is planned to gain is allocated
twice, and the paired form is planned on scratch copies before that. Processor time on a
loaded machine, ADSP-2146x, with all 40-bit pairing off (`SHARC_CC_NO_PAIR40=1`) and as
it is now: one file with the stereo cascade alone 1.2 s and 4.5 s (native), 3.2 s and 17 s
(default form, where the forms of the section above were tried before this change too);
the nine kernels of `stereo40_sim.rs` in one file 16 s and 39 s (native), 31 s and 79 s
(default form). Over random stereo loops compiled on public CI machines, a file took 1.6 times as
long as with the pairing off at the median, 5 times at the 90th percentile and 37 times in the
worst case; against v0.3.1, which pairs iterations already, 1.2 times, 2.6 times and 12 times.
Functions without a loop of 40-bit values are compiled as before.

## 40-bit division and square root (2026-12-22)

`__sharc_fdiv40` and `__sharc_fsqrt40` (libsharc-rt `rt.c`) were C: a float estimate, then
64-bit integer remainders and, for results that do not end early, digits one at a time. They are
now straight-line assembly, still correctly rounded: a `RECIPS` / `RSQRTS` seed, Newton steps
in 24-bit floats, a 24-bit estimate, its exact remainder modulo 2^32 from the integer
multiplier, a second digit, and one exact comparison for the last bit. The derivation with
its error bounds is in docs/libm.md, "Division and square root of the 40-bit format".

Cycles per call, call and return included (sharc-cc `tests/f40_exact.rs`, which holds the
budgets: 512 operands with random significands; the old routines measured by the same test on
the same compiler, ADSP-2146x only):

| routine | before (2146x) | ADSP-2146x | ADSP-2156x |
|---|---|---|---|
| `__sharc_fdiv40` | 361 | 95 | 103 |
| `__sharc_fsqrt40` | 1147 | 78 | 93 |

(An older note above gives 348 and 445 cycles for one call each with the operands 1.5 and 3.0.)

The 40-bit library functions that divide or take a root (cycles per call, 2146x / 2156x,
`tests/libm40_sim.rs`, `tests/libm40b.rs`; both columns with the compiler of this commit):

| function | before | now |
|---|---|---|
| sqrt (through `&sqrt`) | 1026 / 1045 | 112 / 132 |
| hypot | 1705 / 1905 | 623 / 847 |
| asinh | 2028 / 2243 | 746 / 913 |
| acosh | 2054 / 2266 | 742 / 912 |
| atanh | 1224 / 1479 | 685 / 839 |
| tan | 942 / 1119 | 669 / 784 |
| tanh | 866 / 1070 | 614 / 761 |
| atan | 491 / 590 | 234 / 283 |
| atan2 | 713 / 833 | 440 / 513 |

Their results are the same bits as before (a correctly rounded result has one value); the
sources of those functions did not change. The float library gained `asinhf`, `acoshf` and
`atanhf` (275, 273 and 245 cycles per call on the 2146x; docs/libm.md).
