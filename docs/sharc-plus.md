# SHARC+ (`-mcpu=adsp-2156x`)

Status of the SHARC+ target; the plan is `research/piano-dsp/3-sharc-plus.md` (outside this
repository). The ADSP-2146x stays the production target: `crates/sharc-bench/tests/golden_2146x.rs`
holds its output byte-identical.

| phase | state |
|---|---|
| 0 target description, timing trait | `sharc_isa::target`, `sharc_isa::machine` |
| 1 ISA, assembler, disassembler | forms 3b/3d/4b/4d/7d/14d/19a/22a/26a, 64-bit computes (docs/assembler.md) |
| 3 linker | `crates/sharc-ld/mem/adsp21569.mem` (ADSP-21569) |
| 4 loader | `sharc-romldr`, `sharc_ldr::rom` (boot ROM block headers) |
| 5 run-time | `libsharc-rt/src/sharcplus/` (docs/abi.md, SHARC+ section) |
| 6 compiler | `double` model `sir::dpplus`; the modulo scheduler spaces SHARC+ stalls (below); inline 64-bit float on register pairs; SHARC+ call and return sequence (below) |

## Scheduling (phase 6)

The scheduler takes its latencies from `sharc_isa::machine` for the target: on SHARC+ a
floating-point ALU or multiplier result used by the next compute stalls one cycle (PRM table
4-36), a DAG register load used for an address four (table 4-38; table 4-44 suggests two for
SC58x, the conservative four is used), CJUMP/RFRAME to I6/I7 six (table 4-40); branches are
charged as not predicted (6/4, conditional 11/9, table 4-39) and short or arithmetic loop exits
11 (table 4-41).

- Hardware loops: the iterative modulo scheduler spaces dependent operations by these
  latencies; on SHARC+ the longest kernel it searches is the in-order body's length in
  cycles (stalls included), not in instructions.
- Straight-line code: on SHARC+ every run of simple operations is list-scheduled before
  register allocation (`sharc-cc/src/listsched.rs`, critical path first).
- The ADSP-2146x keeps its schedules (golden_2146x).

Measured cycles of `bench_run()` on the simulator's SHARC+ core (open-sharc-sim,
`Sharc::set_cpu(Cpu::Adsp2156x)`, selected by the ELF flags in
sharc-bench `simrun::load`, with the SHARC+ loop exit by loop mode, ADR-SIM-SHARCPLUS-LOOP-EXIT),
every kernel at -O2 scheduled for the 2146x and for SHARC+, both assembled and linked as
`-mcpu=adsp-2156x` links: ADSP-21569 memory map (`sharc-ld/mem/adsp21569.mem`), SHARC+ crt0,
run-time library and libm, F1-active loops. Both results equal the sir interpreter bit for bit
(`cargo test -p sharc-bench --test sharcplus_cycles -- --ignored --nocapture`, 2026-12-05):

| kernel | 2146x schedule | SHARC+ schedule | change |
|---|---|---|---|
| `biquad_cascade.c` | 3058 | 2554 | -16.5 % |
| `bq_block.c` | 3107 | 2610 | -16.0 % |
| `svf_voices.c` | 9453 | 8004 | -15.3 % |
| `fir_cab.c` | 25763 | 17593 | -31.7 % |
| `fir_cab_pm.c` | 17557 | 17573 | +0.1 % |
| `node_mix.c` | 12942 | 13007 | +0.5 % |
| `lstm_cell.c` | 372502 | 327990 | -11.9 % |
| `wavenet_layers.c` | 1018448 | 1040878 | +2.2 % |
| `conv_cmac.c` | 28879 | 28495 | -1.3 % |
| `wn1x1.c` | 33585 | 26934 | -19.8 % |
| `wn1x1_pair.c` | 17019 | 17275 | +1.5 % |
| `wn1x1_io.c` | 19485 | 18459 | -5.3 % |
| `fir128.c` | 107795 | 74773 | -30.6 % |
| `chorus.c` | 10954 | 10355 | -5.5 % |
| `shaper_os2.c` | 87240 | 77833 | -10.8 % |
| `shaper_os4.c` | 160210 | 139799 | -12.7 % |
| `nam_layer.c` | 362747 | 340467 | -6.1 % |
| `fdn8.c` | 111021 | 103808 | -6.5 % |
| `piano_string.c` | 551799 | 518006 | -6.1 % |
| `piano_longit.c` | 153278 | 140494 | -8.3 % |
| `shaper_tanh.c` | 98095 | 88175 | -10.1 % |
| `shaper_tanh_fast.c` | 115707 | 106847 | -7.7 % |
| `comp_db.c` | 50017 | 50017 | +0.0 % |
| `comp_db_fast.c` | 26892 | 26875 | -0.1 % |
| `osc_vibrato.c` | 177480 | 176484 | -0.6 % |
| `osc_vibrato_fast.c` | 76092 | 72508 | -4.7 % |
| `eq_setup.c` | 209014 | 205713 | -1.6 % |
| `faust_schroeder.c` | 37429 | 23181 | -38.1 % |
| `faust_eqchain.c` | 43492 | 37898 | -12.9 % |
| `faust_comp.c` | 92300 | 91824 | -0.5 % |
| `faust_string.c` | 12052 | 9538 | -20.9 % |
| total | 4045412 | 3815967 | -5.7 % |

Against the previous table (2026-12-03: 21469 memory map and run-time library, 2146x schedule
3686389 against SHARC+ schedule 3414192, -7.4 %, twenty kernels), the same twenty kernels now
take 3106842 and 2926907 cycles (-5.8 %): the SHARC+ run-time library and libm, the loop exit
by mode and the F1-active loops lower both columns; the 2146x schedule profits from the
SHARC+ assembler as much as the SHARC+ one, so the gap narrows. All 31 kernels now run
(wavenet_layers stopped on the 21469 data layout).

The simulator's SHARC+ core models the PRM stall tables without the branch predictor (every
taken branch pays the BTB-miss flush) and without L1 caches (open-sharc-sim
docs/open-questions.md, SHARC+ section), so these are cycles of that model, not of silicon.
Slower with the SHARC+ schedule: wavenet_layers (+2.2 %), wn1x1_pair (+1.5 %), node_mix
(+0.5 %), fir_cab_pm (+0.1 %).

SHARC+ loop tails (ADR-TC-SHARCPLUS-LOOP-TAILS, 2026-12-05): a CALL among the last five
instructions of a loop has its RTS treated as RTS (LR) (PRM 4-41). The SHARC+ builds of
lstm_cell, wavenet_layers and piano_longit had the conditional call of a division fix-up stub
there; sharc-cc now pads such a body with NOPs until the call is out of the last five
(`peep::finish_loops`, two NOPs in each of these loops: the call depends on the division just
before it and the rest of the body uses its result, so there is nothing to move behind it), and
its SHARC+ output carries `.strict_loop_tails`, under which sharc-as rejects the call there. Cost
on the SHARC+ schedule: lstm_cell +1024 cycles (+0.3 %, 2 x 512 iterations), wavenet_layers
+4096 (+0.4 %), piano_longit 0 (its four padded loops are set-up code of `bench_init()`),
total 3810847 -> 3815967 (+0.13 %); every other kernel and the whole 2146x schedule column are
unchanged. The loops stay E2-active as before (the call is still among their last eleven
instructions). The 2146x schedule assembled for SHARC+ is not compiler output for SHARC+ (no
directive), so sharc-as still only warns there.

In an earlier static estimate shaper_os2/os4 and piano_longit looked worse: that was their
`bench_init` set-up loop (untimed), which the SHARC+ build leaves unpipelined because the longer
latencies raise register pressure (12 spills instead of 1).

## F1-active loops

On SHARC+ sharc-as marks every counter loop that may run F1-active `(F)` (docs/assembler.md
rule F, PRM 4-31..4-37); an E2-active loop (the default opcode) flushes eleven cycles when it
ends (table 4-41). At -O2 every hardware loop of the twenty main kernels qualifies.
`-mno-f1-loops` keeps the E2-active opcode. The simulator takes the
loop mode from the opcode and charges E2-active exits 11 cycles and F1-active ones 0 unless
the unrolled loop has fewer than eleven instructions (PRM 4-33..4-37, table 4-41);
`cargo test -p sharc-bench --test sharcplus_cycles -- --ignored --nocapture sharc_plus_f1_loops`
gives (SHARC+ schedule, 2026-12-05):

| kernel | E2-active loops | F1-active loops | change |
|---|---|---|---|
| `biquad_cascade.c` | 2653 | 2554 | -3.7 % |
| `bq_block.c` | 2720 | 2610 | -4.0 % |
| `svf_voices.c` | 8202 | 8004 | -2.4 % |
| `fir_cab.c` | 17791 | 17593 | -1.1 % |
| `fir_cab_pm.c` | 17755 | 17573 | -1.0 % |
| `node_mix.c` | 13799 | 13007 | -5.7 % |
| `lstm_cell.c` | 350881 | 327990 | -6.5 % |
| `wavenet_layers.c` | 1089465 | 1040878 | -4.5 % |
| `conv_cmac.c` | 29210 | 28495 | -2.4 % |
| `wn1x1.c` | 32566 | 26934 | -17.3 % |
| `wn1x1_pair.c` | 19835 | 17275 | -12.9 % |
| `wn1x1_io.c` | 21019 | 18459 | -12.2 % |
| `fir128.c` | 77589 | 74773 | -3.6 % |
| `chorus.c` | 10443 | 10355 | -0.8 % |
| `shaper_os2.c` | 86281 | 77833 | -9.8 % |
| `shaper_os4.c` | 153879 | 139799 | -9.2 % |
| `nam_layer.c` | 354547 | 340467 | -4.0 % |
| `fdn8.c` | 109440 | 103808 | -5.1 % |
| `piano_string.c` | 551798 | 518006 | -6.1 % |
| `piano_longit.c` | 151758 | 140494 | -7.4 % |
| `shaper_tanh.c` | 96623 | 88175 | -8.7 % |
| `shaper_tanh_fast.c` | 112479 | 106847 | -5.0 % |
| `comp_db.c` | 50017 | 50017 | +0.0 % |
| `comp_db_fast.c` | 26963 | 26875 | -0.3 % |
| `osc_vibrato.c` | 176484 | 176484 | +0.0 % |
| `osc_vibrato_fast.c` | 72508 | 72508 | +0.0 % |
| `eq_setup.c` | 208617 | 205713 | -1.4 % |
| `faust_schroeder.c` | 23357 | 23181 | -0.8 % |
| `faust_eqchain.c` | 38074 | 37898 | -0.5 % |
| `faust_comp.c` | 91912 | 91824 | -0.1 % |
| `faust_string.c` | 9714 | 9538 | -1.8 % |
| total | 4008379 | 3815967 | -4.8 % |

The earlier measurement on a scratch copy of the simulator with the 21469 layout (2026-12-04,
29 kernels) gave E2 3275253 against F1 3129812 (-4.4 %). Part of the gain (wn1x1*, shaper) is
in 1-, 2- and 4-instruction loops with large counts, whose F1 behaviour is open
(docs/open-questions.md #sp-f1-short).

## 64-bit floating point (`-fdouble64`)

With `-mcpu=adsp-2156x -fdouble64` the compiler computes `double` `+`, `-`, `*`, comparisons
and the conversions to and from `float` and `int` with the 64-bit instructions (PRM Table
3-13; `crates/sharc-cc/src/dp.rs`, `isel/dp.rs`, ADR-TC-SHARCPLUS-DOUBLE, proposed) instead of
calling `sharcplus/dp.s`:

- `legalize` keeps these operations on SHARC+; instruction selection emits `mir::Comp::Dp`,
  whose 64-bit operands are register pairs (low word in the even register, PRM 3-25).
- The register allocator places both halves of a pair together (an even/odd register pair,
  `dp::Pairs`); where it cannot, the function is allocated again with each operation's
  operands moved through free physical pairs (`dp::precolor`), which always succeeds.
- Comparisons use `COMP(Fx:y, Fz:w)`: denormals compare as zero, NaN is unordered (the
  2146x soft double, and SHARC+ code before, compared denormals as IEEE does). `sir::dpplus`
  models it, so interpretation and constant folding agree with the hardware.
- Scheduling: a 64-bit result read by the next compute, or a register a compute or load
  writes and the next 64-bit compute reads, stalls two cycles (one at N-2, PRM table 4-37,
  `Dep::Dp64Forward`); the own stalls of the 64-bit operations (5 for add, subtract, compare,
  multiply; 2 for TRUNC and CVT to single) are rows of the machine model
  (`Extra::Dp64Arith`, `Dp64Narrow`). 64-bit multiplies clobber MRF and MRB.
- Division, square root, min/max and the 64-bit integer and fixed-point conversions stay
  calls (softdouble.c). The calling convention is unchanged (docs/abi.md).

Checks: `sharc-cc/tests/dp_inline_sim.rs` runs every operation on edge and random operands on
the simulator's SHARC+ core and requires the inline result, the `dp.s` helper and
`sir::dpplus` to agree bit for bit, and IEEE binary64 (the 2146x soft double) wherever no
operand is NaN or denormal and the result is not near the smallest normal. It found a
simulator bug (64-bit FIX/TRUNC of values like 1e300 gave 0, since fixed in open-sharc-sim).

`crates/sharc-bench/kernels/dp_biquad.c` (four low-frequency biquads, 20-160 Hz at 48 kHz,
and a DC blocker, state and coefficients in double, 32 samples; `tests/sharcplus_double.rs`,
equal to a host IEEE model bit for bit):

| build | cycles of `bench_run()` |
|---|---|
| scheduled for the 2146x (calls to the `dp.s` helpers) | 57639 |
| `-mcpu=adsp-2156x` (inline 64-bit operations) | 11009 (-80.9 %) |

Each biquad step is nine 64-bit operations of 7 cycles each (5 unconditional stalls), so the
inline code is close to the hardware bound; the 64-bit operations do not pipeline.

## Calls and returns

The SHARC+ pipeline makes the 2146x call sequence expensive (design study sharcplus, item D).
Three changes, SHARC+ only:

- A direct call is emitted as `R2 = I6; I6 = I7; JUMP f (DB)` instead of `CJUMP f (DB)`: the
  same effect, but CJUMP's write of I6/I7 stalled the linkage push `DM(I7, M7) = R2` in its
  first delay slot six cycles (PRM table 4-40 rows 1-2). The MIR keeps one call instruction
  with CJUMP's effect (`mir::call_text`).
- The return-address load `I12 = DM(-1, I6)` moves up to four instructions ahead of the
  return's `JUMP (M14, I12) (DB)` (`frame::hoist_return_address`, stage `return_address`,
  validated by sharc-cc-tv), hiding its DAG-load stall (table 4-40 row 3).
- The post-allocation DAG distance pass (`dagdist`) and the cost model use the target's DAG
  write-to-use stalls: four instructions on SHARC+ (an immediate load, `Ix = sym`, none, table
  4-38 row 4), two on the 2146x as before.

A call of a small leaf in a loop (scratch probe, 100 calls) went from 5142 to 4752 cycles
(-3.9 cycles per call) with the first change alone. Measured on the kernels:

| kernel | SHARC+ schedule before (main c84e241) | after | change |
|---|---|---|---|
| `biquad_cascade.c` | 2554 | 2554 | +0.0 % |
| `bq_block.c` | 2610 | 2612 | +0.1 % |
| `svf_voices.c` | 8004 | 8006 | +0.0 % |
| `fir_cab.c` | 17593 | 17595 | +0.0 % |
| `fir_cab_pm.c` | 17573 | 17575 | +0.0 % |
| `node_mix.c` | 13007 | 13009 | +0.0 % |
| `lstm_cell.c` | 326966 | 326716 | -0.1 % |
| `wavenet_layers.c` | 1036782 | 1033972 | -0.3 % |
| `conv_cmac.c` | 28495 | 28496 | +0.0 % |
| `wn1x1.c` | 26934 | 26936 | +0.0 % |
| `wn1x1_pair.c` | 17275 | 17277 | +0.0 % |
| `wn1x1_io.c` | 18459 | 18461 | +0.0 % |
| `fir128.c` | 74773 | 73504 | -1.7 % |
| `chorus.c` | 10355 | 9617 | -7.1 % |
| `shaper_os2.c` | 77833 | 75983 | -2.4 % |
| `shaper_os4.c` | 139799 | 138460 | -1.0 % |
| `nam_layer.c` | 340467 | 334009 | -1.9 % |
| `fdn8.c` | 103808 | 103750 | -0.1 % |
| `piano_string.c` | 518006 | 491157 | -5.2 % |
| `piano_longit.c` | 140494 | 140436 | -0.0 % |
| `shaper_tanh.c` | 88175 | 83472 | -5.3 % |
| `shaper_tanh_fast.c` | 106847 | 106533 | -0.3 % |
| `comp_db.c` | 50017 | 47979 | -4.1 % |
| `comp_db_fast.c` | 26875 | 26877 | +0.0 % |
| `osc_vibrato.c` | 176484 | 171558 | -2.8 % |
| `osc_vibrato_fast.c` | 72508 | 72450 | -0.1 % |
| `eq_setup.c` | 205713 | 202841 | -1.4 % |
| `faust_schroeder.c` | 23181 | 23089 | -0.4 % |
| `faust_eqchain.c` | 37898 | 37814 | -0.2 % |
| `faust_comp.c` | 91824 | 85633 | -6.7 % |
| `faust_string.c` | 9538 | 9478 | -0.6 % |
| total | 3810847 | 3747849 | -1.7 % |

(`cargo test --release -p sharc-bench --test sharcplus_cycles -- --ignored --nocapture`,
2026-12-06, simulator open-sharc-sim; every result equals the sir interpreter.)
The gains are in call-heavy kernels (piano_string -5.2 %, chorus -7.1 %, comp_db -4.1 %,
shaper -2..-5 %); DSP loops without calls are unchanged.

