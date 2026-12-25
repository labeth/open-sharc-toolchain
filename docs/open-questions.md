# Open questions

## sharc-ldr / sharc-ld (binutils)

- Loader manual 4.5 covers the ADSP-2126x/2136x/2137x; the ADSP-214xx block-tag table is not
  in our sources. We use Table 5-12 (5-23) unchanged; it matches the layout of real 2146x
  streams (tags 1-5, 0xA seen; 0xA = INIT_EXT16 with "number of 32-bit words"). The meaning
  of 0xA on the 2146x (DDR2 has no 16-bit packing mode) is open. Our builder emits only
  INIT_L32/ZERO_LDATA for DDR2 with logical normal-word addresses.
- Header count is printed as `0x0000CCCC` (5-23): is the count field 16 bits? Our builder keeps
  counts <= 0xFFFC (zero) and payloads <= 0x7FFE words.
- INIT_L16 padding (5-27) says "all zeros"; a real stream has non-zero pad halves. The walker
  reports these as notes only.
- Can SPI DMA write DDR2 directly on the 2146x (HWR ch. 3 / 24)? Determines whether the kernel
  needs a bounce buffer for external blocks.
- 48-bit code in DDR2: we use the 16-bit-location layout of HWR 4-44 / table 4-9 (written for
  the SDRAM controller; the DDR2 chapter, 4-91, refers to it): ISA address L = 16-bit locations
  3L..3L+2, a 32-bit data word D = locations 2D, 2D+1 (low half first, assumed). Real streams
  load DDR2 code with tag 0xA blocks at data address 0x300000 = 1.5 x 0x200000, which agrees.
- DDR2 power-up while the SPI host keeps sending: the loader inserts `delay_words` padding;
  the right value depends on the host's word rate (open: what the board's host does).
- INIT_L16 with an odd short-word start address: packing pairs (5-27) imply even starts; the
  builder rejects odd starts.

## sharc-as

- PGR 9-42 (type 10 example) `IF NE JUMP(PC, 0x20), ELSE F12=FLOAT R10 BY R3, R6=DM(I5, M0);`:
  the PC-relative field of type 10 is "a 6-bit, twos-complement value" (PGR 9-40, type 9), range
  -32..31, so 0x20 does not fit. We reject it. Is the example wrong or is the field unsigned?
- Multiplier modifier omitted (e.g. `MRF = MRF + R0 * R1;`): does the vendor syntax have a
  default (SSI?)? We require it to be written.
- Kernel (sharc-ldr/kernel/spi_slave.s): while the kernel stores bounce-buffer payload with the
  core, SPI DMA is off and the host keeps clocking. How many words do RXSPI + the DMA FIFO hold
  before SPIOVF (HWR 16-41 mentions a 5-word DMA FIFO in master receive)? Our kernel keeps such
  gaps short (24-word chunks, rare after even-aligned 48-bit blocks) but a host may need to
  pace the stream.
- SPI DMA to DDR2 / IOP addresses from the boot kernel: not used (core stores instead).
- Long word L = normal words 2L (low half) and 2L+1 (high half): assumed from the INIT_L64
  packing (5-28); confirm with the PGR memory chapter.

## sir / sharc-cc / libsharc-rt (compiler)

Semantics the compiler relies on; each is modelled in `sir::arith` as stated and checked
against the `sharc` simulator where possible (`crates/sharc-cc/tests/arith_vs_sim.rs`).

1. **`RND Fx` on an extended value (PGR 11-33, 3-37).** We read RND as rounding the full
   40-bit operand to the 32-bit boundary (otherwise it would be a no-op with RND32 = 1,
   because inputs have their 8 LSBs cleared). `int -> float` relies on `FLOAT` (exact at the
   40-bit boundary, PGR 11-37) followed by `RND`. The simulator owner agrees (sharc 4d7791a);
   the other float operations keep the PGR 3-37 input truncation.
   If the chip cuts the input first, a conversion truncates (one unit in the last place). PGR 3-37
   cuts inputs only with RND32 set, so `RND` with RND32 clear would not depend on the reading.
2. **Register-to-register moves (type 5) carry all 40 bits** of a data register (used to
   select between two extended values before `RND`). Not stated explicitly in the PGR.
3. **`COMP(Fx, Fy)` with a NaN operand (PGR 11-29)**: AZ and AN are assumed cleared (AI set);
   the simulator makes the same assumption.
   The backend only tests EQ, NE, LT and LE after a float compare (operands swapped for > and
   >=), so C relational operators are false and `!=` true for NaN under that assumption.
4. **Multiplier rounding tie-break (PGR 3-39; resolved)**: a result exactly halfway goes to the
   value "that has an LSB equal to zero", and the modes "also apply for fixed-point multiplier
   operations on fractional data": ties to even, as `sir::arith` has it.
5. **`MRF = Rx * Ry (SSFR)` into MR**: whether the low 32 bits are cleared after rounding is
   not stated; the compiler only extracts bits 63..32 after rounding, which is the same
   either way.
6. **Shift amounts from a register (PGR 11-58, 11-60)**: the manual says "the 32-bit value in
   Ry"; whether only the low 8 bits are used is not stated. The IR defines shifts by any
   32-bit amount (|n| >= 32 gives 0 or the sign fill); C code only produces 0..31.
7. **`FIX`/`TRUNC` overflow without ALUSAT (PGR 11-36)**: |x| >= 2^31 (including exactly
   -2^31) returns all ones. C `(int)-2147483648.0f` therefore gives -1 unless saturation is
   on; conversions to fract set ALUSAT around `FIX` so -1.0 converts exactly.
8. **Sign of exact zero sums** (x - x, -0 + +0): IEEE rules (+0) assumed; not stated.
9. **`MIN`/`MAX` with NaN (PGR 11-46, 11-47)**: NaN returns all ones (stated). +0/-0 is
   resolved by the text: MIN returns -0 and MAX +0 (denormals flushed first); `sir::arith`
   follows it (it used to return Fy, found by the array-loop random tests in the simulator).
10. **Circular-buffer wrap test (PGR 6-23; resolved)**: the comparison symbol is lost in the text
    taken out of the manual, but stands on the printed page (rev 2.4): a positive M wraps when
    `I + M >= B + L`, a negative M when `I + M < B`, and |M| must be less than L. The compiler and
    the simulator do that.
11. **Accelerators (HWR rev 1.1), libsharc-rt `accel.c`**: (a) chain pointer target: tables
    3-19..3-22 list CP+0x0..+0xC, page 3-35 says CP points to the highest TCB address (used);
    (b) ICFIR/ICIIR is called "count" in the TCB tables but drawn as a circular length in
    figure 7-7 (used as length); (c) FIR WINDOW: up to 1024 outputs (7-40, 7-67) vs a 10-bit
    field (A-81) (capped at 1023); (d) IIR window maximum 64 (7-75) vs 1024 (7-60, 7-67) (64
    used); (e) fixed-point FIR "WINDOWSIZE x 3" (7-44): we program the output count;
    (f) IIR_SS: set at start-up (7-78) or on demand (A-87/A-88) (on demand used); (g) IIR
    coefficient memory 12 x 12 x 5 (7-62) vs 24 channels; (h) FFT VDIM: table A-41 codes vs
    N/16 (A-76, 7-22) (N/16 used); (i) FFT twiddle sign (7-8 vs 7-14) (7-14 literal used);
    (j) FFT DMA modifier/count per word or per complex pair (7-23, 7-25..7-27) (per word used;
    the simulator currently steps per pair and reads CPIFFT/CPOFFT at FFT_START — raised
    with the peripheral owner).

12. **`RECIPS` seed table (PGR 11-41)**: the seed comes from an unpublished ROM table; the
    PGR documents 8-bit accuracy. The simulator and `sir::arith::frecips` share one model
    (`sharc_isa::seed`: the reciprocal of the midpoint of the interval selected by the 7
    fraction MSBs, relative error at most 1/257), so interpreter, mirsim and simulator agree
    bit for bit (`arith_vs_sim`). On silicon the table may differ. What holds for ANY table
    of the documented accuracy (every seed s with |s D - 1| <= 2^-8 over its interval,
    sharc-cc `tests/fdiv_bound.rs`, both ends of each interval's admissible window and six
    seeds between):
    - `__sharc_fdiv` (the default `float` division) is correctly rounded: its exact
      remainder corrects any estimate within 127, and the estimate is within 4 (correction
      loops at most 4 times, inside the sharc-wcet bound of 7).
    - `div.fast` (`-ffast-math`) is within 4 ulp of the correctly rounded quotient for normal
      operands and quotients (3 with the model's table; the PGR claims +-1 LSB). Its exact
      bits depend on the silicon's table: fast-math division is not reproducible bit for
      bit between the simulator and hardware. Special operands follow the sequence (`x / 0`
      is NaN, not infinity). The default build stays correctly rounded.
    - `__sharc_fdiv40` and `__sharc_fsqrt40` (the 40-bit division and square root) are
      correctly rounded: `__sharc_fdiv40` starts from `RECIPS`, `__sharc_fsqrt40` from
      `RSQRTS` (PGR 11-43, documented accuracy 4 bits: every seed s with
      |s sqrt(x) - 1| <= 2^-4 over its interval of the 6 fraction MSBs and the exponent's
      parity). Their Newton steps bring any such seed to an estimate within 7 units of a
      24-bit digit, and the exact remainder and the rounding test do the rest (docs/libm.md,
      "Division and square root of the 40-bit format"; sharc-cc `tests/f40_exact.rs`, also
      with seeds of 2^-5 and 2^-3). `__sharc_fsqrt` (float) starts from a polynomial.
    - Hand-written assembly that uses `RECIPS` or `RSQRTS` must be checked the same way by
      its owner.

13. **SIMD reductions: PEy register reads in SISD (PGR 2-6 table 2-3, 9-22)**: a reduction's
    PEy partial sum is read after the SIMD region with the type 5 transfer `Rt = Sn` in SISD
    mode. Table 2-3 lists Sn as universal registers; we assume the transfer moves all 40 bits
    like `Rx = Ry` (only the upper 32 matter for 32-bit floats; the default rounding mode
    keeps the low 8 bits zero).
    The swap `Rx <-> Sy` is stated to move 40 bits (PGR 2-7), a transfer is not.
14. **Alias checks and address wrap-around**: the versioned-loop checks compare 32-bit
    word addresses with signed `COMP`; a pointer range that would wrap past address 0 or
    2^31 over the trip count (not possible for arrays in the 2146x memory map) is not handled.
15. **Fast interrupt handlers and SRCU (PGR 3-39, A-4)**: docs/abi.md sets SRCU in a fast
    handler, which swaps MRF and MRB; the handler's MRF is then the interrupted code's MRB,
    so the registers are not private. sharc-cc saves the MR registers a fast handler uses
    (3 words each). Also open: whether the alternate L registers must be cleared again after
    a handler that used circular buffers (compiled handlers restore L to 0 after circular
    accesses only if the code does; the dispatcher path clears the primary ones).
16. **`asm()` operand constraints**: our own syntax (sharc-cc README): `r` data register,
    `i` DAG1 index register (unlike GCC, where `i` is an immediate), `n` constant; at most
    one output; no memory operands.
17. **f40 conversions (PGR 3-37, 11-33)**: `f32 -> f40` is `Fn = PASS Fx` with RND32 set
    (the f32 value with denormals flushed, low 8 bits zero), `f40 -> f32` is `Fn = RND Fx`
    with RND32 set, as `sir::interp::convert` defines them; both agree with the `sharc`
    simulator on the random programs. Whether `RND` reads all 40 bits of its input with RND32
    set (the PGR says RND32 clears the 8 LSBs of float inputs) is assumed, not stated.
18. **`__f40` spelling (cfront)**: the 40-bit float is the keyword `__f40` (our choice;
    `long double` becomes it with `-flong-double=40`, `double` with `-fdouble=40`), literals
    take the suffix `w`/`W` (the suffix GCC uses for `__float80`). Literals are rounded once,
    correctly (docs/abi.md, "Floating data model"). Conversions with 64-bit integers,
    binary64 and the fixed-point types call run-time helpers.
19. **f40 in the ABI**: one 40-bit argument register per `__f40` (R4/R8/R12, all 40 bits;
    we assume type 5 register moves keep the low 8 bits, as for SIMD transfers in 13), result
    in F0; no stack form. Callee-saved registers are saved with 32-bit stores, so an `__f40`
    never stays in a register across a call (it is spilled through PX); saving 40 bits in the
    callee would cost every function that uses those registers.
20. **Conditions after an overflowing fixed-point operation (PGR table 4-37, notes 2-3)**:
    `LT`/`GE` are `AN xor (AV and not ALUSAT)` for fixed-point results (the `sharc` simulator
    models this), so `R4 = R4 - R12; IF LT` tests the mathematical sign, not the sign bit of
    the wrapped difference. `__sharc_fdiv` computes its remainder modulo 2^32 and uses `PASS`
    (AV cleared) before testing. mirsim evaluates `LT` as `AN and not AZ`; the compiler only
    branches on `COMP`/`PASS` results and float compares, where the two agree.
21. **Scalar promotion of loop memory (sir `promote_loop_memory`, resolved)**: until 2026-12-24
    the word was loaded before the loop even when no round read it, and stored at the exits even
    when no round stored it. The one read a register of the chip where `p` was null in
    `if (p) *p += x;`, the other undid what an interrupt handler had written (problem 16 of
    docs/known-problems.md). Now a word is stored only on ways on which the loop stores it, and
    loaded ahead only where it surely exists (REQ-TC-1621). A word of a `noalias` parameter may be
    stored again: that promise excludes a handler too. Pointers are assumed to stay inside the
    object they were derived from (C11 6.5.6p8).
22. **f40 and loop promotion (resolved)**: random simulator seed 5075 failed because the
    optimised IR differed from the unoptimised one, not because of the simulator: the
    promoted f40 word was loaded before a loop that never stored it and written back after,
    and an f40 load ignores 24 bits of one of its memory words (then bits 31-8 of word 1, which
    held bits 7-0, so the write-back changed `0x7FFFFFFF` into `0xFF`; since the PX layout of
    docs/abi.md, bits 23-0 of word 0). The interpreter, mirsim
    and the simulator all agree on the optimised program. Decision: f40 words are promoted
    only when the loop does not store them (load-only: one load before the loop, nothing
    written back); stored f40 words stay in memory. Regression test
    `tests/promote_f40.rs` `seed_5075_f40_store_back` (the module of that seed reduced to the
    pattern; the generator has changed since, so the seed number no longer produces it).
23. **DO-loop miscompile (fixed)**: from 46a93b5 (copy coalescing; toolchain pin 55b4a57
    predates it and is not affected) a counted loop whose body ended in an if/else could
    get an empty latch: its label followed the loop's end instruction, so the arm branching
    to the latch left the hardware loop without its end and the loop ran once (CRC-32 table
    init, sdk-chips). `peep::finish_loops` now ends such a loop on a NOP after the label, and
    `loopcheck.rs` rejects any DO body with a branch outside `DO .. end`. The random tests
    missed it because their loop bodies always ended in straight-line code after any diamond
    (`region` adds `straight(..)` and `fold`), counters were used in the body (the increment
    stayed), and loop results were often unobservable; `tail_branch_loop` now covers the
    pattern.
24. **FIX/TRUNC of exactly -2^31 (PGR 11-36..11-38)**: the biased exponent is 158 > 157,
    so AV is set ("the mantissa is shifted left"), but the result -2^31 fits in 32 bits.
    `sir::arith::ffix` returned all ones (overflow) and the `sharc` simulator returns
    0x80000000; the PGR returns all ones only for "a result that overflows", so arith now
    follows the simulator (found by random seed 5040: `FLOAT` of 0x80000000 converted back).
25. **Soak findings (fixed, `random.rs` `soak_regressions`)**: (a) clearing MODE1 ALUSAT
    has the same one-instruction effect latency as setting it (PGR 4-40, A-2): the
    instruction right after `BIT CLR MODE1 ALUSAT` still saturates, and compiled code put an
    ALU operation there (simulator seed 9312: `R13 = R3 + R4` gave 0x80000000 instead of 0);
    every saturating operation now ends with `BIT CLR; NOP`. mirsim does not model MODE1
    effect latency, so only the simulator tests can catch such cases. (b) A software-pipelined
    SIMD loop could get a spill slot inside its SIMD region (a stack access there moves two
    words); pipelined SIMD candidates are now checked like the unpipelined ones (IR seeds
    59410, 74031). Follow-up: mirsim now models the MODE1/MODE2 effect latency (it caught
    seed 9312 at IR level with the fix reverted), and the final-MIR verifier requires a NOP
    after every MODE1/MODE2 write, PUSH/POP STS included (PGR A-34; tc-asm's H rules in
    sharc-as are the dependent-instruction form). MMASK on PUSH STS is not modelled in
    mirsim (compiled code does not set MMASK).
26. **Constant pointer plus constant offset (fixed)**: `sir::opt::fold_constants` listed
    `ptradd` as foldable, but `interp::eval_pure` had no `ptradd` case and fell through to the
    scalar rule for pointers, which returns the first operand: `((volatile unsigned *)0x30000)[3]`
    accessed 0x30000, `(unsigned *)0x200000 + 16` gave 0x200000 (found by fv-compact).
    `eval_pure` now evaluates `ptradd`/`ptrdiff` as `Interp::exec` does. The random tests
    missed it because the generator formed every pointer from `addr @global` (not a
    constant, so never folded); one seed in four now also stores `ptradd (const ptr)
    (const)` values (tests/random.rs `cptr`), and tests/const_ptr.rs and sir's
    `fold_ptradd_of_constant_pointer` are the regressions. A scan of the project's application
    and libsharc-rt C at -O2, -Os and -ffast-math found no fold that fired: their MMIO goes through
    `*pREG` pointers without offsets or integer address arithmetic.
27. **Precautions without a program that needs them**: (a) `latch/ver.rs` compares the ranges
    that the accesses of a loop's rounds span. A header runs once more than the rounds, but only
    loops whose header has no memory access come that far (`ran_parts`), so no access lies
    outside the ranges. (b) `clock/resident.rs` places a kernel in the reserve of the function
    without a test that the loop's instance is the object the reserve names. That takes a
    function with two `noalias` parameters and a reserve, which only SIR text can state: C has
    no way to say either.
28. **CLIP of 0x80000000 (PGR 11-22)**: the manual compares "the absolute value of the operand in
    Rx" with that of Ry and does not say what happens to 0x80000000, whose absolute value 32 bits
    do not hold. The simulator, `sir` and the proofs take the limit with the sign, `-|y|`; a chip
    whose absolute value wraps would leave 0x80000000 as it is. The compiler makes no integer
    CLIP from C: a clamp is MIN and MAX, which are defined for every value. (`-fegraph` made one
    of a clamp to -n..n up to v0.3.2.) Only `clip` in SIR text still becomes the instruction.


## sharc-wcet (WCET analysis)

Where the PGR/HWR is unclear the analysis takes the pessimistic reading; each item names it.

1. **DM access to the block code is fetched from (PGR 4-83 "Block Conflicts", 7-20 rule 1)**:
   "A block conflict occurs when multiple data accesses are made to the same block in memory
   from which the instructions are executed." Read literally, a DM data access to the block
   of the instruction being fetched costs a cycle (the fetch is a PM-bus access, rule 1 gives
   DM priority). The simulator does not model it. Charged: 1 cycle per DM access that may hit
   a block of instructions pc+1..pc+3 (`--no-fetch-conflict` drops it), once for a two-word
   SIMD or long-word access: one 64-bit transfer (PGR 7-39, figure 7-16; an odd SIMD address
   is "supported" with no extra cycle stated; ADR-TC-WCET-TWO-WORD-CONFLICT). Matters for a
   block that holds both code and data.
2. **n+2 after a branch or loop end (PGR 4-80, table 4-30)**: the conflicting fetch is stated
   "assuming sequential execution". Charged: a hit only if both the sequential address and
   every address on the actual flow two instructions ahead are proven cached.
3. **IOP access times (PGR table 7-2)**: the table gives best cases plus conditional and
   aborted variants and "one extra core-clock cycle" for held-off and interrupted accesses.
   Charged: the largest entry plus one (peripheral read 10, write 4; core read 3, write 2);
   a full/empty peripheral buffer without BHD hangs and is not bounded.
4. **DDR2 per-access worst case (HWR 4-45..4-100)**: the HWR gives no single worst-case
   latency for a core access. Charged: tRAS + tRP (+1, 8 banks) + tRCD + tWTR + CL + AL + 7
   (read; +8 fetch; write 1) DDR2 clocks, plus one equally long access ahead (external port
   arbitration with DMA, HWR 3-xx EPBR: assumed at most one transfer ahead of the core), and
   refresh per elapsed refresh interval. The board's DDR2RRC (0x60C) has no tRFC field; the
   reset value's tRFC (20 clocks) is used as a floor. AMI (asynchronous) banks are not
   modelled: all external data is timed as DDR2.
5. **Interrupt entry latency (PGR 4-29..4-33)**: not given as one figure for every case;
   the preset check charges 6 cycles per arrival plus a full cache reload (32 cycles).
6. **Short-loop penalties (PGR table 4-16)** are charged once per loop execution when the
   count may be below the minimum; the simulator does not model them (documented in its
   README), so such loops have ratios above 1 by design.
7. **Conditional branch after compute (PGR 4-115)**: the PGR says the dependency is on the
   unit that sets the tested flag; charged for any compute or bit operation (as the simulator).

## SHARC+ (`-mcpu=adsp-2156x`; SHARC+ Core Programming Reference rev 1.5, "PRM")

- #sp-yellow: the drawings of types 3d, 4d (bits 15-0), 22a (37-0) and 26a (37-0) colour
  bits yellow, a colour the PRM does not explain (13-1 and 13-3 explain no colours; shaded =
  fixed). Taken as fixed zero for 3d, 4d and 26a (a word with them set is undefined) and as
  reserved for 22a, as on the 2146x.
- #sp-3d-ex: the 3d encode tables (PRM 14-24..14-25) list only ex = 1. Is a 48-bit sub-word
  access without (EX) (ex = 0) defined? Without it, ISA code reaches `(BW)` with an M register
  only through 3d with (EX). We accept ex = 1 only.
- #sp-4d-w: the 4d tables (PRM 14-35) do not give w; we require w = 0 as in the 4b sub-word
  rows (14-32). The 3d (14-23) and 4d (14-33) examples carry a compute part although the
  forms have none ("does not support compute option", 14-32): the examples are taken as
  wrong.
- #sp-14d-pm: 14d is "DM(<addr32>)" in every table (16-4) but the example writes
  `PM(symbolic_addr) = R12 (EX)` (16-5); the form has no G bit. DM only.
- #sp-modify-7a: MODIFY `(SW)`/`(NW)` exist for types 7a/7b (PRM 6-9, table 6-5, 14-48 BH
  table w/l) but figure 14-19 (7a) is a copy of 7d's drawing and figure 14-20 (7b) shows no
  w/l bits. Not implemented; the 19a form (17-5, figure 17-2) is.
- #sp-22c: figure 17-8 draws IDLE (VISA 22c) with bit 7 = 0, i.e. as the NOP encoding; the
  2146x encodings of 22c are kept. The 48-bit EMUIDLE moved to bit 39 + 38 (figure 17-7) and
  the 2146x EMUIDLE word is SYNC (17-20).
- #sp-dp-multifn: the 64-bit multifunction computes (`Fm:n = Fx:y * Fz:w, Fa:b = Fp:q +/-
  Fr:s`, PRM 3-25, 25-2) have opcode `1 00xx11` (table 18-4) without saying which xx is add
  or subtract; their 2-bit operand fields (table 18-27) use only even values. Not implemented.
- #sp-pey: DS-2156x p. 5 mentions a "new and simpler way to execute an instruction only on the
  PEy data register"; no encoding found in the PRM.
- #sp-dag-stall: DAG register load to use: 4 stalls (PRM table 4-38) or 2 (table 4-44 lists
  ADSP-SC58x with the 5-stage parts)? The provisional SHARC+ timing model uses 4.
- #sp-l2-latency: L2/L3 and system-MMR access latencies are not in the PRM; the provisional
  model charges 4 (the core-MMR maximum, table 4-43).
- Hazard checks (`docs/assembler.md` H1-H9) are the 2146x rules for both targets; the SHARC+
  effect latencies (table 4-42: SREG to N+2 five stalls, interlocked) are not checked yet. The
  loop rules have SHARC+ additions (P1-P5, F).
- #sp-f1-short: whether a 1-, 2- or 4-instruction counter loop marked `(F)` with a large count
  still flushes on exit: table 4-41 groups "E2 active and short loops", while PRM 4-37 says
  only loops whose fully unrolled length is below eleven always run E2-active. The assembler
  marks such loops (the bit is harmless if ignored); cycle claims assume PRM 4-37.
- #sp-f1-entry: PRM 4-37 states the F1 rule over the last eleven instructions of the body.
  sharc-as also refuses `(F)` when a branch of the body targets those instructions, an inner
  loop ends there, or `IF NOT LCE` / a loop-resource change is there (conservative reading of
  "other branches in the pipeline interfere", 4-32). A jump from outside the loop into its last
  eleven instructions is not visible to the check.
- #sp-btb-pad: "after every branch ... at least 12 48-bit valid instructions ... should not
  cross a memory boundary" (PRM 4-13): sharc-ld appends twelve NOPs to each SHARC+ code output
  section; whether a prefetch past a region end faults or only wastes cycles is open.
- #sp-ivt: PRM Table 30-8 (p. 30-12) puts the IVT at "internal memory Address 0x900000"
  when CMMR_SYSCTL.IIVT is set; L1 block 0 starts at ISA 0x90000 (DS-2156x Table 2), so
  0x900000 is taken as a typo for 0x90000 (mem/adsp21569.mem, sharcplus/crt0.s).
- #sp-sec-sci: SEC_SCTL[n].CTG 1 is "CORE1 SHARC0" (HWR Table 6-29) while the ADSP-2156x has
  one SCI register set (SEC0_CCTL0 at 0x31089400). sec.c uses CTG = 1 with SCI 0; check on
  silicon.
- #sp-double: SHARC+ hardware doubles flush denormals and return all ones for NaN inputs
  (PRM 3-23, ch. 20); `-mcpu=adsp-2156x -fdouble64` uses them for +, -, *, float/int
  conversions (libsharc-rt sharcplus/dp.s), and sir models them (sir::dpplus, selected with the
  target). Not stated by the PRM and assumed there: the magnitude bits of a multiply's NaN
  result (all ones, with the sign rule of the 23-2 note), the value of a multiply underflow
  (zero, as the ALU's post-rounded denormal), and that "post-rounded" means rounding with an
  unbounded exponent. To check on silicon.
- #sp-boot-entry: the boot ROM starts the application at the TARGET_ADDRESS of the first
  block (HWR 40-40, RCU_SVECT0 40-65); the example (Table 40-38) is a byte address of L2. We
  write the ISA address of `_start`; check on silicon.
- #sp-hdrchk: HDRCHK is "a simple 8-bit XOR checksum of the other 24 bits in the boot block
  header" (HWR Table 40-27 p. 40-39), yet called "byte-wise XOR checksum" of the header
  (40-46). sharc-ldr XORs all 16 header bytes except HDRCHK; Table 40-38's example
  (0xAD7BD006) gives the same value either way.
- #sp-aux: BFLAG_AUX asks the ROM to translate byte targets "to the 48-bit PM address space"
  (HWR Table 40-27) without saying how. sharc-ldr does not set it: code is written as bytes
  at the byte address of its 48-bit words, which lie contiguously, little-endian, six bytes
  each (PRM Table 6-6 p. 6-23).
- #lw-outside-l1: does a forced long-word access (`PX = DM(a) (LW)`) reach memory outside L1
  (L2, the DMC)? The ADSP-214xx Hardware Reference excludes it for the older core ("The LW
  mnemonic is not applicable to external memory", 4-170). For SHARC+ the PRM describes long
  words for the L1 blocks ("the data is always long word aligned on 64-bit boundaries in
  internal memory space", 6-5; the L1 memory interface, chapter 7), says the requester ports
  of a system access have a 64-bit DM port (7-8) and lists a long-word row beside the
  "external memory space" rows in the alignment table (Table 6-13, 6-33), but states nowhere
  that a long-word access to L2 or L3 is performed, in normal-word or in byte space; the
  ADSP-2156x Hardware Reference does not mention the modifier. sharc-cc takes the safe form
  on both processors: the long-word move only where the address is certainly in L1
  (docs/abi.md, "Alignment and the long-word move"); the two halves of PX elsewhere. Check
  on silicon; if it works, pointer parameters could take the long word on SHARC+.
