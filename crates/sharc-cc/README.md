# sharc-cc: SHARC compiler backend and driver

Pipeline: C (cfront) or `.sir` text -> `sir` (mem2reg, inlining of small functions and
simple optimisations) -> `legalize` (operations without a short SHARC sequence become
run-time helper calls) -> `isel` (machine IR over virtual registers) -> `sched` (modulo
scheduling of hardware DO-loop bodies into multifunction bundles; a loop stays pipelined only
if allocation needs no more spills) -> `regalloc` (linear scan with spilling, call clobbers,
physical-register constraints, multifunction register-group preferences) -> `frame`
(prologue/epilogue, CJUMP/RFRAME call and return sequences, interrupt-handler save/restore)
-> `bundle::finalize` (bundles made encodable or split) -> `peep` (post-modify folding,
greedy packing, delay slots, loop ends) -> assembly for `sharc-as`.
The ABI is in `docs/abi.md`.

Code generation is deterministic: the compiler passes (cfront, `sir`, sharc-cc except the
`mirsim`/`sir::interp` simulators) use only ordered containers (`BTreeMap`/`BTreeSet`), no
pointer-dependent ordering and no randomness, so the same input and options give the same
assembly and object bytes on every run (reproducible firmware builds). `tests/determinism.rs`
compiles every benchmark, the libsharc-rt sources and the `dsp_sim` programs to objects in
separate processes (different hash seeds), default, `-ffast-math` and `-g`, and compares the
bytes; it also rejects `HashMap`/`HashSet` in the compiler passes.

Driver: `sharc-cc -S|-c|--emit-sir`, or link: `sharc-cc a.c b.s c.o -o prog.elf` (adds
libsharc-rt and the default ADSP-21469 memory map; `-nostdlib`, `-T`, `-Map`, `-e`).
`-Os` optimises for size (no unrolling, loop versioning, growing inlining, SIMD loop copies,
or pipelining that adds more than 4 instructions), `-O2` (default) for speed; per function
`__attribute__((hot))` / `__attribute__((optimize("O2")))` and `cold` /
`optimize("Os")` override the file setting (sir `FuncAttrs::opt_size`); `__attribute__((noinline))` on a function keeps every call to it a call (sir `FuncAttrs::noinline`). Sizes:
docs/perf.md, `tests/code_size.rs` (budget check). Single size controls for `-O2` code:
`-fno-unroll-loops`, `-fno-version-loops`, `-fno-inline-functions` (only inlining that
does not grow code), `-fno-simd`, `-fno-modulo-sched` (sir `FuncAttrs::no_*`). Wrapped ring
positions (`p = p + 1 < n ? p + 1 : 0`, `p == 0 ? n - 1 : p - 1`, `(p + s) & m` over
`buf[p]`) become DAG circular buffers in a copy of the loop versioned on the position's
start by default at `-O2` (sir `wrapped_rings`, ADR-TC-RING-DEFAULT); `-fno-wrapped-rings`
keeps them as written. `-fcircbuf` adds the masked-index idioms and the struct-position
promotion (ADR-TC-CIRCBUF-IDIOMS).
Clocked loops are on by default at `-O2` (`SIR_CLOCK=0` turns them off; without a clocking
profile a kernel is kept only when every sample firing costs at most twice the plain loop,
docs/design/clocking.md 4.30, 4.34): an event-driven sample loop (a pitch
tracker, a gate) is bound to a kernel of the kernel engine that runs the every-sample work and calls
the exact iteration on the rare samples whose guard fires (docs/design/clocking.md 4.25;
settings `SIR_CLOCK*`, `sir::clock::settings`), and kept only when its cost estimate on the
emitted code beats the plain loop (a second compile; a note gives the break-even fire
rate). Its average cost is lower, but its worst
case, a fire on every sample, is above the plain loop's. **`-fwcet-safe`** keeps every loop
as the plain pipeline compiles it (the listing of a build without the pass): use it for
factory and firmware builds whose timing budget is the worst case, so they stay today's
when the default flips; `-fno-wcet-safe` undoes
it. `-Os` never clocks a loop. `sharc-build -fwcet-safe` and `sharc-faust --sharc-cc BIN
-fwcet-safe` pass it on. **Clocking profiles** (clocking.md 4.30, 4.35): a C or `.sir`
input `X` is compiled with the profile `X.clockprof` beside it when that file exists
(`sharc-bench X ...` writes it by default; a note names the file), so the decision weighs
the fire rate measured on the bench input; `-fclock-profile-use=FILE` names one instead and
`-fno-clock-profile` uses none. A line measured on other code (another processor, other
options, a changed source) is ignored with a note. `-fwcet-safe` wins over any profile.
The decision weighs what it can before the kernel search and skips the search of a loop
it would refuse whatever kernel was found (no single plain hardware loop, a kernel that
cannot beat the plain loop or the unprofiled bound from a lower bound of its II), with
the listing the search would have given (`SIR_CLOCK_PRESEARCH=0` searches every loop
first). `sharc-cc --help` lists the options.
Long random soak: `crates/sharc-cc/scripts/soak.sh` (below).

## Coverage
- All `sir` operations (f40 partly, below); 64-bit integers (add/sub/logic inline, the
  rest through helpers), `f64` through helpers (helpers not written yet), vectors lane by lane.
- Fractional types use the multiplier `(SSF)`/`(UUF)` formats; saturation through the
  multiplier `SAT` or a temporary `ALUSAT`.
- Hardware DO loops (short loops of 1-3 instructions allowed, PGR 4-55..4-60), post-modify
  addressing, delayed branches, multifunction instructions (types 1, 3, 4, 5 with compute;
  multiplier/ALU pairs `Fm = F3-0 * F7-4, Fa = F11-8 +/- F15-12` and
  `MRF = MRF +/- R3-0 * R7-4 (SSF), Ra = R11-8 +/- R15-12`, PGR 11-92), software pipelining
  (`sched.rs`: iterative modulo scheduling, exact register and memory dependences, prologue,
  kernel, epilogue and a fallback copy for trip counts below the stage count).
- Loop versioning for aliasing pointers (`sched.rs` `alias_pairs`/`alias_check`): when
  accesses through different base registers (a store on one side) limit the schedule, the
  loop is scheduled again assuming they do not meet and guarded by run-time checks on the
  pointer values at entry, the original loop being the fallback. Same step `s`: the
  difference of the bases minus the offset difference `c` must be 0 (one iteration, in-place
  loops; order inside an iteration is kept) or exceed `(stages - 1) |s|` in magnitude; both
  steps 0: `b2 - b1 != c`; other steps (0 or powers of two): disjoint address ranges over the
  whole trip count. A circular-buffer index register's accesses lie in its buffer
  (`sched/ring.rs`): the check first tests that the ring starts inside `[B, B + L)`, that no
  step reaches `L` and that `B + L - 1` does not wrap, then that the buffer misses the other
  base's range (unsigned compares). `SHARC_CC_NOALIAS=1` disables it (debugging).
- `-ffast-math`: `float` division inline as `RECIPS` + two Newton steps (PGR 11-41, about
  8 instructions instead of the ~75-cycle correctly rounded `__sharc_fdiv` call), at most 3 ulp
  (4 for any seed table of the documented accuracy; docs/open-questions.md item 12);
  bit-exact against the interpreter and the simulator, which share one seed model.
  `float` `+`/`-` become `add.fast`/`sub.fast` (reassociable): loop reductions are split into
  PEx/PEy partial sums (below). Results then differ from the default build in rounding only:
  per reduction of n terms at most 2 (n - 1) 2^-24 times the sum of the magnitudes of the
  terms, plus 2 (n - 1) 2^-126 for flushed tiny results (`tests/fast_math.rs`). The default
  build stays bit-exact.
- SIMD loop vectorisation (`simd.rs`, PGR 3-40, 6-26): element-wise innermost loops (no
  loop-carried values, every pointer stepped by +1) run two iterations per pass in PEx/PEy,
  with a run-time pointer-distance check (fallback to the scalar loop), an SISD tail for odd
  counts and `Sn = Rn` copies of loop invariants. Reductions `acc = acc +/- t` keep one
  partial sum per element (PEy's starts at 0, `Rt = Sacc` and an add after the loop):
  integer ones always (exact modulo 2^32), float ones only under `-ffast-math`. Recurrences
  (`c += d` ramps) are not vectorised. Pointers stepped by -1 are allowed too: their
  accesses name the PEy complement register (`Sn = DM(I, M2)`, `DM(I, M2) = Sn`: PEy gets
  the word at the address, PEx the one at address + 1, PGR 6-27), the pointer starts one
  word lower and steps by -2 (M2/M10, saved by the frame), so a downward stream meets an
  upward one in the same lanes (FIR `h[k] * p[-k]`). Mixed directions only without stores;
  all-downward loops may store.
- DM pointers that run out of DAG1 registers live in DAG2 registers and are accessed over
  the PM bus (`regalloc::flexible_pointers`, `flip_spaces`: internal memory is one address
  space; `SHARC_CC_FLEX_DAG2=1` prefers DAG2 for testing). A delay-line tap
  `M4 = R; DM(M4, Ib)` moves with its base (`M12 = R; PM(M12, Ib)`, `regalloc::private_taps`).
  A function whose busiest pointer has 64 access sites or more is also allocated with the
  rarely used pointers steered to DAG2 (`regalloc::with_steering`), and the cheaper
  allocation is kept (`lib.rs` `weighted_size`: instructions by estimated frequency, PM-bus
  conflicts the instruction cache's 16 x 2 sets cannot hold, DAG write-then-use stalls).
  `SHARC_CC_STEER_TRACE=1` and `SHARC_CC_COST_TRACE=1` print the choices.
- `dagdist` (after allocation, before and after packing): an instruction that would use an
  I or M register written by one of the two before it lets the first independent
  instruction of the next eight go first (PGR 6-21 stalls; `SHARC_CC_NO_DAGDIST=1` off).
- `asm()` with operands (GNU syntax, at most one output): constraints `=r`/`+r` (output
  in a data register), `=i`/`+i` (DAG1 index register I0-I5), inputs `r`, `i` and `n` (an
  integer constant, substituted as a number). In the template `%N` names operand N
  (outputs first, as in GCC) as `R5`/`I3`, `%FN` as `F5` (float), `%%` is `%`; statements
  are separated by `;` or newlines. Clobbers: `R0`-`R15` (`F` names too), `I0`-`I5`,
  `I8`-`I15`, `M0`-`M4`, `M8`-`M12`, `MRF`, `MRB`, `memory`, `cc` (I6/I7 and the constant
  M registers cannot be clobbered). Outputs never share a register with inputs or clobbers;
  clobbered callee-saved registers are saved by the function. An `asm` statement is a
  barrier for every optimisation (loops containing one are not pipelined or vectorised).
- Fast interrupt handlers `__attribute__((interrupt("fast")))` (or `#pragma interrupt
  fast`), docs/abi.md: `PUSH STS; BIT SET MODE1 0x4F4; NOP` (SRCU, SRD1L, SRD2H, SRD2L,
  SRRFH, SRRFL, PGR A-4), the body on the alternate data and DAG registers without saving
  them, `POP STS; RTI`. The handler never uses I4/I5 (allocator) or M4 (its scratch M4
  becomes M3): the DAG1 high half stays primary. It saves the MR registers it uses (SRCU
  swaps MRF and MRB, so they are shared) and cannot call functions, run-time helpers
  included. libsharc-rt `crt0` initialises the alternate DAG registers (M13-M15 constants,
  L registers 0).
- `f40` (40-bit extended float; C type `__f40`, `double` and `long double` with
  `-fdouble=40`, `long double` alone with `-flong-double=40`, literals `1.5w`): values in data
  registers (all 40 bits); `+ - * neg abs min max copysign`, compares and selects with MODE1
  RND32 clear (PGR 3-37): instruction selection gives each operation a window
  (`BIT CLR MODE1 0x10000; NOP; op; BIT SET; NOP`) and `rndmode.rs` then places the switches
  for the whole function by a minimum cut, outside loops where it can (docs/perf.md,
  "Rounding-mode placement"; `peep::merge_rnd40` joins the windows of straight code only
  where that pass does not run); conversions from and to `f32`
  (`PASS`, `RND`) and `i32` (`FLOAT`, `TRUNC`); constants, loads, stores and spills through
  PX (`PX2` = bits 39-8, `PX1` top byte = bits 7-0, PGR 2-10; memory layout as in sir, the two
  halves of PX: word 0 = PX1, bits 7-0 in its top byte, word 1 = PX2, bits 39-8). Division and square root (`__builtin_sqrtf40`) call
  `__sharc_fdiv40` / `__sharc_fsqrt40` (libsharc-rt, correctly rounded at the 40-bit
  boundary: `sir::arith` with `FMode::EXT`; straight-line assembly: a `RECIPS` / `RSQRTS`
  seed and Newton steps give a 24-bit estimate, its exact remainder a second digit, and one
  exact comparison the last bit; about 95 and 78 cycles per call, docs/libm.md, "Division and
  square root of the 40-bit format"). Arguments in R4/R8/R12 and the result in F0, 40 bits each (docs/abi.md);
  an f40 value live across a call is spilled (callees save registers with 32-bit stores).
  f40 stack arguments (two words through PX), conversions with `u32` (exact via
  `FLOAT (x ^ 2^31) + 2^31`, and back like f32); conversions with 64-bit integers, `_Fract`
  and `-fdouble=64` doubles through libsharc-rt helpers (REQ-TC-1460 to 1468). An aligned
  lvalue whose address is certainly in internal memory moves as one long word
  (`PX = DM(a) (LW)`; `isel/internal.rs`: the modifier does not apply to external memory, so a
  `.ext*` object, an `extern` object and an unknown pointer take the halves; the objects of
  the long-word moves are listed in `.sharc.lw` for the linker's check, docs/abi.md). The moves
  through PX are scheduled with the computations: each half of PX is a resource one value
  holds at a time in a pipelined loop (`sched/pxweb.rs`), straight-line runs with such moves
  are scheduled as one pass (`sched/pxrun.rs`), moves that repeat what PX holds are dropped
  (`pxfwd.rs`), and 40-bit spill code is placed where PX is free (`regalloc/pxsafe.rs`;
  docs/perf.md, "40-bit memory"). Interrupt handlers
  set RND32 again after `PUSH STS` (an interrupt may arrive inside an f40 region) and save PX
  when they use it.
- Loops of 40-bit values in both processing elements (`simd/mixed.rs`, docs/design/simd40.md):
  a 40-bit access moves one value an instruction in SIMD mode too (PGR 7-44, 7-48), so a
  loop that loads or stores 40-bit values is paired only where its kernel is as long as its
  computations. Two forms are built and the modulo scheduler's kernel decides between them
  and the plain loop: *lanes* (the computations of two iterations in PEx and PEy, each
  40-bit value moved by an access of its own, PEy's through an exchange `Rt <-> Sx`; pointer
  tests and an odd-count tail as for 32-bit loops) and *unrolled* (the body twice in SISD
  mode, with a partial sum for the second copy where `-ffast-math` lets a sum be
  reassociated; the option now marks sums of 40-bit floats too). After allocation the
  function is also compiled without pairing, and a paired loop whose body is not shorter
  than twice the plain one is given up. Not paired: bodies that also access 32-bit words,
  accesses through the halves of PX, loops with a value carried between iterations.
  `SHARC_CC_NO_PAIR40=1` turns the pairing off (measurements).
- Two results of 40-bit values in one iteration (`slp/lanes40.rs`, docs/design/simd40.md,
  "Two results in one iteration"): the lane pairer's rules for a body with a 40-bit access.
  Two channels through one filter with shared coefficients run in PEx and PEy; the two
  lanes of a 40-bit load or store are any two values of one kind (native word, or long
  word through PX), PEy's moved through an exchange, a shared native word by a broadcast
  load and a shared long word by its transfer from PX. Kept by the planned and then the
  allocated kernel (one iteration a pass), validated by `slp_tv.rs`, which models the
  40-bit access semantics. Not paired: accesses that may touch the same words, the halves
  of PX, loops as long as their moves (stereo FIR, gain). Tests' switches (`hooks::inject`):
  `lanes40_off`, `lanes40_always`.
- Not yet: `v2` IR types in SIMD registers.

- Hardware-loop check (`loopcheck.rs`): every finished function's DO loops are verified
  (branches stay inside the body up to the end instruction, no calls/returns/IDLE in a body,
  no branch or DO among the last three instructions, no shared ends; PGR 4-45..4-70);
  a violation fails compilation. It also rejects any instruction other than a NOP (or
  another MODE1/MODE2 bit instruction) right after a MODE1/MODE2 write, PUSH/POP STS
  included: the effect latency of PGR A-31..A-34 (sharc-as rules H1-H8 are the precise,
  dependent-instruction form). mirsim models that latency for MODE1/MODE2 (ALUSAT, RND32,
  PEYEN take effect one instruction after the write; reads see the new value at once), so
  the IR-level random tests catch such sequences too. `peep::finish_loops` puts the end on a NOP when a label
  (an emptied latch) follows the body's last instruction, so a branch to it stays inside.

## Pass hooks

`sharc_cc::hooks` lets other crates plug in without editing the compiler. A wrapper binary
registers its passes and observers, then calls `driver::run`:
- `register_ir_pass(flag, Point::AfterSirOpt, ..)` runs after `sir::opt::optimize`;
- `register_mir_pass(flag, Point::AfterPeep, ..)` runs right after `peep::run`;
- `register_observer(flag, ..)` sees every step (an `Err` from `observe` fails the compilation with "validation failed after pass <name> (<function>): ..."): each `sir::opt` pass per function (with
  the module context), `inline_calls` and `legalize` per module, and each machine-IR stage
  (`isel`, `simd_pipeline_regalloc` (the accepted result), `frame`, `peep`,
  `fold_post_modify`, `dagdist`, `bundle_finalize`, `pack`, `dagdist`, `fill_delay_slots`, `finish_loops`).

Each hook is enabled by its flag: `-f<flag>` (`-fno-<flag>` wins), or by the environment
(`SHARC_CC_EGRAPH=1` = `egraph`, `SHARC_CC_PROVEN_PEEP=1` = `proven-peep`,
`SHARC_CC_TV=1` / `SHARC_CC_VALIDATE=1` = `validate`). The driver always accepts
`-fegraph`, `-fvalidate` and `-fproven-peep`; without a registered hook they do nothing.
Built in (registered by `hooks::register_builtin`, both off unless the flag is given):
`egraph` (crates/sir-egraph, cargo feature `egraph`, on by default; the feature only
compiles it in) and `proven-peep` (`peep_proven.rs`, owned by fv-compact). Neither is used
for firmware builds until every rule is proven and the gate, soak and translation
validation pass with it on.
With nothing registered the output is byte-identical and nothing is copied
(tests/hooks.rs, tests/determinism.rs). `hooks::inject::set` (test only, thread-local)
re-introduces two fixed bugs, `promote_f40_store` (open question 22) and
`finish_loops_trailing_label` (open question 23), so checkers can show they catch them.

## Profile-guided speed or size

`-fprofile-use=FILE` reads a cycle profile and compiles the functions it shows running for
speed and every other function of the file for size. The profile format (written by a
run harness from the simulator's profiler):
`# sharc-profile v1`, then `<symbol>[@<file stem>] <cycles> [<calls> [<max per call>]]`.
- `-fprofile-hot=N` is the threshold on total cycles (default 1, meaning the function ran).
- `-fprofile-hot-call=N` also marks a function hot if one call took N cycles or more.
- `@stem` qualifies a static function whose name occurs in several files.
- Explicit `hot`, `cold` and `optimize` attributes win over the profile.
- `-Werror=profile` makes a stale line, one naming a function this file lacks, an error.
See `src/profile.rs`.

## Loop bounds for timing analysis

`#pragma loop_count(max)`, `(min, max)` or `(min, max, modulo)` before a `for`, `while`
or `do` loop gives the bound of its body's iterations to sharc-wcet: a non-allocated
section `.wcet.loops` with three words per loop, header address (ABS32), max and min
(`src/wcet.rs`). The header is the first body instruction of a hardware loop (the DO
address + 1) or the back-edge target of a branch loop. Every copy of a loop the compiler
makes (versioning, inlining, the SIMD loop, the pipelined kernel and its fallback) gets
its own entry. A hardware loop with a constant count reports that count exactly, and one
with a register count reports min 0, since the pipelined kernel runs fewer times than the
source loop. `-fwcet-info` also records every hardware loop with a constant count. Without
a pragma or the flag, the output is unchanged.

## Whole-program compilation

`sharc-cc -S --whole-program a.c b.c ...` (or `--units FILE`, one file per line with options
of its own: `[options] input.c [-o output.s]`) compiles several files in one run so that the
small exported functions of one file are inlined into the others (`crate::wp`). Every file
keeps its own options, symbols, sections and output, so post-processing by file or by
function name (section renaming, cold-code splits) works unchanged. A function is inlined
across files only if it is exported, not variadic, not an interrupt handler, not `noinline`,
refers to no symbol local to its file and is declared with the same signature by its caller;
`-fwhole-program-inline=N` sets the largest such function (instructions after the clean-ups
before inlining; default `sir::opt::INLINE_MAX`, the same as within a file). The translation validation of `inline_calls` checks these
calls like those within a file (the callee's copy is in the module while `sir` is optimised).
Opt-in: without the flag nothing changes.

Measured on an application (2026-11-28, with the dmath helpers already
`static inline` in its per-sample files): 0.06 % fewer cycles, loads unchanged, block 0 code
1,127 instructions larger with the default limit (set-up code of the -O2 files inlines its
callees), 91 larger with `-fwhole-program-inline=6` (a small `sir` callee can be more machine
code than its call). It is meant to be used with `-fprofile-use` (cold callers are `-Os` and inline only
callees no larger than a call).

## Tests
- `tests/handwritten.rs`, `tests/random.rs`: IR programs (hand-written and randomly
  generated: arithmetic of all types, memory, calls, diamonds, loops) run in the `sir`
  interpreter and as compiled code in `mirsim`, compared bit for bit with memory.
- `tests/c_basic.rs`: C programs against expected values.
- `tests/native40_sim.rs`: native 40-bit objects (`__dm40`, `__pm40`, `<sharc40.h>`; one
  memory word and one data-register move a value, docs/double40.md) beside two-word ones and
  deep frames, linked with the default memory files, on the simulator for both processors;
  `tests/mem40_cycles.rs` holds the cycle budgets of the default and the native form.
- `tests/simd40_sim.rs`: paired loops of 40-bit values (lanes and unrolled, above) on the
  simulator for both processors and both memory forms, with and without `-ffast-math`: trip
  counts 0 to 3 and larger, overlapping pointers, every word against the SIR interpreter,
  and the cycles an element as budgets.
- `tests/stereo40_sim.rs`: two channels of 40-bit values in one iteration (above): biquad
  cascades with the state in arrays, interleaved and in structures, through unknown and
  overlapping pointers, a stereo FIR and gain, on the simulator for both processors and
  both memory forms, each compiled as chosen, with the pairing off and with every pairing
  kept; every word against the SIR interpreter, and the cycles a section as budgets.
- `tests/f40_sim.rs`: f40 IR programs (arithmetic, memory, spills) in the interpreter,
  mirsim and the simulator; `random.rs` generates f40 chains too. `tests/f40_c.rs`: `__f40`
  C programs (literals, globals, calls, division, square root, values across calls) in all
  three, and `__sharc_fdiv40` / `__sharc_fsqrt40` on 900 + 1 007 operands against
  `sir::arith` (`FMode::EXT`). `tests/f40_exact.rs`: the two routines' instruction sequences
  in `sir::arith` against integer references (random operands, results next to a rounding
  midpoint, every seed of the documented `RECIPS` / `RSQRTS` accuracy), the routines in the
  simulator on both processors, and their cycle budgets.
- `tests/loop_tails.rs`: loops whose bodies end in an if/else (the CRC-32 table loop),
  `continue`, `break`, early `return`, nested, against the interpreter, mirsim and the
  simulator at `-O2`, `-Os`, `-ffast-math`; `random.rs` generates such loops (body ending in
  a diamond, continue or break, the result stored to memory).
- `scripts/soak.sh [-j JOBS] [-o OUTDIR] [-m "O2 Os fast"] [-i FIRST:COUNT] [-s FIRST:COUNT]`:
  the random tests over 100 000 IR seeds and 5 000 simulator seeds per mode (`-O2`, `-Os`,
  `-ffast-math` division; `SHARC_CC_MODE`), in parallel chunks, resumable (finished chunks
  are skipped), summary in `OUTDIR/summary.txt`, non-zero exit on any failure.
- `tests/determinism.rs`: objects from separate processes compared byte for byte.
- `tests/inline_asm_sim.rs`, `tests/fast_isr_sim.rs`: `asm()` operands and fast interrupt
  handlers in the simulator (the latter with every register the interrupted code holds
  checked after the interrupt).
- `tests/fast_math.rs`: `-ffast-math` reductions (dot products, sums, mixed element-wise
  and reduction loops, integer sums) in the simulator: default build bit-exact against the
  interpreter and mirsim, fast build bit-exact against mirsim and within the reassociation
  bound of the default build; `random.rs` generates such reductions too (`red`).
- Lane pairing (`slp.rs`, PGR 3-40, 6-26, 6-28): a DO-loop body that computes two
  isomorphic results (two output channels, two filters on interleaved channels; usually
  made by sir's `jam_outer_pairs`) runs lane 0 in PEx and lane 1 in PEy, each in its
  original order, so it is bit-exact without `-ffast-math`. Words of the two lanes at
  address and address + 1 move in one SIMD access; a value both lanes load from the same
  word is a broadcast load (I1 with MODE1 BDCST1 from DM, I9 with BDCST9 from PM). Every
  pairing is validated by `slp_tv.rs` (symbolic execution of both bodies, an inductive
  relation between the R/S lanes and the original registers, memory as store chains), or
  not done; `SHARC_CC_SLP_TV_STRICT=1` turns a failed validation into an error,
  `SHARC_CC_NOSLP=1` turns the pass off. Tests: `tests/slp.rs` (bit-exact against the
  interpreter in mirsim and the simulator; injected bugs rejected).
- `tests/e2e_sim.rs`, `tests/rt_sim.rs`, `tests/arith_vs_sim.rs`, `tests/program_sim.rs`:
  assembled with sharc-as, linked with sharc-ld, run in the `sharc` simulator.
- `SHARC_CC_DUMP=1` prints the MIR after selection and allocation; `SHARC_CC_NOPIPE=1`
  disables software pipelining, `SHARC_CC_NOSIMD=1` the SIMD vectoriser (debugging).
- `mirsim` is an instruction-level executor of the backend's MIR used before (and besides)
  the simulator; it shares `sir::arith`, so arithmetic itself is checked only by the
  simulator tests.
