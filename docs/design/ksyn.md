# KSYN: the kernel synthesis engine (design)

Status: design for ADR-TC-KSYN (proposed). Owner of the code: crate `crates/sharc-ksyn` (unit FU-TC-KSYN).
Stage S1 of the round-2 structural plan. This document is written before the code and
is kept current with it.

## 1. Purpose and scope

KSYN is the one code generator for the hot code of a DSP program on SHARC (ADSP-2146x) and SHARC+ (ADSP-2156x):

- **loops**: the per-sample loop of a block function, or one *pass* of a block-pass distribution (a loop over a
  32-sample block that reads and writes per-instance records);
- **routines**: small out-of-line routines with branches, such as the rare/event routine a superset guard calls.

It takes a *kernel description* (section 3), produced by the SIR stages streampass/clocking (later stages; until
then written by hand or by standalone generators), and returns a validated kernel: SHARC assembly for the setup,
prologue, steady loop and epilogue, a report of where every value lives, and the data layout of the tables and
records it uses.

KSYN solves instruction scheduling, register allocation and multifunction packing **together**, under an exact
machine model, by a deterministic seeded search. It never changes what is computed: every float operation of the
description is emitted with the same operands in the same order, so outputs stay bit-identical. Formulation
choices (lane pairing, pass partition, rare-path outlining) are the producer's; KSYN reports the cycle cost of a
formulation so that the producer can search over formulations with KSYN as its cost oracle.

Not in scope: anything outside kernels (the rest of the function stays on sharc-cc's normal backend), choosing the
formulation, and proving formulation rewrites (those are SIR-level, sir-tv / sir-smt).

## 2. Architecture

```
          kernel description (.ksd text or KDesc value)
                         |
                  desc::parse / check            input contract, section 3
                         |
                  ir::lower                     ops, values, memory dependences (derived), roles
                         |
      +------------------+------------------+
      |       search (seeded, budgeted)      |    search.rs, section 5
      |   for II = lower bound, +1, ...      |
      |     for trial in budget:             |
      |        sched::Attempt (integrated    |    sched.rs: modulo slots, MF packing,
      |        modulo schedule + registers   |    register classes, remat/spill moves
      |        + spill/remat moves)          |
      |        layout + addressing           |    layout.rs: record/table order, I/M registers
      |        timing::cycles (exact model)  |    timing.rs, section 4
      |     local search around the best     |
      +------------------+------------------+
                         |
                  emit (asm text)                emit.rs: setup / prologue / kernel / epilogue
                         |
                  validate                       validate.rs, section 6: encode + loop rules,
                         |                       symbolic lane-aware check, timing re-check
                  Kernel { asm, report, layout, cycles, key }
                         |
                  cache (content hash -> replay record)   cache.rs
```

Crate boundaries:

- `sharc-ksyn` depends on `sharc-isa` (machine model, encodings) and `sharc-as` (the assembler: every emitted
  instruction is assembled and decoded back, so encodability and the timing evaluation use exactly the words that
  will run). It does **not** depend on sharc-cc or the simulator.
- `sharc-cc` will depend on `sharc-ksyn` (stage S2): a driver hook builds the description from SIR, calls the
  engine, converts the kernel to MIR (`MI::Verbatim` lines for the packed body, with the register contract as
  defs/uses), and runs `racheck` and the MIR layout TV (`sharc-cc-tv` mir.rs) on the function as today. Any
  failure or a cost above the conventional compile falls back to today's path (section 6).
- The binary `sharc-ksyn` (same crate) runs a description file: `sharc-ksyn --cpu adsp-2146x desc.ksd -o out`,
  writing `out.s` and `out.report`. It is the standalone and test entry point.
- The differential timing test (engine cycles == simulator cycles) is a test of `sharc-ksyn` with the simulator as
  a dev-dependency only.

Modules (one file each, small functions; IDs of the requirements in section 9):

| module | role |
|---|---|
| `desc` | the description types and the `.ksd` text parser/printer (round-trip) |
| `ir` | lowering: values, ops, operand roles, memory dependences from program order |
| `model` | the machine model view the engine uses, built from `sharc_isa::machine` (section 4) |
| `sched` | one attempt: modulo reservation table, register file state, placement, remat/spill moves |
| `layout` | table/record word order from the schedule, index/modify register assignment |
| `emit` | assembly text of setup, prologue passes, kernel, epilogue passes; the report (`emit_loop`, `emit_ptr`, `emit_exit`, `emit_frame`) |
| `timing` | exact cycle evaluation of emitted code (decoded words) |
| `search` | seeded randomized restarts + hill climbing within a trial budget |
| `validate` | encode/loop-rule check, symbolic two-lane check against the description |
| `cache` | content hash of (description, CPU, engine and model versions, budget), replay records |
| `routine` | routines with branches (blocks, conditional branches, calls), section 3.4 |

## 3. Input contract: the kernel description

A description is a sequential program for **one iteration** of a counted loop (or for one invocation of a
routine) plus declarations of the memory it touches. Its meaning is: run the op list in order, `count` times; a load
returns the last value stored to that word in program order (in this or an earlier iteration), or the initial memory.
KSYN derives every dependence from this order; the producer never states scheduling edges.

### 3.1 Declarations

- `kernel NAME` and `lanes 1|2`: SISD, or SIMD over a lane pair (every op computes PEx and PEy).
- `region NAME KIND [bus=dm|pm|any] [len=N] [step=S] [sym=SYMBOL]`. KINDs:
  - `table`: read-only in the kernel, filled by setup code (lane constants, invariants). KSYN chooses the word order
    (access order, so one post-modify stream reads it) and the bus per access, splitting into a DM and a PM table.
  - `record`: per-instance state words read and written in the loop (filter state, event mode words). KSYN chooses
    the order and the bus unless `fixed`.
  - `fixed`: words at producer-given offsets (`obj ... at=K`), e.g. scratch words shared with a routine.
  - `stream`: an external array advancing by `step` words per iteration (inputs, outputs, block records).
  - `ring`: a circular window of `len` words advancing by `step` per iteration (histories).
  - `scratch`: engine-private words (spill slots, section 5.2): every load of a word follows a plain store to it
    in the same iteration, no guard routine touches them, and they are not part of the kernel's result. The
    engine adds this region itself; a description may declare one (`check` enforces the rules).
  - `pair` / `bcast` access width is per object: a SIMD access moves the word and the next one (x, y lanes), a
    broadcast access (`bcast`) gives both lanes the same word.
- `obj REGION.NAME [x=EXPR y=EXPR] [at=K] [int]`: a word pair (or word) of a region; `x`/`y` are the setup
  expressions (C text) of table entries, copied into the setup code; `int` stores them as integer words (address
  bases, masks).
  The `x` / `y` text is a reference the producer resolves; KSYN never reads it. A standalone producer copies it as
  C into the setup function; a compiler names its own values (`x=%12`) and stores them itself, from the kernel's
  `setup` list: every table word with its block symbol, word offset and reference (REQ-TC-794).
- `pin NAME rN = CONST`: a value held in a fixed register for the whole kernel (both lanes).
- `live-in` / `live-out` registers of the surrounding code: none for loops (everything passes through memory);
  routines name the registers they receive and must preserve (section 3.4).

### 3.2 Ops (one per line, in program order)

```
v = load REGION.OBJ [bcast]           v = fmul a b        v = fadd a b       v = fsub a b
store REGION.OBJ v [swap|lane=x|y]    v = fmin a b        v = fmax a b       v = fabs a
v = swap a                (x<-y, y<-x lane exchange: R = S)
v, w = faddsub a b        (dual add/subtract)
v = float a [by z]        v = trunc a     v = fix a       v = iadd a b   v = isub a b   v = iand a b ...
guard call|exit SYMBOL if le|lt|eq|ne on v [keep a,b ...] [writes OBJ,...] [reads OBJ,...]
v = imul a b    v = imin a b    v = imax a b    v = recips a    v = copy a
v = fsel.CMP a b c d      v = isel.CMP a b c d      (CMP: eq ne lt le gt ge; c where a CMP b, else d)
q = fdiv a b two          (the compiler's fast division: RECIPS b and two Newton-Raphson steps)
v = load R@K idx i span N (gather: word K + i of a still stream region or a ring, 0 <= i < N)
store R@K idx i span N v  (scatter: v to that word)
```

`imul` is the integer multiply's low word (`Rn = Rx * Ry (SSI)`), `imin` / `imax` signed integer minimum and
maximum, `copy` a register copy. A select is a compare in the ALU field of one instruction (`COMP(Fx, Fy)` or
`COMP(Rx, Ry)`; a float `gt` / `ge` exchanges the operands and tests `LT` / `LE`, because an unordered compare
clears AZ and AN, as sharc-cc does) and the conditional register transfer `IF cc Rd = Rc` as an instruction of its
own in the next one; in SIMD each processing element tests its own flags. The transfer writes the register of the
else operand `d`, so `d` must not be read after the select (the description copies it first) and the select's two
choices differ. The compared operands may be one value (REQ-TC-1014): `fsel.ne x x c d` takes `c` where `x` is a
NaN, as `COMP(Fx, Fx)` clears AZ only then; with it the compiler's NaN-aware `fmax` / `fmin` expansions without
`-ffast-math` reach the engine as they are. `fdiv` expands into eight op statements on values `q~s` .. `q~r2`, the sequence of sharc-cc's
`arith_div_fast` (sir::arith::fdiv_fast), so it gives the compiler's bits; `two` holds 2.0 (a table entry or pin).

A gather reads the word `K + i` of a stream region that does not move (`step=0`, e.g. an instance pointer):
the description computes the index (a ring of a power-of-two length is `iand` with its mask) and guarantees
`0 <= i < N`. The engine moves `i` to M4 (kept from the chains), then loads `R = DM(M4, Ig)` alone in its
instruction once the modify register may address (the machine's DAG-register distance); `Ig` points at word `K`
from entry and never moves. Its memory order treats the whole span as read. Validation reads a symbolic index as
the term `gather(base, i, a, m[a], ...)` over the span's words written so far, on both sides. The index may be any value, a load's
included (the load is planned to arrive by the transfer). Single lane, no
guard, loop statements only.

A scatter (`store R@K idx i span N v`, REQ-TC-850) is the mirror: `M4 = i` as for a gather, then
`DM(M4, Ig) = R` alone in its instruction, `v` read there (a register, or a load planned to arrive). Its memory
order treats the whole span as written, so gathers, plain accesses and other scatters of the span keep program
order (may-alias), and a value loaded from the span is not loaded again across it (`sched::is_store`).
Validation writes every word `a` of the span the term `scatter(i, a - base, v, m[a])` on both sides (a known
index writes the word itself), so gathers after it read the same terms.

Gathers and scatters also address a ring (REQ-TC-850): the index counts from the ring's base, not from its moving
place (pre-modify addressing does not wrap, PGR 6-23), so the description computes the wrapped index (`iand` with
the mask of a power-of-two ring) and `K + N <= len`. `Ig` is set to `base + K` at entry (no circular registers);
the span is ordered against every access of the ring at every distance. Next items: SIMD gathers and scatters (a
pair or a word per lane at two indices) and an index relative to the ring's place are not built.

A lane store (`store REGION.OBJ v lane=x|y`, lanes 2, REQ-TC-821) writes one lane's value to that lane's word of
the pair and leaves the other word as it was, so a value without a partner in a SIMD kernel can be stored. The
engine moves the lane (`R` or `S`) to a scratch DAG register in an instruction of its own memory slots (a register
transfer; compute may share it), then stores the scratch register, a one-word access in SIMD, alone in the next
instruction (compute may share it). The scratch register is an index register no chain uses, else a modify register
no access or gather uses, of the other DAG than the store's index register (one per DAG in use), saved by the frame.
The other form, `IF TF DM(..) = R` with BTF set in one PE's ASTAT, takes one instruction instead of two memory
slots but no compute, needs the flag kept across guard routines and is not proved by the validator; it is a next
item for memory-bound kernels. Validation: the reference writes only the lane's word, and the whole memory is
compared, so a paired store or the other lane's value is refused (tests/validate.rs changed_lane_store_fails);
tests/semantics.rs lane_stores_keep_the_other_word runs it on the simulator, tests/timing.rs on the lanes
description. No `swap`, `junky` or `keepx` with `lane`.

The kernel function takes one argument per stream region (declaration order), then the count: R4, R8, R12, then
the caller's stack words (docs/abi.md), so a kernel may have any number of pointers (records, an instance, streams).

Integer and conversion ops follow the SHARC ALU semantics; float ops are SHARC float ops with RND32. Every op is a
value term: same op, same operands, same order. `store ... swap` stores the lane-exchanged pair (`DM(..) = S`). A
`guard call` calls an out-of-line routine when the condition (`le`, `lt`, `eq`, `ne`) holds on the ALU flags of
`v`, the result of a float add, subtract, min, max or abs or of a fixed-point `iadd`, `isub`, `iand`, `imin` or
`imax` (REQ-TC-822): AZ the result zero (all bits clear for fixed point, either zero for float), AN negative. For
an overflowing `iadd` / `isub` (ALUSAT clear) AN is bit 31 of the wrapped result, but LT / LE test AN xor AV (PGR
Table 4-37 footnotes 1-4, p. 4-93), so they hold on the sign of the exact sum or difference (the simulator,
tests/semantics.rs integer_guards_test_the_result_flags); `imin` of float bit patterns orders a
negative NaN (all ones) as -1, below every non-negative pattern. The validator compares the flag-setting value's
term and the condition text, so the flag semantics are the simulator test's, with every store before it in program order done and the `keep` values readable in registers by the
routine (they are reported). The routine may read and write any region; loads after the guard (in program order,
and every load of later iterations) see its stores.

### 3.3 What KSYN derives

- Memory dependences per word: store->load (true, also across iterations at distance 1), load->store (anti),
  store->store (output). Distinct objects never alias (the producer guarantees it: compiler-private tables and
  records, `noalias` streams).
- Operand roles for multifunction packing (multiplier x/y, ALU x/y; commutative ops may swap operands).
- Bounds: the resource lower bound of II (compute ops per unit, accesses per bus, PM-cache sets) and the recurrence
  bound (latency around memory or register recurrences).

### 3.4 Routines

A `routine SYM` section after the kernel describes the routine the guard calls (`src/rksd.rs`, IR
`src/routine.rs`):

- `table NAME x=EXPR [int]` and `state NAME [init=EXPR] [int]`: the routine's words, in the kernel instance's DM
  part after the kernel's words (REQ-TC-886; `SYM_INST_DM` is the DM part's size with them, `SYM_setup(inst,
  PARAM)` fills tables from the setup parameter, `SYM_clear(inst)` sets state words).
- `block NAME`, then one statement per line: `v = const C`, `v = keep VAL x|y` (a value the guard keeps, entry
  block only), `v = iter` (the iteration number at the call: the stream pointer plus its bias word),
  `v = load PLACE`, `store PLACE v`, `v = OP a [b]` (fmul fadd fsub fmin fmax fabs fneg float trunc iadd isub iand
  ior bset K, bclr K, fdiv), `v = sel TEST then a else b`; the block ends with `br TEST then B1 else B2`,
  `jump B` or `return`. `TEST` is `eq|ne|lt|le|gt|ge a [b]` or `set|clr K a`.
- `PLACE` is a word, a kernel object lane `REGION.OBJ[.x|.y]` (stream objects: the iteration at the call; objects
  with two copies: every copy is written), or a ring word `REGION.OBJ[.x|.y] back K` (K iterations before the
  call).

KSYN lowers each block to SISD instruction templates on variables (`rgen`), allocates registers over the routine
by liveness and graph colouring (`ralloc`; free registers first, then pins, then kernel-live registers), and emits
the text (`remit`): `BIT CLR MODE1 PEYEN` at the entry and `RTS (DB); BIT SET MODE1 PEYEN; NOP` at the return,
the registers it keeps that it writes saved per call below the stack pointer (`MODIFY(I7, -n)` first, slot `k` at
`DM(1 + k, I7)`, DAG1 registers through a DAG2 pointer set to `I7`) and restored at the return, pins it writes
set again. It owns no static data (REQ-TC-886).
Division calls `__sharc_fdiv` with the ABI call sequence. Ring words are addressed through an index register of
the ring's bus (the pointer itself for a lag-0 word). Blocks are laid out in description order, so the
description puts the no-event path first.

Who saves what (REQ-TC-885). The kernel is a C function (docs/abi.md): its frame saves the callee-saved
registers it writes (`Kernel::saves`). The routine is the kernel's callee and keeps (`remit::keeps`):
- the data registers the kernel holds across the call (`Kernel::live`) and the pins (set again at the return);
- the kernel's chain index registers, I6 and I7;
- every callee-saved data and index register the kernel's frame does not save: the kernel's caller holds them.
Every other R and I register is its own; it writes no M, L or B register. It picks registers it need not save
first (data: `ralloc` costs; index: caller-saved I4, I12, I13 and those the frame saves), else saves the one it
writes. A run-time call may write the caller-saved I4, I12, I13 and R0-R2, R4, R8, R12, so with a division the
routine keeps no value of its own there across the call and saves those of them it keeps. A kernel pointer
the routine reads (a ring's or a stream's) that is one of them is loaded again from its slot right after each
call, a DAG1 register through R2, which the call wrote (so a block after a division reads the pointer, not what
the call left; trk1_rt on the 2146x, ring pointer I13), and is not restored at the return. The DAG2 register the
entry saves DAG1 registers through (set to I7) is never a pointer the routine reads, and the entry reads the kept
values before it loads the instance registers (a DAG1 one goes through a data register, which may be one the kernel
keeps a value in). The validation
checks it from both sides: the routine's (`rvalidate`) at every block end (a kept register not saved is
unchanged, a pointer loaded again after the calls holds its value at the call, which every block's start
assumes) and at the return (all of them back); the kernel's (`validate`) makes every data and index register
outside the set unknown at a fired call, so a fired course that needs one fails, and its return checks the
caller's callee-saved registers. Mutation tests: a routine without the restore of a register it saves
(tests/routine.rs), a kernel that claims a save it does not make (tests/validate.rs). Simulator
(tests/instance.rs, both CPUs): a routine that writes every register it may, and a compiled one with ring words
and a division, fired, leave the caller's callee-saved registers, I0, I6, I7, the constant M and zero L
registers as the stub set them.

### 3.5 Producers and no special cases

The engine has no knowledge of any program. The same description fields cover trk (three SIMD lane pairs, a guard
call), rotary passes (records between passes, broadcast loads, conversions, integer address arithmetic) and C
loops. A description that uses a construct KSYN does not support is refused with a reason, and the caller keeps
today's code.

### 3.6 Exit guards (REQ-TC-820)

`guard exit SYM if COND on v [keep ...] [writes ...]` is the clocked loop's shape
(docs/design/clocking.md 4.3): when the condition holds in iteration n, the hot body of n does not happen at all;
the routine runs the exact iteration n instead, and the loop goes on with n + 1.

Contract (the description): the exit guard precedes every store in program order, and no store has a
last-iteration patch (`junky`, `keepx`); `check` refuses anything else with a reason. Gathers take no guard.

Order (`ir::guard_edges`): every access before the guard comes first and every access after it later (distance
0), so no store of n is done when it fires; every store of iteration n - 1 comes before it (store -> guard,
distance 1); the next iteration's accesses wait for it where the routine may write their object. In a
multi-stage schedule (section 5.1) iteration n + 1 may have started at the guard of n, but none of its stores
(they follow its own guard, a pass later): re-entering through the prologue runs it again from its start.

Code (`emit_exit`): the guard's instruction is a conditional branch out of the iteration, by site:

| site | branch | iterations left after the fired one (R0) |
|---|---|---|
| prologue pass j (guard of stage g <= lo + j) | `IF c JUMP fire_p[C]` | the entry's loop passes word + C, C = D - 1 - (lo + j - g) |
| hardware loop | `IF c CALL fire_b` (the loop still runs in the fire code) | `CURLCNTR` + D - 1 - hi + g (one less when the guard belongs to the body's next iteration of a one-stage schedule), then `POP LOOP, POP PCSTK; POP PCSTK` |
| epilogue pass j | `IF c JUMP fire_z[C]` | C = g - lo - 1 - j |
| pass b of an entry of m <= D iterations without the loop | `IF c JUMP fire_z[C]` | C = m - 1 - (b - g) |

(`lo`, `hi`: the first and last stage, `D = hi - lo` prologue passes, section 5.1; a one-stage schedule has
`D = 1`: `fire_p`, `fire_b`, `fire_z` as before.)

Each fire code calls the routine (registers as at the guard: kept values, pointers with the contract's leads),
puts the count in R0 and goes to `next` (SISD): every chain is moved by one MODIFY to where the entry of n + 1
expects it (its start in the place of n + 1, modulo a block's length), then 0 left -> `done` (the normal exit
path), m <= D left -> the entry `one` (m = 1) or `fewM` (every pass of m iterations without the loop, the
chains tracked as in the prologue), else the loop passes word = R0 - D and `enter` (mode bits, pins,
prologue, loop). The fire code the always-firing guard takes falls through into `next`. The
routine's contract: an `exit` line, no data register live across its call (the kernel reloads pins at the entry);
it keeps the DAG registers of the kernel's chains. The kernel advances the stream pointers itself, so the
routine only runs the iteration.

Validation: besides the counts without firing, fire courses (count, fired iterations) (2, {0}), (2, {1}),
(2, {0, 1}), (3, {1}), (4, {0, 2}), (5, {2, 3}), (5, {4}), (6, all) take every site and every re-entry. The
symbolic run follows the control flow (`symx_flow`: PC and loop stacks, counter loops, branches on concrete
counts, guard branches as the course says, `CURLCNTR`, the pops; at the return both stacks must be empty). At
each call of the routine the memory must be the description's before the fired iteration (every store of n - 1,
none of n); the routine then writes fresh values (`fire<n>:OBJ.x` / `fire<n>@ADDR`) to every word the
iteration stores and every word of the objects it may write, on both sides, so loads after the re-entry must
read them. Mutation tests: a store scheduled before the guard (the guard -> store edges dropped) passes the
no-fire counts and is refused at the routine of a fired iteration; edits of the fire and re-entry code (a chain
step dropped, a wrong count, a stack entry left, the one-iteration entry skipped) are refused.

Timing: the steady state (the search's II) is the never-firing loop as before. The always-fire cost (every
iteration exits, calls the routine, re-enters through the prologue; the routine's own cycles not counted) is
reported apart (`sharc-ksyn --emit`: `always fire: ... per iteration (... per event over the II)`), from the
symbolic run's path (`validate::path`) through the same evaluators (`timing::run_steps`). The PM conflict fetch
on SHARC+ follows the path up to a taken branch that is not delayed, then runs sequentially, as the simulator's.
The differential test (`tests/timing.rs exit_paths_match_simulator`) runs two exit kernels at three rotations
(guard in the prologue or epilogue, its loop branch of the body's own or next iteration) on both CPUs, with the
guard never firing, always firing, and firing at the first, consecutive, middle, next-to-last and last
iterations: the evaluator gives the simulator's cycles for every executed instruction. Synthetic kernels
(exitk SIMD, exit1 SISD with a ring), always fire per event over the II: 21-26 / 13-19 (exitk), 16-21 / 10-16
(exit1) cycles on adsp-2146x / adsp-2156x, depending on the rotation.

Not done: a delayed exit branch or fire code without the extra jumps (cheaper events); exit guards with
last-iteration patches.

**Budgets and elapsed counts (REQ-TC-939..941).** `guard ... budget TAB.OBJ` (an `int` table word among the
guard's writes) or `guard ... elapsed`: the loop runs at most the budget's iterations from each entry and re-entry
(`dispatch`: `seg = min(left, max(D, 0))`, the rest kept in the frame and added back by each fire code); when the
budget is spent with iterations left, the routine runs for the next iteration (a forced fire) and the kernel enters
again with the budget the routine stored. A word of the kernel's instance holds the iterations since the entry or the
last fire at each call of the routine and is zero otherwise; the kernel returns the last segment's count in R0. A
tracked `guard call` leaves the loop on a fire as an exit guard does. Table words the loop never loads go to a DM
block of their own. The validator adds courses with budgets 0, the count and one less, refills, and forced and guard
fires from every site, and checks the elapsed word and the returned count (docs/design/clocking.md 4.22).

**Leaving on a fire (REQ-TC-1100, REQ-TC-1101, REQ-TC-1105).** `guard ... leave TAB.OBJ` on a tracked guard (budget
or elapsed), `OBJ` a table word among the guard's writes. A tracked fire already ends at a sample boundary: the
routine ran the rest of sample n, and `next` has moved the chains to sample n+1. There the kernel loads the word
(from the instance, DM or PM part), and when its bit 31 is set (a negative int, or a negative float such as `-1.0`)
it stores the samples left (R0) into a kept instance word `left`, zeroes the segment and finishes through `done`.
Otherwise it goes on to `dispatch` as before, and `left` stays 0. `done` advances the iteration base by the count less
`left`, and the ring phases follow the chains. The contract has a line `leave TAB.OBJ left inst K`, and the kernel
exposes `left` as `Kernel::left`. The caller resumes the samples left in another kernel (docs/design/clocking.md 4.36).
The search's cache key prints the description without `leave`, so a kernel with it replays the schedule of the one
without. The validator runs every course once more for each routine call (forced fires included), with that call
setting the word to `-1.0` and every other one leaving `+inf`. It checks the memory as the description leaves it
after the sample of that call, the `left` word, the iteration base and the returned R0 of 0. Mutations (inverted
test, a dropped or wrong `left` store, the base advanced by the whole count) are refused
(crates/sharc-ksyn/tests/validate.rs).

### 3.7 Residual guard calls (REQ-TC-858, REQ-TC-859)

`guard call SYM if COND on v [keep ...] [writes OBJ,...] reads OBJ,...` is a residual call, the shape of a
residual split (the hand trk kernel; the clocking pass builds it): the kernel stores the iteration's hot results, then
calls the routine, which only adds the event's effects. The `reads` clause marks the form.

Contract (the description; `check` refuses anything else with a reason):
- the call follows, in program order, every access of the objects the routine reads or writes (`reads`, `writes`;
  no `writes`: every object); it is a call, not an exit; none of those objects has a `junky` / `keepx` store or a
  gather / scatter;
- the routine reads and writes only the words of those objects that its own iteration accessed (loads and
  stores, per lane word; for streams and rings: the iteration's words, not the object's later ones);
- it keeps every data register of `Kernel::live` and the pins, the C ABI's callee-kept registers the kernel's
  frame does not save, and the kernel's chain index registers (section 3.4, `remit::keeps`); every other data and
  index register and the flags are its own. `Kernel::live` is the set the kernel holds across the call (`live_at`); the routine saves and
  restores those it writes (a KSYN routine does, `remit`), and their cost is the fire path's.

Order (`ir::residual_edges`): every access of the routine's objects comes before the call (distance 0); an access
of the next iteration or the one after waits for the call only when it touches a word the call's iteration
accessed through those objects (by region and word, so ring and stream words that other objects reach later
count) and the routine may write that word or the access stores to it. No other access is ordered against the
call: stores the routine does not read never wait for it. When the call is the only reader of its flag value,
the flag op follows the routine's accesses too (`late_flags`), since the ALU stays quiet from the flag op to the
call. A call returning with a plain RTS is never among the loop's last three (ADSP-2146x, PGR 4-74) or five
(SHARC+, PRM 4-41) instructions (`Model::call_tail`, placement), and the validator refuses such a routine call.

Cost: the evaluator times the kernel with the call taken in every iteration (`timing::fire_cycles`, the routine's
own cycles not counted) and reports the live registers' save and restore apart (`timing::save_cycles`: one store
and one load per register of `Kernel::live`, no pairing assumed), on both CPUs (the CLI's `always fire` line).

Validation: the fire courses of section 3.6 (single, consecutive, every iteration; each prologue, loop and
epilogue site). In a fired iteration the reference (`symref::call`) gives the routine the words it may read as
the iteration left them and writes fresh values to those it may write, and the iteration goes on; the kernel run
must show the same words at its call, the routine's effect then lands, and every data and index register outside the
kept set above becomes unknown (`Ctl::keeps`), so a value the kernel holds across the call outside `Kernel::live`
fails. Mutation tests (tests/validate.rs): a store the routine reads placed after the call, and a live register
left out of `Kernel::live`, are refused in a fired course; the contract cases are refused by `check`.
Simulator (tests/timing.rs): residual kernels (SIMD with a record recurrence, SISD with a ring word a later
iteration reads through another object), one stage and three, both CPUs: the evaluator gives the simulator's
cycles with the call never, always and sometimes firing, and a routine that inverts every register outside the
kept set leaves the results as the empty routine does.

## 4. Machine model: one source of truth

The engine reads every timing number from `sharc_isa::machine::Machine` (ADR-TC-SHARCPLUS-TIMING), the model
the scheduler of sharc-cc, sharc-wcet and the simulator's SHARC+ stall charging already share:

| rule | source |
|---|---|
| result latency into a compute (1 on 2146x, 2 on SHARC+) | `latency(Dep::TwoCycleResult)` |
| load or move result to a use | `latency(Dep::True)` |
| both multiplier operands from the previous compute (2146x 1 stall; SHARC+ N-1 2, N-2 1) | `stall(Hazard::MulOperandsFresh, d)` |
| float multiply, then a fixed-point operand (2146x) | `stall(Hazard::FmulToFixed, d)` |
| fresh two-cycle result moved out of the PE (SHARC+ swap / ureg move) | `stall(Hazard::TwoCycleResult, d)` |
| DAG register written, then used for an address | `stall(Hazard::DagLoadToAddr / DagImmToAddr, d)` |
| DM and PM access to the same block | `extra(Extra::DmPmSameBlock)` |
| compute, then a conditional branch or call | `stall(Hazard::CondBranchAfterCompute, d)`, `flow_cost` |
| PM-bus data access vs the fetch of instruction n+D; conflict cache of 16 sets x 2 entries, LRU | new: `Machine::pm_conflict()` (D = 2 on 2146x, 5 on SHARC+), this change adds it to the trait |
| operand fields a compute reads (SHARC+ "phantom" reads: the unused field of `ABS`, the MF fields) | the decoded `sharc_isa` compute fields, as the simulator reads them |

The engine never keeps its own table of these numbers. Rules the trait does not hold yet are added to the trait
(and the simulator reads them from there), not to the engine.

The **exact evaluator** (`timing`, `timing_plus`) runs the emitted code as decoded words along its executed path
(straight code, the hardware loop, each guard call taken or not, the return) through an issue model built from
those rules: one cycle per instruction, plus its stalls (ADSP-2146x: `sharc_wcet::pipe`; SHARC+: a history of
the last results as the simulator keeps it), the PM conflict cache state (fetch n+D, sequential on the 2146x,
along the path on SHARC+), mode register writes, the taken branch, taken conditional calls, and SHARC+'s loop exit
flush (E2, unless the loop runs F1-active) and branch predictor (128 sets x 2 ways, 2-bit counters, no prediction
in the last three instructions of a loop). It is the reported cycle count. The search accepts a schedule only
when the evaluator times its emitted loop at exactly II cycles per iteration (the difference of a 64- and a
32-iteration call, guard not taken), so ordering attempts by II is ordering them by the evaluator's steady state;
the fixed per-call part (frame, prologue, epilogue) is reported, not ranked.

The branch predictor and the mode-write costs are in the shared model: `Machine::predictor` and
`sharc_isa::btb::Btb` (the simulator, the engine and the WCET analyser's worst branch cost use the same code), and
`sharc_isa::machine::mode_write_extra` with `Extra::ModeWrite` and `Extra::SimdModeToggle`. SHARC+ mode writes
follow PRM table 4-42 rows 6-7 (an SREG update 5 cycles, a BIT SET/CLR of MODE1 PEYEN alone 0); the simulator used
to charge the 2146x's 1 cycle (its open question "SREG/SYSCTL effect latency ... the 2146x mode-write cost is
kept") and now reads the model.

**Differential test** (REQ-TC-783): generated kernels (random descriptions of each op class on both CPUs, and the
G1/G2 kernels) are run on the simulator (`sharc` crate, dev-dependency), and the engine's predicted cycles must
equal the simulator's cycles for the loop, the prologue and the epilogue. A mismatch is a model bug to fix in the
trait or the simulator, never a fudge factor.

## 5. Search

One **attempt** is a deterministic function of (description, CPU, II, seed, knobs):

1. Order: priority = height (latency-weighted longest path to the end) + a program-order term + per-op noise drawn
   from the seed. Knobs (drawn from the seed): the program-order weight, the lookahead window, the register reserve
   per class.
2. Placement, op by op, at the earliest cycle >= ready time where the modulo reservation table has the unit and
   bus slots (compute field: MUL, ALU, or both as one multifunction with operand-group constraints; one DM and one
   PM access; one register move), the PM conflict sets allow a PM access (at most 2 per set modulo II, with the
   rotation the emitter will use), and every operand and the result get registers:
   - a register holds a value from its write to its last read; occupancy is checked modulo II (so a value lives at
     most II cycles; longer lifetimes are split by a move or a spill);
   - operand registers must be in the multifunction group of their role when the op shares the compute field;
     otherwise any register;
   - loads are placed backward from their first use, as late as the bus allows (short lifetimes);
3. **No deadlock**: when a placement fails for lack of a register, the attempt does not fail; it applies a move:
   - *rematerialise*: a load whose value has another use far away is re-issued before that use (tables and
     records are re-read; the earlier copy's register is released);
   - *spill*: a computed value with a far next use is stored to a private spill pair slot (a region KSYN adds,
     2-word lane-paired, REQ-TC-385/386 P3 amendment) and reloaded before the use;
   - *move*: a value whose role group is full is copied to a free register of the right group (`R = R`, one compute
     slot or a ureg move);
   - only when none applies within II cycles does the attempt fail (then the search raises II).
4. Layout and addressing: record and table words are ordered by first access time per bus, so each region is read
   by one post-modify stream; modify registers come from the access deltas (at most the free M registers per DAG).
   An access alone in its instruction, of a place that does not move circularly (tables, records, non-circular
   streams), rides on a chain of its place as `DM(imm, Ii)` (type 4, no update, `imm` in -32..31 from the chain's
   next post-modify access; broadcast loads through I1 / I9 too, PRM "Broadcast Load Mode"); one out of range
   joins the chain (REQ-TC-786); when offsets leave a DAG short of index or modify registers, that DAG is
   addressed with chains only (the G1 trk kernels keep their seeds: II 64 now 2360 cycles per 32-call, II 70
   unchanged). The `lone` knob makes loads and stores prefer instructions without another
   access, so passes with more accesses than modify registers allow still address; the DM/PM placement of regions puts DM-side regions in block 1 and PM-side
   regions in block 2, so no instruction has a block conflict.
5. Emission and exact timing: the evaluator's cycles are the attempt's score.

The **search**: for II from the lower bound up, run `budget` attempts with seeds `hash(key, II, k)`; keep the best
(cycles, then fewer moves, then lowest seed); then hill-climb: perturb the noise of the ops on the critical
resource or register class of the best attempt and keep improvements. The budget is counted in attempts, not
time, so builds are deterministic. No hashed containers iterate in the engine (`BTreeMap` / vectors only).

**Bounds and declines** (REQ-TC-840, `bound`). The search starts at the highest of: compute fields
(multifunction multiply/ALU pairs, single-field ops, a select two, a guard two), data buses (a region the
description puts on DM or PM keeps that bus, a region on either bus takes one bus for all its accesses, tables
split per access, exact over the reachable splits; gathers, guards, selects' copies, register transfers and lane
stores (two) and broadcasts through a scratch DAG register (two) take whole instructions; a PM access past the
32 entries of the PM conflict cache, 16 sets x 2 ways on both CPUs, stalls at least one cycle per iteration and
counts as one, REQ-TC-894), recurrences, the
critical path within the stages an iteration may span
(`Budget::stages`, section 5.1), and an exit guard's tail (latency to the guard, its
instruction, the stores after it). **Second broadcast region** (REQ-TC-842, `ir::broadcast_via`): only I1
broadcasts on DM and I9 on PM, and one index register points at one place, so of the regions a description fixes
on one bus with broadcast loads the one with the most keeps the broadcast register and the others' broadcast loads
go through a scratch DAG register of the other DAG: `Ix = DM(...)` alone in its instruction, then `Rn = Ix` in
the next (a transfer to a data register writes both processing elements in SIMD; `symx` and the simulator agree).
The scratch is apart from the patches' and lane stores' and its DAG is saved like theirs; kernels without such a
region keep their code byte for byte (`tests/semantics.rs second_broadcast_region_reaches_both_lanes`). A
search that finds nothing returns `Decline`: the bounds and, per II tried, the
commonest reasons attempts missed (`place_why`: the check that kept the failing op from most of its times -
compute field, bus slot, an operand load's bus slot or register, multifunction groups, hazards, result
register; an iteration longer than II; the addressing's index or modify registers; the evaluator).

**Robust rules** (`Knobs::robust`, `Budget::robust`, default on; off reproduces the kernels of the engine
before them): a reload or an unshared load takes a bus slot only while the accesses still to place keep their
slots and a quarter of them as margin (`place_room`); solo accesses are addressed latest first and start a
chain of their own when out of every chain's offset range, while an index register and their step's modify
register are left; an exact attempt whose accesses ran out of index or modify registers is retried with
`Knobs::pairs` 6, 3 and 0: only that many accesses of places at producer-given offsets (streams, fixed
regions, rings) may share an instruction, the others go alone (type 4, no modify register). Rotary passes of
streampass (computerotary, 17 descriptions): 14 schedule (budget 60 attempts, climb 500), e.g. bb8 p2 II 40
for bound 38 (was none), bb1 p10 47 / 42, bb1 p3 45 / 40; the others 20-60 % above their bound, the misses
naming the one-stage window (the iteration needs more than II), multifunction pairing (compute field) and
operand registers. Rotary L2 with the rules: II 71 (adsp-2146x, was 72) and 84 (adsp-2156x).

### 5.1 Multi-stage emission (REQ-TC-841)

An iteration may take longer than II: the scheduler places its ops up to `stages * II` (the attempt's
`Knobs::stages`; with the robust rules each attempt draws it from 1 up to `Budget::stages`, `KSYN_STAGES`, default
3 in the binary), and registers are held modulo II as before (a value lives at most II cycles). The emitter runs
part `p` at body position `q = (t - r) mod II` in stage `sigma = floor((t - r) / II)` (`layout::stage_of`, `r`
the rotation): pass `b` of the loop runs it for iteration `b - sigma`. With `lo` the stage of time 0 (-1 when
`r > 0`) and `hi` the last part's stage (at least `lo + 1`), `D = hi - lo`:

- prologue: passes `lo .. lo + D - 1`, each with the parts of iterations >= 0 (the first from the body position
  of time 0);
- loop: `count - D` whole passes (one less with patches: the peeled pass follows the loop);
- epilogue: passes `lo .. lo + D - 1` counted from the count, each with the parts of iterations < count (the
  last up to its last part); a `keepx` word is saved before the pass that stores the last iteration's word.

A one-stage schedule (`D = 1`) gives exactly the code of the earlier emitter (rotation prologue, `count - 1`
bodies, epilogue), byte for byte. The least count is `Kernel::min_count = D + 1 + peel` (contract line
`stages S min_count M` when `D > 1`); an exit kernel's re-entry with fewer iterations left takes an entry
without the loop (section 3.6).

Chains in the straight passes (`emit_ptr`): a pass that runs only some stages skips the other stages' accesses,
so a chain's post-modify walk can break. The emitter tracks where each chain points (a word address in the frame
of the entry's first iteration, or after the loop of the count) and before an instruction that reads the chain
(an access of its own, an access riding on it by offset, a guard whose routine gets the pointers) moves it with
one `MODIFY(Ii, d)` (the shortest way round a block) to where the steady body points it there: its next access
in body order, iteration `b - sigma`. After the loop the chains are where the steady body leaves them; at the
end a ring chain is moved to its start for iteration `count` (the exit reads the phase there). A chain starts
where the steady body points it at its first reader in the prologue (least stage, then body order), so a chain
whose accesses run in body order through the passes needs no move, which is every chain of a one-stage
schedule.

Validation and timing are unchanged in kind: the symbolic run and the evaluators follow the emitted code, the
counts start at `min_count`, and an exit kernel with `D > 1` adds fire courses that reach every prologue,
loop and epilogue site and every entry without the loop (`validate::fire_courses`). Tests:
`tests/validate.rs multi_stage_kernels_validate` and `tests/timing.rs multi_stage_matches_simulator` (every
shared description, rotation 1, up to four stages, both CPUs; the exit kernels never, always and sometimes
firing).

### 5.2 Registers and spills (REQ-TC-843)

Registers are held modulo II (`regs`): a value lives at most II cycles, from its write to its last read. A loaded
value whose uses are far apart is loaded again (rematerialised); a computed value cannot be, and a value that
waits for a far use keeps its register. In large passes (trk_hot: 230 ops over three lane pairs) the registers
fill with such values, operands of ready ops find no register and the ops' deadlines pass.

A spill is a rewrite of the description (`spill`), not a move inside an attempt: value `v` gets a scratch word
`KSPILL.sK` (region kind `scratch`, bus `any`), `store KSPILL.sK v` right after its statement and
`v~rK = load KSPILL.sK` before its first use that reads the reload; uses the spill keeps direct (`Spill::direct`)
read `v` as before, a guard's flags and kept values always do. Every later stage treats the store and the reload as
ordinary accesses: the reload is a load placed on demand before its use (and loaded again when its uses are far
apart), the word's dependences come from program order (store before the reload; the reload before the next
iteration's store, distance 1), the layout orders the scratch block like a record. Scratch words are not ordered
against a guard (`ir::barrier`), so a spill may be stored before an exit guard: the routine never reads it, and an
iteration that re-enters through the prologue stores it again. Values, objects and regions keep their indices;
the new ones follow, so the kernel is validated against the description before the rewrite
(`Ctx::rewritten`, `Ctx::orig`: `symref` runs it, the scratch blocks are skipped like the save areas).

Choice by cost (`search::Rounds`, robust rules only): a failed attempt names the computed values it held longest
without a read (at least half an II, with a use a reload could serve; `sched::Wish`, four at most) and which of
their uses it had placed. When an II's restarts and climb find nothing, the values named most often (by summed
age, `Budget::spill` per round) are spilled, each keeping direct the uses most attempts had placed, and the II is
searched again, up to `Budget::spill` rounds, while the bound with the spills' accesses stays at the II; only
values at least a tenth of the failed attempts named are spilled. Each II starts from the description without
spills (a schedule a higher II finds without them needs no extra accesses). The library's default budget has no
rounds (a caller that allows them emits from the rewritten description); the binary allows 3 rounds of 4 values
(`KSYN_SPILL_ROUNDS`, `KSYN_SPILL_PER`). `Found::spills` and the cache record (`spills=` field) carry the rounds;
`spill::apply_rounds` rebuilds the description. Tests: `tests/validate.rs spilled_kernels_validate` (every shared
description with every computed value spilled, `spill::every`, up to three stages, exit guards included, both
CPUs), `wrong_spill_reload_fails`, `tests/semantics.rs spilled_values_reach_their_uses` (simulator).

Gathers: a gather's index read from a loaded value in a register must be there at the transfer, `lead`
instructions before the gather (`ready_vi` adds the lead for loaded values as `data_lat` does for computed ones);
the spilled gather kernels found it.

**Cache** (`cache`): the key is an FNV-1a 64 hash of the canonical description text (`ksd::print`), the CPU,
the engine's hash (`cache::ENGINE`, REQ-TC-1276, 5.11) and the budget. The record is the II and the
knobs of the attempt that made the schedule, one text line per record in the cache file (`--cache FILE`;
`sharc-cc` keeps one per user by default, clocking.md 4.25); with a hit
the engine replays that one attempt (G1 kernel: 0.58 s searched, 0.03 s replayed, the same text). A record that
does not parse or no longer replays is ignored and the search runs and stores again. The budget in the key includes the
constructive core's mode, the spill rounds, the robust, pressure and rematerialisation settings and
`search::SEARCH_POLICY`, a version raised whenever a change to the search can give another schedule for the same
description and budget (REQ-TC-975, 2026-12-15): before that a record of the serial schedule could be replayed for
a search that would now do better.

The file (REQ-TC-1400) is append-only: a line is `KEY ENGINE CHECK VALUE`, the key and the check (FNV-1a 64 of
the key, engine and value) in 16 hex digits and the engine's hash, so that a torn or damaged line never reads and
the records of other engines can be dropped. A later line of a key is read over an earlier one, and a search's
record over a beaten mark (5.11) whatever their order. Writers append one whole line each under an advisory lock of
`FILE.lock` (kept beside the file; a torn last line is ended first), so processes and threads writing at once lose
nothing; a reader keeps what it has read and reads only the lines appended since. A file the next line would take
past `cache::CAP` (32 MiB) is rewritten under the lock with only this engine's records, the oldest dropped to half
of it, and renamed over the old file.


### 5.3 Register pressure in placement (REQ-TC-844..846)

The attempt is a cycle-driven list scheduler; on its own it places every ready op as early as
the units allow, so computes from loads only fill the 16 registers long before their consumers
(trk_hot: full by cycle ~17). Robust attempts draw a lateness knob `late` (off, 0, 1, 2, 4):

- **Late placement.** Each cycle an early start is estimated for every unplaced op (placed
  predecessors and latencies, and the unplaced computes it depends on at two a cycle). An op
  that opens more computed values than it closes waits while its result would be held longer
  than `late` cycles before its last consumer; through a chain (the last use combines it with
  loaded values only into one new value) the chain's end counts. Ops near their deadline never
  wait, and when nothing else is ready the least waiting go.
- **Closers first.** An op that ends a held value's life joins the candidates outside the
  program-order window.
- **Room.** An op opening more values than it closes is placed only while three registers stay
  free for operand loads (`sched::RESERVE`).
- **Squares.** Every operand position is a use: `x * x` closes `x` (it held its register for the
  kernel before).
- **Exit guards.** Stores follow an exit guard, so values made before it and read after it
  cross it in registers (`bound::guard_live`). A decline names their count; when attempts fail
  and the count exceeds 13, the next spill round (5.2) spills the excess.

**Portfolio (REQ-TC-847).** The rules above help some descriptions and hurt others, so a robust
search is two searches with fixed budgets: first without the rules (the attempts before them,
seed for seed, with the whole budget), then with them at the IIs below the one the first found,
with a fixed share of the attempts and climb steps (`Budget::pressure`, percent, default 100,
`KSYN_PRESSURE`). The lower II wins, the first search on a tie; no description gets worse than
without the rules, and the cost is at most the first search plus the share.

### 5.4 Rematerialization (REQ-TC-856..857)

A value made before an exit guard and read after it from loads, pins and invariants alone (a
cone of at most `remat::MAX_CONE` computes, no gather, no pinned result, nothing of the
iteration before) can be made again after the guard instead of crossing it: `remat::apply`
clones the cone's computes with fresh values just before the first statement after the guard
that reads it, those reads take the clone, and computes nobody reads any more are dropped (a
value read only after the guard moves there). The cone's loaded values are loads, which the
scheduler loads again when their uses are far apart, so the rewrite adds no memory statements.
A spill round (5.2) carries it as `mV` (`Spill::remat`), so caches, `apply_rounds` and
validation against the description before the rewrite (`Ctx::rewritten`) are shared with spills.

The exit-guard round chooses per value, earliest made first: rematerialize when the loaded
values the cone reads that nothing after the guard reads yet (the loads it may add) are at most
the two accesses a spill costs and the bound with the clones' computes stays at the II (compute
slack at that II); otherwise spill (`Budget::remat`, `KSYN_REMAT`).
### 5.5 The constructive core (REQ-TC-872..879)

The attempt of section 5 decides an op's time and its registers in one greedy step and never takes a step
back, so a register or a row it gave away early can leave it without a move (trk_force: no schedule at 2.2
times its bound). Sections 5.2-5.4 reduce how often that happens; none of them bounds it. The constructive
core replaces "an attempt may fail anywhere" by a guarantee, and the seeded search stays as an optimiser.

**Guarantee (REQ-TC-872).** Every description that `check` accepts and whose bounds are finite gets a
schedule at an II no larger than its *serial length* S: the instructions of the description run one
statement at a time in program order (each statement's own template, latency and hazard gaps as empty
instructions, a spill store and reload where program-order liveness exceeds the registers). The engine's
result is the best of the strategies, so its II is at most S. The serial schedule exists by construction:

- order: every same-iteration edge runs forward in program order (`ir`), so delaying a statement meets every
  latency, hazard and quiet-row rule; loop-carried edges hold with the iteration inside one II and a tail
  gap of the largest latency;
- rows: one statement per instruction, so no unit, bus or multifunction-group conflict; a region of either
  bus goes to DM; accesses the description fixes on PM stay within the conflict cache or `bound` declines;
- registers: a statement needs its operands and results at once (`check` bounds that against 16 less the
  pins, guard `keep` values included); a value not needed is loaded again or spilled (`spill::apply`,
  furthest next use first), so program-order liveness never exceeds the file. Loading again needs a free bus
  slot, which a schedule of one statement per instruction does not have: when loaded values wait at the
  fullest row, the serial driver leaves a row free for each second load of those values
  (`Params::refresh`): before a statement that reads one after other statements, and before a store of its
  word while later statements still read the value loaded before (a value a residual call keeps from the
  words the iteration stores waits from the store to the call, not from its first read);
- addressing: every access is alone in its instruction and rides its region's chain or its own.

What `check` and `bound` do not yet refuse but the serial schedule cannot emit is an engine defect with a
named event, not a decline; the tests run the serial schedule for every shared description, the generated
ones and the trk descriptions on both CPUs through the validator and the evaluator.

**Layers.** Times and registers are separate phases over one exact reservation model:

1. *Rows* (`rows`, REQ-TC-873): the modulo reservation table of 5 without registers. A node is a statement's
   template: a compute field; a bus slot; a select's compare and its copy alone; a gather's transfer, index
   row and load alone; a lane store's or a scratch broadcast's two instructions; and the guard as one node,
   its flag op, the ALU-quiet rows, the compute-free row and the call alone (REQ-TC-875), so the call's rows
   are reserved as a block before any compute is placed and are never found one at a time. `fits`, `put` and
   `take` (undo) are exact for units, buses, PM conflict sets, hazards between neighbours and the
   multifunction field; register groups are left to phase 3.
2. *Times* (`ims`, REQ-TC-874): iterative modulo scheduling (Rau 1994). Nodes by priority (the guard node
   first, then height at this II; a load right after its first consumer); a node takes the first row with
   room in its window from the placed neighbours (forward from the earliest start when predecessors are
   placed, backward from the latest when only successors are, so loads and producers sit next to their
   readers); with no row it is forced at the window's edge and the nodes holding those rows or breaking an
   edge are evicted and queued again. Register reach is an edge: a reader at most II after the write (no
   modulo variable expansion; a value never overlaps its next copy). The budget is a multiple of the node
   count; the span stays within `stages * II`. A sink pass then moves each producer as late as its readers
   allow, so results do not wait in registers (REQ-TC-879). The serial driver is the same layer without
   eviction: program order, the next free row.
3. *Registers* (`color`, REQ-TC-876): the schedule gives modulo lifetimes (write to last read, as `regs`
   holds them); they are coloured as circular arcs with the constraints that remain: pins, the role group
   of each operand of an instruction that packs a multiply with an ALU op, a select's result in its else
   operand's register; on SHARC+, no two-cycle result written within the stall distance before a compute that
   reads a register it does not name (a unary ALU operation's unused operand field: R0 alone, R12 packed; the stall rules
   count it as read; the field and the units come from the encoded instruction, `timing_plus::compute_profile`)
   takes that register. Loaded values are cut where their readers are far apart and a bus slot is free (a
   second load). The result is the `Schedule` of 5 (parts with registers, value instances), so layout,
   emission, the evaluator and the validator are unchanged and remain the only judges.
4. *Repair* (REQ-TC-877): when colouring fails it names the cause and the times are made again: more values
   live than registers at a row -> spill (or, by 5.4, rematerialize) the computed value with the longest
   wait there, a rewrite of the description as in 5.2; a packed pair whose operands cannot meet their
   groups -> that pair is kept apart; an addressing failure -> fewer shared accesses (`pairs`); an
   evaluator stall -> the two instructions are kept apart. Each repair removes a cause for good, and the
   chain ends at the serial schedule, which needs none: hence the guarantee.

**Portfolio (REQ-TC-878).** The core is one more strategy of 5.3's portfolio: per II from the bound up it
runs once (deterministic, no seed) before the seeded attempts; the search of 5-5.4 then runs as before at
the IIs below the core's result, and the serial schedule is the last resort after the span. The lowest II
wins and the earlier strategy on a tie, so no description gets worse; without the robust rules the core
does not run and the kernels are those of the engine before it, byte for byte. A cache record carries the
strategy (`;core=1`) and its repairs with the spills.

Not in this design: modulo variable expansion or rotating copies for values that would live longer than II
(section 10), and an exact (ILP/SAT) schedule for small kernels; both fit behind the same layers.

**Status of the implementation (2026-12-13, work in progress).** Modules `rows` (reservation table with
undo), `ims` (times), `color` (registers) and `core` (repair loop, judges, serial driver); off by default
(`KSYN_CORE=1` runs the core first and the old search below its II, `KSYN_CORE=2` the core and the serial
schedule only; the result line names the layer). Differences from the text above: a load statement is a node
of its own (placed right before its first placed reader) and a later pass splits it for far readers; the
guard is anchored at a fixed time (two stages, then one, then free) and nodes get static windows from the
edges; a spill round takes the values that wait longest at the fullest row; a multiply and an ALU op share
an instruction only when their operands fit their values' preferred role groups, and values that crowd a
role group are kept out of packed instructions on the next round.

What holds: on the shared test descriptions, forty generated ones and twenty over a still record of many
scattered words the core returns a validated kernel at an II no larger than the serial length on both CPUs
(`tests/core.rs`); the wide addressing's kernels compute on the simulator the words the searched kernels
compute (`tests/wide.rs`). What does not hold yet:

- The guarantee on large records: addressing is now constructive (REQ-TC-890, 2026-12-13). With the robust
  rules, when the post-modify chains leave the registers short (a core schedule: first), every access gets
  a form that needs no modify register: an access alone among the accesses of its instruction rides by
  offset, type 4 (`-32..=31`, a data register, compute beside it) or type 15 (a 32-bit offset, any
  register, no compute beside it), on a chain of its place or on a *still* chain (an index register at a
  fixed word, never post-modified) of a place that does not move between iterations; a data-register
  access post-modifies by an immediate (type 4, `DM(Ii, imm)`) instead of a modify register. The repair
  of an addressing miss goes up to `alone` 3: every access alone in its instruction without compute, so
  every access of a fixed place may ride by any offset. The serial length S counts that (each access an
  instruction of its own), the serial driver takes each load right before its first successor in the
  iteration (not all loads first), and the core runs only up to S, so the result is never above S. The
  tracking kernel's serial schedule exists (II 280 on the 2146x, 353 on the 2156x, validated, evaluator
  steady == II). Not covered yet: two broadcast places on one DAG (one broadcast index register each) and
  a circular place whose chain needs more distinct large steps than modify registers; a pointer-set
  instruction (`Ia = MODIFY(Ib, imm)`) in a row of its own is the planned fallback for both.
- Quality on large kernels (2026-12-13, REQ-TC-891, REQ-TC-892). The times phase now places a pipelined
  schedule first *backward* from the anchored guard: from the last row down, each row takes the nodes whose
  successors in the iteration are placed, the one with the latest earliest start first, so a node meets its
  successors fixed and its window open below and no window of one instruction arises between the guard and the
  next-iteration edges. What it leaves goes to iterative scheduling, whose forced row is the one where the
  nodes in the way and the neighbours whose edges break cost least to evict (more the more often a node was
  evicted). Each anchor tries the backward placement, then iterative scheduling alone; a move of a placed node
  (sink, hoist) restores it where it was when it fits nowhere else. On the tracking kernel (2146x) the times
  are found from II 84 (the bound is 72; before: none up to 132). The registers then fail: loaded record
  words read along long chains crowd the role groups and the file. A loaded value that lives too long is now
  loaded again for its readers after the widest gap between its reads (`Spill::again`, `reload`), before any
  write of its object and only while the table has spare bus slots; on the tracking kernel the bus is then
  the limit (97 accesses at II 84) and the times fail again after a dozen such rounds, so the kernel still
  gets the serial schedule. What is missing is register-aware placement: tried and dropped (each made the
  times fail at every II): refusing packed pairs whose operands' known lives crowd a role group, and gating
  the backward rows by the values live. On the small descriptions the core's II sum is 2 % lower than with
  iterative scheduling alone (better on 37 of 160 cases, worse on 7); the old search stays the optimiser.
- Why iterative scheduling fails on large kernels (2026-12-13, measured on trk1_rt): not the static windows.
  Each node's window from the edges, the anchor and the stage count is wide (on the 2146x at II 64 at least 38
  rows with the guard anchored, 169 free); what collapses is the window between placed neighbours. The
  backward pass packs the chains below the anchor as late as they go, so a node left over meets a window of
  two or three rows; the forced row past it breaks one successor's edge (cheaper than the blockers), that
  successor is forced later, and the cascade drives the chains into their latest starts, where a few
  multiplies evict each other until the budget is spent: at every II from 60 to 100.
- Exact times (REQ-TC-895, REQ-TC-896; prototype, `KSYN_EXACT=<conflicts>`, `SIR_CLOCK_EXACT` in the compiler): the
  times of one II as a SAT problem. Each node's start is order-encoded over its window, cut to a deadline of the
  latest earliest start plus one II;
  an option per time and bus that fits an empty table; each edge one clause per time; per row modulo II
  the template's claims with the table's conflict rules (one multiply, ALU op, move, call, conditional copy,
  gather and access per bus; the pairs of claims that exclude each other; packed pairs by the pairing rules),
  PM accesses within each fetch conflict set's ways, and the stall rules. The workspace's SAT solver (`z3
  -dimacs`, `sir-smt`) solves it; the table replays the times and a placement it refuses becomes a clause.
  Register pressure is lazy: where the replayed times hold more values than registers at a row (the file less
  the pins, or the role group the values prefer), that row gets an at-most bound over "value live at that
  time" variables and the solver runs again. The solver is CaDiCaL in process (`sir_smt::sat`, ADR-TC-KSYN-SAT),
  incremental: refinements add clauses to the same solver. A value without a preferred group counts in the role
  group its multifunction readers read it in. On a register miss for want of room the file bound keeps one more
  register free and the same model is solved again. The register phase colours exactly (REQ-TC-897) when its
  greedy orders miss. The solved times are coloured as they are: the bounds hold for them, and the sink and
  hoist passes of iterative scheduling, run after them before, moved readers of loaded values later past those
  bounds (the role groups crowded at every refinement). Status: small descriptions reach their pipelined II
  (select 9 where iterative scheduling gave 18); the tracking kernel's description reaches a pipelined kernel
  that the evaluator times at its II: II 64 on the 2146x and II 72 on the 2156x (the bound is 60; lower IIs are
  not tried yet).
- Determinism (2026-12-14). A compiler's output must not depend on the machine's speed or load, so the exact phases
  have effort budgets, not time budgets: the exact times phase gets `Params::exact` SAT conflicts per run of the
  core (one repair round), shared by the run's solves (refinements and the register headroom steps) and counted as
  the clauses the solver learns; the exact colouring gets a fixed number of conflicts per colouring. CaDiCaL is
  deterministic for the same clauses and limits, iterative scheduling counts placements and the seeded search
  counts attempts, so the same description, CPU and settings give the same kernel. The effort is part of the
  search's cache key and of the core's cache record (`eN`). A wall-clock cap per solve (`Params::cap_ms`, default
  30 minutes) remains only as a safety net: a solve it stops answers `Capped`, the run fails with `Miss::Capped`,
  the search with a decline that names the cap (no serial schedule or other strategy stands in), the engine writes
  an error on standard error and the compilation fails (sharc-cc: an error, never today's code for the loop; the
  `sharc-ksyn` command: exit status 2); it never chooses between results (REQ-TC-898). Tests: `tests/core.rs
  exact_kernels_do_not_depend_on_load_or_time` (the same kernel idle, with four busy threads, with a
  one-millisecond cap unless that stops it, and with an effort too small to finish; a search whose cap stops it
  fails) and sir-smt `tests/sat.rs effort_is_deterministic_and_the_cap_is_loud`.
- Addressing capacity in the exact times (2026-12-14, REQ-TC-899). An addressing miss used to send every access of
  a place at producer-given offsets alone at once (`Params::alone` 1), which raised the bus bound; on the
  instruction-record description (trk_force_r: 24 words between word 11 and word 220, five general DM index
  registers, two of them for the streams) the exact times then found no schedule. Now the emitter's addressing goes
  on past its first miss with counted registers and reports the miss as a `Shortfall` (`addr`): the index registers
  the places at producer-given offsets held, and how many more those places and the others would have needed. The
  repair sets `Params::pairs` to the registers those places held less what the others were short, and at each
  further miss lowers it by the registers short (by one when a miss has no count, such as a modify register or a
  scratch register). With a limit the exact times give each such access one option per form (`rows::Access`):
  sharing its instruction (a post-modify chain), alone among the accesses beside compute (`-32..=31` from a chain),
  or bare (nothing else in the instruction: a 32-bit offset from any chain of its place), with a cardinality bound
  of the limit over the first two, so the solver chooses which accesses keep compute or a partner. Limit 0 (every
  such access bare) always emits; a miss after it goes on to `alone` 2 and 3 as before. Iterative scheduling,
  without a choice, lets the first accesses in statement order count. Test: `tests/core.rs
  exact_times_keep_the_pairs_limit`.
- Index registers per window (2026-12-14, REQ-TC-901, draft). A near access (alone among the accesses, compute
  beside it) reaches `-32..=31` words from its index register, so the near accesses of a place that does not move
  between iterations (a fixed region, a stream of step 0) need one register per 64 words, not one each. The exact
  times count them so: per place and bus, a variable per window starting at an accessed word, each near option
  implies one of the windows that hold its word, and the at-most bound runs over the shared options, the near
  options of moving places and the windows. The addressing matches it: a still chain for a type-4 access points into
  the window of the least cover of its place's type-4 words (from the lowest word up, each window starting at the
  lowest word left), placed so every word of the window is in reach, so it needs no more still registers than the
  solver counted. Test: `tests/core.rs near_accesses_count_per_window` (records of 32 words at limit 1: kernels with
  more near accesses than the limit, within one window; they emit and validate).
- Conditional lane stores (2026-12-14, REQ-TC-902, draft; `KSYN_TF=1`, `SIR_CLOCK_TF=1`). A lane store was two
  instructions (the lane to a scratch DAG register, its one-word store) and a scratch DAG register. With the setting,
  a lane store to a place that does not move between iterations is one instruction: `IF TF DM(imm, Ii) = Rv` (lane x)
  or `IF NOT TF ..` (lane y), addressed at its pair's first word. BTF is set in PEx and clear in PEy (`BIT SET ASTATx`,
  `BIT CLR ASTATy` in SISD at the loop's entry, after `enter`), so in SIMD one PE stores its word of the pair (PEx at
  the address, PEy at the next; PGR 4-103). From the shared machine model and the assembler: the condition applies to
  the compute too, so the row has no compute (`Claim::NoComp`); a conditional post-modify stalls the next use of its
  index register (2 cycles on the 2146x, 5 on SHARC+), so the address is a type-4 offset without update from a chain
  in reach or a still index register (type 15 has no condition); a condition right after an ASTAT write sees the old
  flags (the entry's writes are far from the loop). ASTAT is caller-saved, so a kernel whose guard calls a routine the
  description does not give keeps the two-instruction form; the description's own routine sets BTF again before its
  return (`rvalidate` checks it; the kernel's validation takes BTF as set after such a call and unknown after any
  other). The rows, the bounds (one instruction without compute, one alone on the buses), the registers (the value is
  read in the store's own instruction) and the addressing follow the form; the kernel's validation runs the
  conditional store per PE on BTF and refuses one where BTF is unknown or that post-modifies. Tests: `tests/wide.rs
  conditional_lane_stores_compute_the_searched_words` (simulator, both CPUs: the same words as the searched kernels),
  `tests/routine.rs routine_sets_btf_back_for_conditional_lane_stores` (mutation: without the bit operations the
  routine is refused). Not yet: a store whose place moves (a type-3 `DM(Mb, Ii)` with a modify register would reach
  it), a residual call (a call stub that sets BTF again), and the graph's edge to the store still counts the transfer's
  early read (one cycle of latency more than the form needs). On by default since 2027-01-02 (`KSYN_TF=0`,
  `SIR_CLOCK_TF=0` turn it off): in SIMD a store of a DAG register writes both words (PGR 2-13, 6-4; PRM 7-4), so the
  other form has its store in SISD between two mode changes, 7 cycles on the 2146x and 15 on the 2156x. It stays for
  the places named above and for a kernel that calls another routine. The source of the conditional form is a data
  register, never a DAG register: each PE then stores its own word on its own condition (PGR rev. 2.4, table 4-45,
  p. 4-104; SHARC+ PRM rev. 1.4, chapter 4, register-to-memory moves, complementary pairs: with the condition true in
  PEx and false in PEy, `r2 transfers to location I0`, no move from s2).
- Best exact times when the effort is spent (2026-12-14, REQ-TC-903, draft). The exact times phase keeps the best
  times it solved that keep every edge but break register-row bounds (the fewest broken). When the run's effort is
  spent, those times stand in the table instead of no times, and the colouring judges them: register bounds are a
  sufficient condition, so such times often colour, and otherwise the colouring's miss names the repair. The times
  are given once per model until a solve finds others (a run whose effort is spent does not judge the same times
  again at every headroom step). Test: `tests/core.rs spent_exact_effort_keeps_the_best_times`.
- Mending the exact times in neighbourhoods (2026-12-14, REQ-TC-905, draft; `ims/exact/mend.rs`). Once times broke
  register bounds, a solve of the whole model takes at most 1/8 of the effort left; when it is spent, the rest
  mends the best times. Every register bound has its own activation literal, assumed by every whole solve. A
  neighbourhood is a band of four of the bounds the best times break: those bounds and every bound the best times
  keep are assumed, the other broken bounds are let go, the nodes of the values live in the band's rows are free and
  every other node is fixed at its best time by assuming its option. A solve takes 1/256 of the run's effort (four
  times more after every band missed in a row); a refutation frees the fixed nodes among its failed assumptions,
  better times (fewer bounds broken over all) become the best and the band stays, new crowded rows get bounds. The
  same solver serves every solve of a model, so its learned clauses stay; a repair that rewrites the description
  builds a new model (its nodes change). On the record form of trk_force_r at II 80 (2146x): the whole solve with
  about 300 bounded rows made no progress in 300k conflicts; mending took the broken bounds to 12-25 within 300k
  and to 1 within 1M, and the colouring then held. Test: `tests/core.rs exact_times_mended_in_neighbourhoods`.
- Register bounds that refute the times (2026-12-14, REQ-TC-907, draft). A whole solve assumes every register bound;
  when it answers unsatisfiable and the refutation used those assumptions (the solver's failed assumptions), there
  are times at this II, only none that hold every bound. The bounds are sufficient for the colouring, not
  necessary for the times, so the run mends its best times and falls back to them (REQ-TC-903, REQ-TC-905) and the
  registers' repairs follow, instead of "no schedule at this II within the windows". On the frozen, exit-guard
  record description of trk (the real compile's, II bound 98) that answer came at every II from 105 to 140, and the
  core fell back to iterative scheduling there; the iterative times fit the exact model without the bounds.
- Exact times carried across a repair (2026-12-14, REQ-TC-906, draft; `KSYN_WARM=1`, `SIR_CLOCK_WARM=1`,
  `ims/exact/warm.rs`). A repair used to rebuild the exact model and spend the run's whole effort again, usually to
  move one value. With the setting each run keeps where its nodes were (time, bus, access form) and the register
  bounds its model held; the run after the repair aligns the two descriptions' statements (a repair only inserts
  statements; values and objects keep their indices), fixes the shared nodes at those options by assumptions
  (freeing the nodes a refutation used, at most 16 solves of 1/64 of the effort each), takes the times as its best
  and holds the carried bounds, and then spends at most 1/8 of its effort. Without times from the carry the run
  has its whole effort. A cache record of such a run does not replay alone (the search runs again). Options
  considered: activation literals per changed edge, and a second load as a choice inside the one SAT model (an
  optional load node per loaded value and a choice per reader): both keep the learned clauses, but a second load
  or a spill adds nodes and the model's nodes are the description's statements, so either is a larger change of
  the model and of the colouring's input; left for later. Measured on the record descriptions of trk the real
  compile builds (frozen levels, 2146x, 300k conflicts per run): a repair run takes 21-36 s instead of 60-90 s
  (exit guard, II 105) and 33-40 s instead of 208 s (call guard, II 105); the seeding solves spend 0-1000
  conflicts. The register repairs alone do not converge at II 105 on either guard: each second load takes a bus
  slot, and after 6-9 of them the times fail. At II 114 (call guard) the first run's times hold every register
  bound and colour; the emitter's addressing is then 2 index registers short for the streams and 1 for the record
  and table (the record's post-modify chains need more modify values than the DAG has), which the pairs repair
  (places at producer-given offsets only) does not remove. Counting the record's and the tables' chains in the
  exact times is the next step: one register per shared access is too coarse there (a post-modify chain serves
  several), so the count has to follow the chains' steps.
- Index registers counted by the chains' steps (2026-12-14, REQ-TC-908, draft; `KSYN_CHAINS=1`,
  `SIR_CLOCK_CHAINS=1`, `laid`, `ims/exact/chains.rs`, `addr/steps.rs`). The places the engine lays out (tables,
  records, scratch blocks) get their words after the times, so the layout can follow the chains. An object accessed
  once in the loop by a plain access (a load or a store of a data register in both lanes, no broadcast) is a *main*
  object; a block's main objects take its first words in the body order of their accesses, and one index register
  walks them with one step (the object's words, one modify register per DAG), circular over their words, whatever
  the form of each access. Every other accessed object is *hot* and goes after them: an access of it that shares
  its instruction (or cannot ride by offset: a lane store, a load through a scratch register) takes an index
  register at its word, post-modified by 0; the others ride by offset (`-32..=31` beside compute, any alone) from
  a register within reach or from one set at a window of 64 words; a broadcast load takes the broadcast index
  register, which one place per DAG may hold and which points at one word (the layout puts that object where the
  register reaches every hot word). With the setting every plain access has a form in the exact times (shared,
  near, bare), the places at producer-given offsets included, and per DAG an at-most bound runs over the main
  chains, the words, the windows (as many as the hot words need) and the producer-offset places' count of
  REQ-TC-899/901 (plus a register per access without a form), within the DAG's chain registers less the gathered
  regions; the main chain's variable holds only when an access of a main object is on the bus, so a bare access of
  a hot object may count on it. The addressing builds exactly that construction first (`addr::steps`) and the
  others after it; loads of such places are not split for far readers (the count has one access per load
  statement). Test: `tests/core.rs chain_steps_count_the_index_registers` (records of state words and a table of
  constants: with the count the kernel emits and validates at the II the times were found on; without it the
  addressing is short on both descriptions; with the count disabled the test fails). The cost: a hot
  object's shared access takes a register of its own, so state words (loaded and stored) mostly go alone among
  the accesses; on the test descriptions the II rises 4-6 over the times without the count (which do not emit).
  Measured (frozen levels, 300k conflicts per run, carried times): on trk's call-guard record description (2146x,
  II 114) no run of the core misses on addressing any more (before: 2 index registers short on DM at the first
  run); the misses are register repairs (8 packed pairs kept apart, 11 second loads), after which the times fail
  at 114, as without the count at 105. The first run takes 740 s (97 s without the count: every access has three
  forms), a carried repair run 150-220 s. On trk_force_r_rec (2146x) at II 80 and 88 likewise: register repairs
  only, then the times fail (serial schedule 268). On the 2156x (II 120) the first run takes 1330 s, then 12
  second loads and the times fail. At II 124 (2146x) the core stops after 6 packed pairs kept apart and 2 second
  loads, when a miss names a value already kept apart (value 39) and the repair has nothing left to add. So no
  record-form schedule stands yet; the blocker is that the register repairs do not converge: each second load
  takes a bus slot and, under the count, makes its word hot.
  Next: chains per access level (the k-th access of each object, one chain per level along a fixed object order,
  the descents along it counted in the SAT problem), so that state words share instructions too; and loads again
  as a choice inside the SAT problem rather than a rewrite per repair.
- Second loads as choices of the exact times (2026-12-14, REQ-TC-909, draft; `KSYN_CHOOSE=1`,
  `SIR_CLOCK_CHOOSE=1`, `ims/exact/choose.rs`, `reload::realize`). A second load the colouring asks for no longer
  rewrites the description for good: it is *offered*. The run's description holds it, but the exact times may
  leave it out (a skip variable per offer; skipped, its node has no option, its edges are let go, its value has no
  life, its readers' edges and reads count for the first load, and a multiply and an ALU op that may pack reading
  the second load's value may not share a row when they may not pack reading the first load's: on trk's call
  guard the realized table refused an ALU op otherwise). So every solution before the offer is still
  one, and the solver picks the second loads together with the times. The description the times realize (the
  offers left out dropped, every value keeping its index) is coloured and judged. A cache record marks the offers
  left out (`oV` in the spill text) and replays from its times; the carried times (REQ-TC-906) hold the offers
  the run before left out. A miss offers every loaded value that may be cut at the fullest row (not only as many
  as the table has spare slots). So the core keeps converging, a miss that names only offered values makes the
  file's bounds keep one more register free (at most 3 more), then takes those second loads for good; a miss
  that names only values kept apart makes each role group's bounds keep one more register free (at most 3)
  instead of ending the core. The keep-apart as a choice too was built and measured, and removed: the register
  bounds are looser than the colouring, so the times declined keep-aparts the colouring needed (II 53 and 62
  instead of 52 and 60 on the 2156x); naming every value bound to the group at the missing row made the times
  fail likewise. Test: `tests/core.rs register_repairs_are_choices_of_the_times` (a record of state words, each
  read in two passes; at II 24 on the 2146x the core gives up without the choices, and emits, runs steady and
  validates with them; the cache record replays). Measured on eight such crowded descriptions (2000 conflicts per
  run, carried times, first II found from the bound): 2146x 30/24/24/30 instead of 32/25/25/32 on four of them,
  the others equal (two find none within 10 of the bound either way); 2156x equal. Time per search about equal.
- Level chains (2026-12-14, REQ-TC-910, draft; `KSYN_LEVELS=1`, `SIR_CLOCK_LEVELS=1`, with the chains; `laid::Run`,
  `ims/exact/chains.rs`, `addr/steps.rs`). An object of a record or scratch block on a bus the description fixes,
  accessed two or more times, each access a plain one or a broadcast load (at most one), whose load is not offered
  again, is a *level* object. Its plain loads and its stores are numbered apart; the block puts its level objects
  after the main ones in a fixed order (by first access). Per class (plain loads, stores) and level `k` a *run* is
  a stretch of objects next to each other in that order that have a `k`-th access of the class. A broadcast load of a level object is on no run: it rides the
  broadcast index register as a hot object's does (trk's record words are each a broadcast load and a store; the
  stores walk a run). One index register walks a run with one step, circular over the run's words, when the accesses'
  rows run in that order round the loop. Such a chain's circular range starts inside its block, so its base is
  set from the instance (`I = R; MODIFY(I, off + base); B = I`), not copied from the block's first chain. The
  exact times count per run one register per descent of the rows (row variables "at row q or earlier" per access;
  the last access back to the first counted too) and one more when there are two or more; the addressing then
  splits the run at its descents into chains each circular over its own words. Level accesses have no form to
  choose. So a state word (loaded and stored) needs no register of its own: the loads of the words walk one
  chain, the stores another. Broadcast runs (walked by the broadcast index register) were built and dropped: one
  register per DAG allows one descent only, so the broadcast loads had to keep the fixed order in their rows, and
  trk's call-guard description had no times at II 114 within the windows. Test:
  `tests/core.rs level_chains_walk_state_words` (the crowded record of REQ-TC-909, 2146x, II 25, with the chains
  and the second-load choices: emits, runs at the II, validates, replays; without the level chains the core gives
  up at that II). Measured on the crowded descriptions with the chains (2000 conflicts per run): 2146x 25/25/37
  instead of 32/32/38 on three of four, equal on the fourth; 2156x equal; the search took 1-4 s instead of 3-21 s
  on six of the eight, about equal on one and 66 s instead of 40 s on one. On trk's call-guard description (2146x,
  II 114) the exact times find no times within the windows (3000-5000 conflicts): each run takes a register per
  descent, so the plain loads and the stores have to keep the fixed order in their rows nearly everywhere, and the
  windows do not allow it. Next: a level access that may leave its run (ride as a hot object's access does), or
  the order taken from the seed times. Left for later: the order of the level objects chosen in the SAT problem (the order variables grow with
  the square of the objects), and a second load of a level object as another level (an offered load now takes its
  object off the levels).
- Swing times (2026-12-15, REQ-TC-911..914, REQ-TC-916, draft; ADR-TC-KSYN-SWING; `KSYN_SWING=1`, with
  `KSYN_CHAINS=1` for the chain-step addressing; `ims/swing`). Designed and built with Gemini 4 Neon. The exact
  times have no lifetime objective, and on trk's record descriptions their first model breaks 100+ register-row
  bounds in 11-16 minutes; iterative scheduling finds no times within 12 of the bound there (realk_call_comb_bcak,
  2146x: serial II 300 after 125 s). Measured on the five trk descriptions at the bound + 2: 23.5k-47.6k 0/1
  placement variables (49.5k-102k with the chain count) and 17k-36k liveness variables, so a time-indexed MILP or
  CP model is no smaller; stage shifts at fixed rows have no freedom on a guarded loop (the guard's edges fix
  every stage: 0 free nodes of 223-287); a min-live order fits four of the five in 7-12 registers where the
  breadth-first times keep 35-54 live. With the setting the core takes its times from `ims::swing` instead:
  - order and placement (REQ-TC-911): a portfolio of cone-local orders (load-grouped, backward, split-aware, SMS
    swing), each placed backward row by row next to its placed neighbours with the guard anchored as before, table
    accesses on PM first and off the record's rows, then bounded eviction; the placement with the lowest register
    score is taken, and its times are the cache record's (`Params::times`), so a replay places them again;
  - packing (REQ-TC-912): a multiply and an ALU op pack when every packed pair of the table keeps one role group
    per value (a two-colouring over the packed operands, not the static vote of `Ctx::pref`), and the commutative
    packed ops are oriented so the values spread over the four role groups; `Rows::orient` gives that orientation
    to the colouring;
  - registers (REQ-TC-913): an evaluator that splits the loads as `Ims::split_loads` will and counts the live
    values per row and role group as the colouring does; unpacking, partner swaps and row moves lower the rows
    over capacity before the colouring runs, and the placed times are kept across the core's repair rounds (only
    the new or displaced ops move);
  - addressing (REQ-TC-914): the layout and addressing of the placed times are built before colouring and, while
    an index register is short, a table access moves off a record's row, an access changes form, or an object
    leaves a level run; an addressing miss lowers the pairs limit without making every access alone;
  - second loads (REQ-TC-916): taken only while the buses have free slots (a table load on PM while the conflict
    cache has room), else the value is kept apart or the load-sharing gap shortened.
  Measured with `KSYN_SWING=1 KSYN_CHAINS=1 KSYN_CORE=2 KSYN_SPAN=40`, from the bound up, II (bound; time to the
  first validated schedule) on the 2146x / 2156x: trk_force_r_rec 91 (72; 91 s) / 102 (259 s); real_force_call 95
  (75; 85 s) / 105 (358 s); the clocking pass's forced call (fin2 real_force_call) 91 (73; 87 s) / 109 (326 s);
  realk_call_comb_bcak 116 (82; 323 s) / none to 122 (serial 384). The call and exit descriptions (real_exit_comb_bca,
  realk_call, and the clocking pass's real_call, real_exit and realk_call, bound 85) have no swing schedule within
  the span or 10 minutes and fall back to serial (309-384). Below a schedule the times exist from about 91 on
  realk_call_comb_bcak and colour from 97; the misses are a role-group wrap conflict at exactly 16 live values and
  the addressing. On the real call-guard description a file miss whose loads may be cut is spilled to a scratch
  block, which takes another index register. The bound is optimistic: 13-14 values are read by both packed
  multiplies and packed ALU ops, so the packs a consistent role assignment allows give a compute floor of 84 (bcak)
  and 88 (fin2 realk_call). Next: `R = R` copies (a copy on a row without memory access gives such a value a second
  register in the other group), second loads instead of spills for a file miss with cuttable loads, and breaking the
  wrap conflict at 16 live.
  With the setting off nothing changes (192 listings compared).
- Swing times, second round (2026-12-15, REQ-TC-917, REQ-TC-918, draft; REQ-TC-913, REQ-TC-914 extended; designed
  and built with Gemini 4 Neon under agent ksyn23's direction). A per-II loss table (first miss per II and round)
  on trk's descriptions showed three bands: from the bound to a few above the compute floor of the consistent
  packs the times are not found (`Times`: the backward placement packs 27-36 of the 50-55 pairs the floor
  assumes); above that, addressing misses with no register excess (trk_force_r_rec 2146x II 82-90); above that,
  register misses that ended in scratch spills and the colouring's arbitrary miss at exactly 16 live.
  - addressing repair (REQ-TC-914): an op leaves the table before its destination is planned (with every PM
    conflict-cache set full, a planned move found its own slot taken and nothing moved), and a main PM table
    access may move to DM; the register repair keeps the buses the addressing gave.
  - second loads on a full file (REQ-TC-917, `ims/swing/reload_fix`): a `Why::Full` cuts the loaded values live
    across the fullest rows with second loads that cost no index register (a record word the record's register
    already walks; a table object on PM while the conflict cache has room) before any scratch spill, which takes
    an index register of its own; a `Why::Again` prefers such loads too, and the colouring names the file's
    cuttable loads before keeping a computed value apart.
  - colouring cores (REQ-TC-918, `colorsat::diagnose`, `ims/swing/color_fix`): when no row holds more live values
    than registers and the colouring still fails, an assumption-based SAT solve over the live ranges and the role
    masks gives an unsatisfiable core and tells a cyclic overlap of live ranges (the core stays unsatisfiable
    without the role masks) from a role-group restriction; the miss names a second load or a value of the core,
    and the pre-colour repair unpacks, swaps or moves the core's ops, bounded by a conflict budget and four rounds.
  Measured (2146x, same settings, II (bound; time to the first validated schedule)): trk_force_r_rec 89 (72;
  227 s), was 91; real_force_call 94 (75; 227 s), was 95; fin2 real_force_call 91 (73; 215 s), unchanged; the
  clocking pass's call (fin2 real_call) gets its first swing schedule, 109 (85; 496 s), was serial 309, and needs
  the colouring cores for it (without them it keeps values apart round after round at 16/16). The time to the
  first schedule grew about 2.5 times (the cores' solves and the second-load choice run every round).
  realk_call_comb_bcak 110 (82), was 116, but only when the sweep starts near it (from 110: 15 s); from the bound
  the failing IIs take more than 10 minutes.
  - pair units (REQ-TC-911, `ims/swing/pair`): before placement the multiplies and ALU ops that the packing
    bound pairs are matched (same-stage first, the role groups kept consistent, no cycle through the pair's
    common row), and the times are built with each pair placed as one item (compute first, then stores and the
    guard, then the loads backward), unpacking at most two pairs when a recurrence or the guard leaves no common
    row; a candidate of the portfolio when the II is within 10 of the packing floor. In the iterative scheduler,
    under the setting only, a load with an empty window is evicted rather than pushing its readers' earliest
    times without end, and evictions prefer the cheapest row of a packed pair. Times are now found from 77 on
    trk_force_r_rec (were none below 80) and from 84 on the lazy-counter call (bound 80; none below 91), 2-10
    times faster per II, but they hold 42-49 live values and stop at `Again`: no validated II changes yet, and
    the sweep from the bound is slower (trk_force_r_rec 2146x: 89 after 348 s; fin2 real_call: 109 not within 10
    minutes, 140 s from 105). fin2 realk_call and real_exit, and the lazy-counter call and
  exit descriptions (bound 80 on both processors), still have none within the span. Tried and dropped: symmetry
  breaking of the register permutations inside a role group (faster solves, lost fin2 real_call II 109); placing
  the stores after the exit guard forward from the anchor (no change); a pack-first row placement (no II found
  lower, slower per II).
- Swing times, third round (2026-12-15, REQ-TC-970..973, draft; REQ-TC-914 extended; designed and built with Gemini 4
  Neon under agent ksyn24's direction). Measured first: in the packed times of the pair units 88% of the
  register-cycles were excess over the intra-iteration DAG bound (3.5-3.9 live per row against 29-31 in the
  schedule). Matching by height joined two cones in each pair (mean cone-rank distance 40-44), so side-branch state
  updates ran 40-68 cycles after their trunk readers and every record load and fork value stayed live across the
  loop; leaf ops went in at the earliest time and loads in bursts, 28-49 cycles before their first reader.
  - cone-local pair units (REQ-TC-970, `ims/swing/pair_match`, `pair`, `pair_live`): scarce ops matched first, then by
    cone rank with the nearest partner, slack kept (zero-slack pair chains pinned ops on the 2156x's two-cycle
    latencies), only as many pairs as the II needs; the units are placed in cone order (forward, backward or
    least-slack) with an incremental cyclic live count in the row choice, leaf ops next to their consumer, loads
    late against their first reader.
  - compaction without empty rows (REQ-TC-971, `ims/swing/pack_repair`): same-unit and whole-pair swaps, same-bus
    memory swaps, coupled moves of a load or store with its compute op, short-chain pulls and pushes; near the file,
    exact-score polishing and coupled unpacks.
  - pressure-aware addressing (REQ-TC-971, REQ-TC-914): the addressing moves pass a graduated register gate (+0, +4
    with no new file overflow, +12, +28, then any); the repairs after them roll back unless the addressing holds
    and the score improves (they re-ran the addressing loop unchecked: trk_force_r_rec 2156x II 90, 18/16 live
    became 30/16); with all 32 PM conflict-cache slots taken, a main table access of the target set moves to DM so a
    table load can leave a hot record row without a 16-cycle jump.
  - stage shifts of packed pairs and stage-locked chains, and load-wait tightening (REQ-TC-972).
  - sweep pruning (REQ-TC-973, `ims/swing/prune`): an II below the compute floor of the consistently packable pairs
    (exhaustive over up to 16 shared register units, second loads in the description counted) is skipped without a
    round, and an II whose register rounds stall is stopped (a heuristic). Known gap: the floor does not count the
    second loads a later round could add, so it is not yet a bound of the whole search.
  The first raw schedule at the pair-unit IIs drops from 42-44 to 26-28 live. Measured by Neon with
  `KSYN_SWING=1 KSYN_CHAINS=1 KSYN_CORE=2`, II (bound; time from the bound to the first validated schedule), each
  the same II as a start at it: 2146x the lazy-counter call 95 (80; 2 m 12 s), was none; trk_force_r_rec 88 (72;
  2 m 55 s), was 89 after 323 s; fin2 real_call 103 (85; 2 m 46 s), was none within 10 minutes (109 when started
  near it); 2156x the lazy-counter call 117 (80; about 6 minutes), trk_force_r_rec 103 (72; about 7 minutes), both
  were none within 10 minutes; fin2 real_call 2156x none to 128. The exit descriptions still have none: the values
  stored after the guard are computed before it (sinking and rematerialising them is REQ-TC-919, the fourth round below), as are
  `R = R` copies (REQ-TC-915). Still 13-18 above the bound on the 2146x: the near-file rounds end in role-group and
  wrap misses at 16-17 live, and the addressing of the tighter times.
  With the setting off nothing changes (192 listings compared).
- Fourth round (agent ksyn25 with Gemini 4 Neon, 2026-12-16; REQ-TC-977, REQ-TC-919, the floor of REQ-TC-973).
  *Shared chains* (REQ-TC-977): after the standard steps, addressing tries one window index register per laid block
  where every access fits its window, the broadcast words on one chain, and the hot accesses on the block's main
  chain; repair centres stage-shifted schedules, moves a hot table access to a solo DM row and swaps hot and main
  accesses on a full bus. *Exit form* (REQ-TC-919, `ims/swing/exit_fix`): pure work and unmodified loads read only
  after `guard exit` move after it (round `s0`); crossing unmodified loads are loaded again after the guard and
  cones of at most three operations rematerialised there (`pVAL[:STOPS]`) while the bounds stay within the II; a
  forward wave places the post-guard part, no same-stage pair crosses the guard, and a scratch spill of a crossing
  value is stored before the guard. Both are replayable spill rounds (`spill::text`). *Floor*: `sound_compute_floor`
  counts every shared unit that a later round could split within the free bus slots (second loads, scratch
  spills, exit remat cost none), so it is now a bound of the whole swing search; the stall stop (`SwingGate`)
  stays a heuristic. Cache policy 3. Measured from the bound (II; first validated):

  | description | adsp-2146x | adsp-2156x |
  |---|---|---|
  | trk call, record and table on DM (bound 100) | 107 (was serial 294) | 116 (was serial) |
  | trk call, table on either bus (bound 80) | 94 (was 96) | serial 375 (unchanged; 107 reaches 17/16 live) |
  | lazy-counter exit (bound 80) | 122 (was none) | 129 (was none) |
  | lazy-counter call | 95 (unchanged; 65 s more for 80-82) | not re-measured |
  | trk_force_r_rec (bound 72) | 87 (was 88) | not re-measured |

  The exit kernels are 27 and 12 above the call's: post-guard registers and addressing at 100-121. fin2 and the
  combined exit description are not measured yet.

### 5.6 State per instance and per call (REQ-TC-880..889)

Owner rule: a kernel's state is per instance or per call, never static, so a kernel is reentrant (an interrupt,
or the guard's routine, may call it again) and several instances may run interleaved.

- **Per call, in the frame** (REQ-TC-880, REQ-TC-881): the function reserves its frame below the stack pointer
  first (`MODIFY(I7, -N)`, so an interrupt pushes below it; the return's `RFRAME` frees it). Frame word `j` is
  `DM(-2-j, I6)`. Order: the data and DAG2 register saves (`DM(-2-j, I6)`), the DAG1 register saves
  (`PM(-2-j, I12)`, `I12 = I6` set before the reservation), the per-call context words (count, loop count, the
  guard's stream biases, saved `keepx` words), then the scratch blocks (spill slots, section 5.2): a chain over
  one is based from the frame's bottom (`I = I7; MODIFY(I, N - lo); B = I; L = len`). The routine reads a bias
  through `I6` too (a `CALL` keeps the kernel's frame pointer). Before: two 32-word save areas `_NAME_save` /
  `_NAME_savep`, these words in `_NAME_ctx`, and `_NAME_KSPILL` in `.data`.
- **Per instance** (REQ-TC-882): what is kept from call to call is in memory the caller passes, the
  function's first argument: `NAME(inst, streams..., count)` (`Kernel::inst`). Its DM part: word 0 the PM
  part's address (when there are PM blocks), the kept context words (iteration base, ring phases), the DM
  blocks (tables, records, fixed words, rings); its PM part: the PM blocks. Tables are instance words: the
  caller fills them once per instance (`NAME_setup(inst, pm, PARAM)`, 0 cycles per call; a prologue fill would
  cost a store per word per call); `NAME_clear(inst, pm)` zeroes the state and links the PM part. The
  kernel emits no data of its own (`tests/frame.rs` `no_engine_static_data`). The instance pointer is a
  per-call context word (frame). The entry bases a block's first chain from the instance (`I = R4;
  MODIFY(I, off); B = I`), the block's other chains copy its base (`B = B`); the setup steps run in waves
  (every chain's first step before any second one), so no index register is read just after it is written.
  Straight-line code outside the loop (the once statements, the `keepx` saves) reaches a block word
  through a chain over the block whose word is known there, else through instance registers loaded from
  the frame; after the loop (the `keepx` restores, the kept words) through instance registers loaded
  from the frame. Instance registers are only caller-saved ones (I4, I12, I13) or ones the function saves
  anyway. No DAG register is loaded through an index register of its own DAG (PGR 9-13): a DAG1 instance
  register comes from the frame through a DAG2 one (`I12 = DM(-k, I6); I4 = I12`), the PM part's register is
  of the other DAG when one is spare; with no register of the other DAG spare the word goes through a free
  data register (after the loop R0: `R0 = DM(-k, I6); I4 = R0`, the same +1 instruction), a ring phase's
  modify register too (`R0 = PM(k, I12); M12 = R0`), and straight-line code without one declines (REQ-TC-888).
  The kernel validator (crate::symx) and the routine's (crate::rexec) refuse such a load; the routine loads
  through a data register. The guard routine loads its instance registers at its entry from the kernel's frame (a `CALL`
  keeps `I6`; a register the kernel's chains use is saved by the routine) and bases a ring word on the
  instance. Its own words (tables, state) are instance words after the kernel's DM part, its register saves
  are per call below `I7` (REQ-TC-886, section 3.4).
- Tests (REQ-TC-884, `tests/instance.rs`, simulator, both CPUs): two instances called in turn give each
  its words alone; a call nested in the guard's routine (a hand routine that saves every register as an
  interrupt's handler would) leaves the outer call's words and gives the nested instance its words alone.
  With a compiled routine (REQ-TC-886): two instances in turn, the routine firing, give each its words (the
  routine's included) alone, and a call nested inside the compiled routine after its saves (`CALL` of that
  hand routine) leaves the outer call's words and gives the nested instance its words alone.
- The contract (`Kernel::contract`) names the instance (`inst DM(-k, I6) dm D pm P`: the frame word of
  its pointer, its parts' words), every context word (`ctx base inst K`, `frame N count DM(-k, I6)`,
  `ptr ... bias DM(-k, I6)`, `ptr ... phase inst K`) and places (`place OBJ dm inst K`: word K of the
  instance's part on that bus; `place OBJ dm frame N`); `Kernel::ctx_operand` / `ctx_frame` / `ctx_inst`
  give them to a producer.
- Cost: the timing evaluators run the emitted words, so the frame's setup (the reservation, `I12 = I6`, a frame
  chain's base) is in every call's cycles (`tests/frame.rs`, `cost_report`). The saves take one word per
  instruction: the frame is one memory block, where a DM and PM pair would conflict (the simulator's 2146x adds
  the cycle; the evaluators see no addresses), and two single moves cost what the pair and its conflict cost.

### 5.7 The fifth swing round, and selects of a value with itself (REQ-TC-1010..1014, 2026-12-16)

Agent ksyn26; the engine work designed and implemented with Gemini 4 Neon under the agent's direction (until both its
quota and the fallback's ran out), reviewed, completed and measured by the agent. Everything but REQ-TC-1014 is under
the swing times (`KSYN_SWING=1`, `SIR_CLOCK_SWING=1`); without them schedules, kernels and cache keys are unchanged
(192 listings, and the cache key keeps policy 3 off swing). Under swing the search policy is 4 (REQ-TC-975).

**Where the gap came from.** A loss table of trk's call description from its bound (adsp-2146x, bound 80, II 94),
the first miss per II and round: 80-86 *Times*, the pair packing: seven record values are read by a packed multiply
and two packed ALU operations, so without splitting them the consistent pairs stop at 60 of the 61-63 the II needs;
87-90 *Registers* from the tight packing (24-37 live), with the addressing repair undoing the register repair; 91-93
at 16-17 live, where a carried patch failed on an op kept apart from its partner and threw a 16/16 schedule away, and
the zero-cost second loads never escalated to the long table value `T2_5` (val 10). The hand-derived description of
the same loop (G1, section 8) is engine loss alone: the swing core gave 64 on the adsp-2146x but 91 on the adsp-2156x,
14 IIs lost to *Times* (a load's readers pushed until their window closed) and 22 to a bus count that put every
either-bus table access on PM, so no PM record reload ever fit.

**Mechanisms.**
- *Small excesses* (REQ-TC-1010, `ims/swing/reload_fix`, `core::Fix::swing_again`): a second load is ranked by the
  critical rows it frees (a read-to-read cut frees only the rows past the load's latency), paid second loads and one
  budgeted scratch spill are tried when the free ones stall, and the stall gate (`prune::SwingGate`, a heuristic)
  counts file and group excess and never stops an II whose excess still falls.
- *Bus slack and pairing* (REQ-TC-1011): the free bus slots count an either-bus table access on DM when that leaves
  PM for a PM-only reload (`BusSlack`, with the PM index registers budgeted); a *Times* miss splits shared
  multiply/ALU loads by second loads (`pick_times_splits`); the carried patch re-pairs a displaced op with a solo op
  of the other unit or swaps it with a packed partner before it rebuilds; an op moved to free a bus row goes to a row
  where it stays alone; a load evicted twice no longer pushes its readers' earliest times (`ims::delayed`,
  `delay_readers`, swing only); the pair floor of REQ-TC-973 takes connected components by a DP above 16 shared
  units (it was skipped there).
- *The exit form* (REQ-TC-1012): a scratch region that may use either bus goes to PM when DM already carries four
  regions' index registers (`rows::region_buses`, swing only); rematerialisation after the guard is capped at 1.5
  operations a value taken off the guard, a scratch spill otherwise.
- *Colouring* (REQ-TC-1013, `colorsat::assign_swing`): before the solve, a Hall check per modulo row (the values live
  in a row meet pairwise; more of them confined to a register set than it holds, over the union of the row's masks,
  each multifunction group and file half and each unit's own mask, is no colouring); then registers with the same
  membership in every unit's mask are interchangeable, so on the fullest row the units confined to one class take
  its registers in order and the others take them by value precedence. Both keep every verdict (300 random instances
  against the plain solve, `tests/swing.rs`), so the search finds what it found, sooner.
- *Selects of a value with itself* (REQ-TC-1014, not swing): `fsel.ne x x c d` is the NaN test (3.2).

**Measured** (`sharc-ksyn`, `KSYN_CORE=2 KSYN_SWING=1 KSYN_CHAINS=1`, validated; first validated II, before -> after):

| description | adsp-2146x | adsp-2156x |
|---|---|---|
| trk call, table on either bus (bound 80) | 94 -> 92 | serial 375 -> 107 |
| trk call, record and table on DM (bound 100) | 107 -> 108 | 116 -> 116 |
| lazy-counter exit (bound 80) | 122 -> 118 | 129 -> 128 |
| lazy-counter call | 95 -> 92 | - |
| trk_force_r_rec (bound 72) | 87 -> 83 | - |
| G1, the hand-derived trk description (bound 54; hand loop 64 / 70) | 64 -> 63 | 91 -> 75 (78 from 75 with the final code) |

Inside the compiler (clocking.md 4.29) the DM form is 108 on the adsp-2146x, one above before: an interim state of
the round gave 104 there, the final one does not; the misses at 107 reach 16 live values twice and then diverge. The
exit form is still 26 / 21 above the call form.

**Not monotone in the description.** fire3 found (clocking.md 4.28) that a call description whose `reads` list is
shorter (7 of 21 record objects, fewer residual order edges, more freedom) got II 100 where the longer one got 94.
The swing core is a constructive heuristic: its anchors, cone orders and pair matching are built from the edges, so
a removed edge changes the order in which every later choice is made, and a repair round that succeeded by luck on
one order can fail on another; the DM form's 107 -> 108 here is the same effect across engine versions. Nothing in
the search makes it monotone (a smaller II is not even monotone in the II itself). What would: a portfolio across
equivalent descriptions (run the more constrained description too and take the shorter), which costs a second
search; or, cheaper, a schedule of the constrained description is one of the freer one (every edge it keeps is
in the other), so the engine could replay the constrained form's times as a seed of the freer one's search. Not
built; the description maker keeps the union description, so the cache key and kernel are as before.

**Open.** The gap to the bound is now 12 (2146x) and 27 (2156x) on the call form; the misses there are the pair
packing below 87 and role-group and wrap colouring at 16 live above it. The cold search time is spent mostly on
failing IIs from the bound (2156x: 800 s to 107).

### 5.8 The cold search's time (REQ-TC-1060..1066, drafts, 2026-12-16)

Agent ctime1. The owner's budget for default-on clocking is two to three minutes of cold compile per clocked loop
(clocking.md 4.31). None of this changes a kernel: the engine's round log and trk's listings are identical to
main's on both CPUs, and with the clocking switch off the 192 listings of the identity check are too.

**Where the time went** (main d501e0ff, one thread, trk's call description, `trkp.sir -O2 -ffast-math`, empty kernel
cache; a sampling profile with `eu-stack` as perf is not open to users on the workstation). The search sweeps the II
from the bound (74) up and runs up to 40 repair rounds at each; the first II with a schedule wins.

| | adsp-2146x | adsp-2156x |
|---|---|---|
| cold compile, wall / user | 339 s / 337 s | 679 s / 675 s |
| the search | 303 s | 651 s |
| failing IIs, *Times* rounds (the pair packing) | 74-81, 268 s | 74-86, about 450 s |
| failing IIs, *Registers* rounds | 81-85, 33 s | 87-103, about 200 s |
| kernel II | 86 | 104 |

The rest of the compile, about 37 s, is the compiler (the clocking pass and its exact functions: 43 s warm with a
cached kernel, 20 s with clocking off). A *Times* round is 15-20 s: 70% in the pair matching
(`pair_match::match_units`, its SPFA relaxations reading `edge_lat_eff` and the shared model's stall table up to seven
times an edge), 20-35% in the pair placement (`PairSched::unit_cost`, `Rows::blockers`/`holders`,
`orient::pair_ok_dynamic`/`half_ops_consistent`). A *Registers* round goes to the addressing repair's evaluations
(`eval::evaluate`, which assembled a compute's stall profile on every call) and the same placement.

**Mechanisms.**
- *Facts computed once* (REQ-TC-1060, REQ-TC-1064). `Model` reads each hazard's clearing distance and the result and
  load latencies from the shared timing model once (a unit test compares every hazard on both CPUs). A pair matching
  computes each edge's weight at the II and each packable pair's static checks once (`pair_match::Fixed`; the
  schedule does not change while it runs). The pair portfolio's candidates that differ only in the placement mode
  share one matching (`pair::Matched`): the matching reads the fresh schedule at the anchor, the order and the slack
  mode, never the placement mode. `timing_plus::compute_profile` keeps its answers per thread: a profile is a
  function of the operation, the packing and the CPU. Each is the same function of the same inputs, so the same
  schedule; one thread, the *Times* rounds take a third to half the time and the *Registers* rounds about half.
- *The IIs on several threads* (REQ-TC-1061, `sweep.rs`). `SIR_CLOCK_JOBS` threads (4) take IIs in increasing order
  from a counter. A run depends on the description, the settings and its II alone (no state crosses IIs), so it is
  the run of the one-thread sweep. A run whose II is above one that settled (found a schedule, or was capped) stops
  before its next round; no II below the lowest settled one is ever skipped or stopped, so every II the one-thread
  sweep would run before its winner runs to its end, and the winner is the lowest II that settled: the one-thread
  kernel. Not in the cache key. `sweep_reads_what_one_at_a_time_finds` checks the reading against a sequential
  model for every budget and 1-8 threads; `tests/sweep.rs` the emission tests' descriptions on both CPUs.
- *An effort budget* (REQ-TC-1062, `effort.rs`). Wall time would make the kernel depend on the machine and its
  load, so the budget counts engine steps: placements, priced evictions, pair-matching relaxations, half-consistency
  checks and colourings, per thread (5-6 million a second on one core). Each run records the effort at the start
  of each round; the result is read in II order, and a round counts only while the effort of the IIs below and of
  the II's earlier rounds leaves room. So the kernel is the one a one-thread search that stops starting rounds at
  the budget would give, at any job count. When the budget is spent the search keeps what it found, else the serial
  schedule (the cost below). In the cache key (" effort N") when set. `SIR_CLOCK_EFFORT` is in millions of steps;
  its default 6000 is about twice trk's whole search on the adsp-2156x (2.9e9 steps), so trk does not reach it.
- *The log* (REQ-TC-1065): under `SIR_CLOCK_KSD_DIR` the engine logs `sweep LB..=HI: effort N [ii:effort/rounds
  ...]; budget spent at II x; spare S` (spare: the effort of the runs above the winner, thrown away).

Considered and not built: searching from the top II down (the serial-length cap, 232/297, is far above the kernels,
and the IIs just above a kernel are not cheaper to prove); a better lower bound (the misses below 81/87 are the
heuristic pair packing, not a resource bound: no bound proves them empty); carrying repair state across IIs (the
repair's choices are made at the II, and a kernel found from another II's state would not be the one-thread kernel).

**Measured** (`SIR_CLOCK_JOBS` 4 and `SIR_CLOCK_EFFORT` 6000; the workstation is shared, 4 cores and 8 threads with a
load of 3-6 from other work, so these are upper bounds, and user time grows with hyperthread contention):

| trk, cold | adsp-2146x | adsp-2156x |
|---|---|---|
| main, one thread: wall / user / search | 339 / 337 / 303 s | 679 / 675 / 651 s |
| this, one thread (`SIR_CLOCK_JOBS=1`, beside builds) | 223 / 221 / 173 s | 510 / 502 / 470 s |
| this, defaults (two runs) | 90-114 / 213-275 / 55-75 s | 132-161 / 443-546 / 106-134 s |
| kernel II, listing | 86, identical | 104, identical |
| search effort | 1.69e9 steps | 2.88e9 steps |
| with `SIR_CLOCK_MODES=1` (clocking.md 4.33), defaults | 165 / 400 s | 303 / 996 s |
| the quiet kernel's search (main: 144 s / 429 s) | 34 s, II 75, 0.79e9 steps | 113 s, II 90, 1.77e9 steps |

One thread gains 1.5x (adsp-2146x) and 1.3x (adsp-2156x), mostly in the *Times* rounds; the rest is the threads.
Each search is within its own budget (the effort is per search), so a second search per loop (one kernel per mode)
doubles neither the budget nor the bound on it. With modes the compile's own time outside the searches (about 70 s
on the adsp-2146x with two kernels) is a larger share than the searches.

**Open.** A search that fails every II spends the budget and then takes the serial schedule, about 140 s on trk's
adsp-2146x description, all in sir-smt's SAT colouring; trk never gets there, but a loop that does is above the time
budget. The non-search 37 s of the compile is the clocking pass's own. A smaller effort default would cap a loop's
search near the budget on this machine (about 5e9 steps in three minutes at four threads), at the price of kernels
that a longer search would find.

### 5.9 Planned second loads (REQ-TC-1110..1113, 2026-12-18)

Agents regp1, regp2. trk's kernel is limited by registers, not by operations: the resource bound is 74 on both
CPUs, but the search fails every II from 95 to 103 on the adsp-2156x and 85 on the adsp-2146x on registers (22-34
live values against 15). The repair after a `Why::Again` miss takes a few second loads (a table or record value read
again instead of held live) a round and patches the pilot's times; placing the ops afresh around the second loads is
what the patched rounds miss (a probe that placed every round afresh took the adsp-2146x at 85 from 34 / 15 live to
19 / 15).

With `SIR_CLOCK_REGP=1` (`KSYN_REGP` for the engine; `Params::regp`, tag `l`, in the cache key), the first
`Why::Again` miss of an II on a pilot at least 32 register-rows over the file takes every free second load (up to 16)
at once, and the next round places afresh without the carried times. A pilot nearer the file is patched as before
(planning it lost the adsp-2146x's 86). When the stall gate would stop, the II places afresh once more, at most 3
times. Off by default.

| trk, dumped description (run.sh settings) | adsp-2146x | adsp-2156x |
|---|---:|---:|
| main | 86 | 104 |
| `KSYN_REGP=1` | 86 | 102 |

Tried and dropped: counting live values per row in the backward cone wave and keeping ops that open more values than
they close out of a row the file would overflow; every cone candidate scored worse or failed to place.

**Level 2** (`SIR_CLOCK_REGP=2`, tag `l2`, drafts REQ-TC-1112..1113; agents regp3, regp4). Level 1's sweep runs
first, unchanged; the 2 IIs just below the II it found (if any) are then swept again on a
second trajectory, within an effort budget of their own (a whole sweep's for each II), so level 2 is never at a
higher II than level 1. On that
trajectory a `Why::Again` miss of a pilot at least 8 register-rows over the file is repaired by scoring: the repair's
sets of second loads (at most 1, 4 and 16) are each placed patched and afresh, addressing repaired as the next round
does it, and the set is taken whose addressing fits the index registers, then the least pre-colour excess (file,
then groups), then fewest second loads. The trajectory keeps its 4 states of least excess; when the stall gate fires
or an addressing miss follows away from them, it goes back to the least one with a repair left (at most 6 times),
where it takes a repair not taken there before: a scored set, the second load of one missed value alone, or a
scratch spill of a small excess.

| trk, dumped description (run.sh settings) | adsp-2146x | adsp-2156x |
|---|---:|---:|
| `KSYN_REGP=1` | 86 (1m36) | 102 (5m45) |
| `KSYN_REGP=2` | **85** (11m53) | **101** (14m12) |

Both level-2 kernels validate (`--emit`; 85.00 cycles per iteration on the adsp-2146x). The second sweeps took
84..85 and 100..101: 4.8e9 effort steps at the adsp-2146x's 85 (18 rounds), more than one sweep's budget of 6e9
leaves after 84, hence a budget per II. The time is the scoring: each scored round places up to 16 sets twice.
These placements run on the search's threads (`SIR_CLOCK_JOBS`, `KSYN_JOBS`) beside the II's own, and the effort they
spend is counted on the II's thread, so the kernel and where the budget stops are the same at any thread count
(agent regp5: the same sweeps, effort for effort). With 2 threads the run.sh times above fall to 7m34 / 10m11; in
the trk e2e (`sharc-bench`, 4 threads, the level-1 search cached) the bench run took 427 s / 537 s against 745 s /
668 s before, and 163 s / 132 s at level 0.

Scoring on every round of the first trajectory (agent regp3) lost the adsp-2156x's 102: the scored trajectory
differs from level 1's where level 1 hits. Without the index registers in the score and the best states, the
adsp-2146x at 85 ended on "out of index registers on Dm" after reaching 16 / 15 live; going back to the one best
state found no other repair there (a single missed value), so the trajectory keeps 4 states and also tries each
missed value alone and a scratch spill of a small excess, which takes the pilot to 0 over the file and schedules 85.

### 5.10 The II descent (REQ-TC-1200, draft, 2026-12-19)

Agent mve1. **What holds trk's quiet kernel above its bound, measured first** (`_ckcomputetrk_1q`, the description
`sharc-cc` dumps, run.sh settings: core 2, swing, chains, 3 stages, 40 attempts, effort 6e9, `KSYN_CLIMBLOG`). The
bound is 64 on both CPUs (55 multifunction multiplies, 61 multifunction ALU ops, 1 single-field op, 2 instructions
alone; buses 56 / 57, recurrence 29 / 53, critical path 30 / 55 cycles within 3 stages). The sweep finds 75 on the
adsp-2146x and 86 on the adsp-2156x (unpinned description):

| IIs | adsp-2146x | adsp-2156x |
|---|---|---|
| no times (the swing and iterative placements fail: windows empty, packed pairs refused, hazard rows) | 64-69 | 64-77 |
| times, registers short (fullest row against the file; role groups about twice over) | 70-74: 24-35 / 15 | 78-85: 20-32 / 16 |
| how those IIs end | second-load repairs stall or run out of DM index registers | second-load repairs stall |
| found | 75 (15 / 15 at once) | 86 |

- Not modulo variable expansion: a value lives at most II cycles (`ims` reach edges, 5.5). With that rule relaxed to
  2 II (a measurement build) the sweep misses the same IIs for the same reasons and the times at 70-74 hold as many
  values (32 / 15 at 70); on the adsp-2156x the first times come at 77 instead of 78, and no II below 86 colours.
  Expansion would let a value outlive II; trk's values are short of registers, not of II.
- Not the search's limits: 4 times the effort and attempts, 4 stages, or the seeded search below the core
  (`KSYN_CORE=1`) give 75. The exact times (`KSYN_EXACT=300000`, `KSYN_WARM=1`, no swing) find no times at 64-71
  in about 90 s an II.
- Not recurrences, buses or the critical path (their bounds are 53-57 and below).
- The placement at a tighter II: the times the sweep finds at 75 hold about 750 register-rows live (10 a row on
  average, 15 at the fullest), the fresh placements at 70-74 1000 to 1500 (the record words of each band read early
  and late, w198..w208, live 30-56 cycles; the shared coefficients T12, T14, T20 live 20-34). The second-load
  repairs take those back a few at a time and stall.

**Mechanism** (`descent`, `SIR_CLOCK_DESCENT=N`, `KSYN_DESCENT` for the engine, `Budget::descent`, ` descent N` in
the cache key only when on; off by default). With the swing times, once the core's sweep has a schedule at II `I`,
the IIs `I-1` down to `I-N` (not below the bound) run again, each seeded from it: its times are placed again at the
lower II (`retimed`) in their own order, the nodes that take whole instructions (the guard, transfers) first, each at
its old time scaled to the new II around a pivot, at the first row with room within one II and its window from the
placed nodes, on its old bus when it can; what is left goes to iterative modulo scheduling. Six seeds are tried
(from the latest node down, then from the earliest up; pivots the schedule's first time, its middle and its last),
the first that places every node with every edge kept is the carry (`Carry::seeded`) the II's first round patches
(the swing's carry patch, 5.5), with the hit's rewrites (second loads) and settings; the rounds after it repair as
the sweep's do (`core::seeded_rounds_at_ii`), within the search's effort per II. A schedule found becomes the best
and the descent goes on below it; it stops when none of the `N` IIs below the best has one. The seeded run is
sequential and counts effort, so the kernel is the same at any thread count; a cache record keeps the times
(`Params::times`) and replays like any swing record. The scored sweep of REQ-TC-1112 (level 2) runs after it.

A first form cut the schedule's emptiest row (or the row breaking fewest edges) and patched the rest: the patch could
not place the ops of the cut row, the guard's block or the PM accesses whose fetch-conflict sets moved, so it never
held; placing every node again in order is what keeps the found schedule's lifetimes.

| II, run.sh settings, `KSYN_DESCENT=2` | adsp-2146x | adsp-2156x |
|---|---:|---:|
| trk quiet kernel (`_ckcomputetrk_1q`), sweep -> descent | 75 -> **74** | 86 -> **85** (unpinned) |
| trk plan kernel (`_ckcomputetrk_1`), sweep -> descent | 86 -> 86 | 104 -> **101** |
| run time, quiet kernel (2 threads) | 46 s -> 50 s | 90 s -> 93 s |
| run time, plan kernel (2 threads, a loaded machine) | 2m47 -> 2m46 | 8m18 -> 9m39 |

On generated descriptions (`common::crowded` 1-12, `random` 7-18, `scattered` 1-8; both CPUs) the descent is never
above the sweep and lowers 17 of 64 (`random 7`: 12 -> 10 and 17 -> 14). Below the II it reaches, the seeds stop
placing: the nodes near the iteration's start meet their loop-carried predecessors (the stores of the iteration
before) and the iterative scheduling of the rest runs out of its budget.

Tests (`tests/descent.rs`): `descent_in_cache_key`, `descent_kernels_validate` (every emission-test description on
both CPUs validates with it, at an II no higher than without), `descent_lowers_the_ii`, `changed_descent_kernel_fails`;
`descent::tests::retimed_scales_the_times` (a schedule placed again at twice its II lands every node at twice its
time; dropping the scale fails it).

### 5.11 The cold search's time, again: the forms raced (REQ-TC-1270..1279, drafts, 2026-12-19)

Agent ctime2. The owner's goal is every clocked loop in under three minutes of cold compile, without a cycle lost;
trk's loop took about 5.3 minutes on the adsp-2156x (four searches: the plan and the quiet kernel, each pinned and
unpinned, 4.38) and 3.5 on the adsp-2146x. Every change here keeps the kernels: the same cache records and the same
kernel text for trk's descriptions on both CPUs and for the engine's test descriptions.

**The per-phase summary** (REQ-TC-1270, `phase.rs`). With `KSYN_PHASES=1` (off by default) each sweep prints, to
standard error, a line per II read: `phases <kernel> <cpu> <key> sweep ii N: effort E rounds R | <phase>
calls/seconds/effort ...`, a line for the spare runs and the total; the descent prints a line per seeded run. The
phases are the round, the placement (`place`, with `carry`, `wave`, `pair_place`, `evict` and `place_repair`
inside it), `pair_match`, `eval`, `addr_fix`, `color` with `sat` inside it (and the SAT conflicts), `judge` and
`repair`. Phases nest, so a phase's time includes the phases it calls. The counters are per thread and only read
for the summary; the calls and the effort do not depend on the machine, only the times do.

**Where the time goes** (`KSYN_PHASES=1`, one thread, the compiler's settings, trk's descriptions as `sharc-cc`
dumps them; a shared machine with a load of 6 to 11, so the wall times are upper bounds; the effort is the
machine's own):

| trk description | II | effort (1e9 steps) | wall, 1 thread |
|---|---:|---:|---:|
| adsp-2156x plan, pinned | 104 | 2.88 | 757 s |
| adsp-2156x plan, unpinned | 109 | 3.35 | 967 s |
| adsp-2156x quiet, pinned | 90 | 1.78 | 588 s |
| adsp-2156x quiet, unpinned | 86 | 1.58 | 332 s |
| adsp-2146x plan | 86 | 1.69 | 333 s |
| adsp-2146x quiet | 75 | 0.79 | 189 s |

The placement is 94% of a run (the quiet kernel, unpinned: `place` 387 of 410 s; inside it the pair-unit
candidates 194 s, of which the pair matching 42 s, the cone waves 135 s, the eviction fallbacks 52 s), the
addressing repair 20 s, the evaluator 7 s; the colouring, its SAT solves (7 solves, under a second) and the judges
are negligible, so neither bounding nor counting the SAT colouring's conflicts would change the time. Per II the
*Times* IIs just above the bound cost most (2156x quiet: 68-71 at 0.12-0.21e9 steps each, the IIs near the winner
0.03-0.05e9), so the IIs a race can leave out above a form's rival are few and cheap: the plan kernel's unpinned
IIs 104-109 are 0.09e9 of its 3.35e9, the quiet kernel's pinned IIs 87-90 0.14e9 of 1.78e9, together 2.4% of the
loop's 9.6e9 steps.

**The forms raced** (REQ-TC-1271..1273, `sweep::race`, `search::race_why`, `clockk::synth_forms`). A kernel with
its instance in data memory (no reserve in program memory) has up to two forms, its description and, with
`SIR_CLOCK_UNPIN=1`, its unpinned one; the compiler searched them one after the other, each on `SIR_CLOCK_JOBS`
threads, and kept the shorter (the description's on a tie). Now one race searches them: each form's sweep is a lane,
and the pool's threads take the next (II, form) in that order from the lanes still open, so both forms' IIs are in
flight together and a thread never idles while a form's slow II runs. When a lane's read in II order concludes with
a hit at II w (all its IIs below w read), the lanes after it are capped at w and those before it at w + 1 (a later
form wins only below, an earlier one also on a tie), and a lane's IIs at or above its cap are left out. With the
scored sweep (`KSYN_REGP=2`) the cap is that much higher (the sweep reads on past its hit, REQ-TC-1112); with the
descent (`SIR_CLOCK_DESCENT>0`) no lane is capped (it starts from the best schedule of each form). A form whose cap
cuts its read short, with no hit below, is *beaten*: whatever its search alone finds is at or above its rival's, so
it loses. Every other form gets the runs of its own search (each run depends only on its form, II and seed, 5.8),
read in its own budget the way its search alone reads them, and finishes as its search alone (the descent, the
scored sweep, the spill rounds, the fallbacks), so its schedule and cache record are its search alone's; the
finishes run one form a thread. The form kept and its kernel are therefore the ones of the searches one at a time.
A beaten form is recorded in the cache as `KEY above II` (never over a search's record of the key), and a warm race
takes it as the form's result, a found form's record as a cap from the start (REQ-TC-1272). The compiler's emission,
validation and instance check of a searched form may still fail; then the beaten forms are searched alone, as they
were before (REQ-TC-1273). A kernel with a reserve in program memory (trk's on both CPUs) cannot be capped: a form whose
program-memory kernel does not fit the reserve, or is no better than the serial schedule, goes on to its
data-memory form, whose II a cap would hide. Its forms are raced *whole* (REQ-TC-1278, `Prior::Whole`: no
cap), so the pool only packs the two searches (no thread idles at the end of the first while the second
waits), and each form's kernel goes through the program-memory rules (`parts_from`) as before. `sharc-ksyn --race FORM.ksd DESC.ksd` races a description with its other forms for measurement.

**The placement's hot checks, cheaper** (REQ-TC-1277, `mrt.rs`, `orient.rs`). The profile (`eu-stack` samples of
the quiet kernel's unpinned search, one thread) put half the time in `Rows::blockers` and `Rows::holders`, and 38%
in the packed-pair check `pair_ok_dynamic` under them (its scan of the packed rows and the two-colouring of a
half), with allocation (`malloc`/`free`) at 10% and `Mrt::at`'s two divisions at 11%. Three changes, none of which
changes a result or the effort counted: `Mrt::at` takes a time that is already a row without dividing, and the
scans of the packed rows walk the rows (`Mrt::rows`); the two-colouring of a half keeps its buffers per thread (no
allocation); and the check of a pair is kept per *generation* of the table (`Mrt::generation`, renewed by every
change and unique in the process): a pair checked again before the table changes gets the kept answer and counts
the kept effort (the check reads only the table and the fixed tables of the `Rows`, whose memo a new optMF
partition empties). On the adsp-2146x quiet description (one thread, side by side, same load) the user time went
from 139 s to 123 s with the first two and to 107 s with the third, with the same kernel, cache record and per-II
effort.

**The engine's hash in the cache key** (REQ-TC-1276, `build.rs`, `cache::ENGINE`). The key named the engine by the
crate's version, which no engine change raises: a warm cache replayed a record of an older engine, so a warm and a
cold compile could give different kernels. The key now carries an FNV-1a 64 hash, made at build time, of the sources
of `sharc-ksyn` and of every crate it links by path (its `[dependencies]`, followed: the machine model of
`sharc-isa`, `sir-smt` and the rest) and of the workspace's `Cargo.lock` (the SAT solver's version). Any change to
them misses the cache, even one that changes no kernel; that costs a cold search once. `SEARCH_POLICY` stays for
the records of a cache file kept across a deliberate policy change.

### 5.12 The cold search's time, a third time: the placement's checks kept and its relaxation in place (REQ-TC-1300..1303, drafts, 2026-12-19)

Agent ctime3. After 5.11 trk's loop was about 3.4 minutes of cold compile on the adsp-2156x (projected from the
owner's 5.3 minutes) and 2.3 on the adsp-2146x; the goal is under three on both. Every change here is a cheaper way
to the same answer: each check answers as before and counts the effort it counted before (5.8, REQ-TC-1062), so
every budget, cap, kernel and cache record stays what it was. Profiled with `eu-stack` samples of one-thread runs
of trk's descriptions (the quiet kernel unpinned and the plan kernel unpinned on the adsp-2156x): after 5.11 the
packed-pair check (`pair_ok_kept`) was about a quarter of the time, of which two thirds the two-colouring of a
half; the pair matching's relaxation `try_relax_add` 14-20%; the windows of the pair units (`op_window_eff`)
about 12%; the orientation's live rows, the heights at an II and the allocations most of the rest.

**The packed-pair check kept per packed set** (REQ-TC-1300, `ims/swing/packed.rs`). The check
(`pair_ok_dynamic`) reads of the table only its packed instructions (the rows with both a multiply and an ALU
op), and otherwise the `Rows`' fixed tables. The memo of 5.11 was kept per *generation* of the table, renewed by
every change; it is now kept per *packed set*, the packed pairs in row order: when the generation changes the
memo reads the packed pairs again and keeps its answers when they are the same (a load placed, an unpacked op
moved). It also keeps the operand units of the packed multiplies and ALU ops, a bit each, so the scan of the
rows for a shared unit (`scan_mrt_sharing`) becomes a look-up per operand. Each answer counts the effort the
check counts; in a build with debug assertions every answer, kept or not, is compared with the check itself,
answer and effort (`effort::untracked`), and the searches of trk's descriptions ran with the comparison on.

**A half's two-colouring kept per multiset** (REQ-TC-1303). The placement takes an op out and puts it back
many times, so the packed set goes back and forth between a few sets; a half's check (its packed ops and one op
added) misses the per-set memo three times in four. A half's check does not depend on the order of its ops when
its commutative ops all have one pair of role groups: the masks narrow by intersection, every op seeds a unit's
colour the same way (from the unit's final mask and the one pair of groups), and the flood two-colouring is
exact. So such a half's answer is kept per *multiset* of its ops (sorted) and the added op, in `HalfStates`,
shared by the clones of a `Rows` (they share its fixed tables, and the check does not read the `optMF`
partition); a half with commutative ops of different groups keeps the per-set memo. The table of multisets
starts again past 16384 multisets or a million answers (only time is lost).

**The pair matching's relaxation in place** (REQ-TC-1301, `ims/swing/pair_match.rs`). Each candidate pair
cloned the matching's bounds and allocated the SPFA's queue and counters twice. The relaxation now runs on the
bounds themselves, keeps each op's bounds before its first change (`Relax::old`) and puts them back when the
candidate fails; the queue and counters are kept per thread (a counter's pass number instead of clearing). The
steps are the same in the same order (so the same effort, one step per op taken from the queue); the slack test
reads the kept bounds of the changed ops (an op not changed keeps its slack). The edges are read from flat
arrays of `(head, weight)` per op made once per matching, in the order of `Ims::outs` and `Ims::ins`. The EDF
density test gathers each op's halves from a table made once per matching and sorts intervals as single
numbers that order as `(deadline, start)` did.

**Cheaper reads of fixed facts** (REQ-TC-1302). A pair unit's window (`PairSched::op_window_eff`) asked
`edge_lat_eff` of every edge in and out of the op, each time; the effective weights (`edge_lat_eff - dist ·
ii`) are read once per pair-unit scheduler, and one pass gives the window: the effective latency is never below
the latency, so the plain window's bound is never the tighter one. The heights at an II (`Ctx::heights_ii`) are
computed once per II and kept in the `Ctx`. The orientation's live rows per unit are sorted vectors instead of
B-tree sets, the last read time is a maximum instead of a sorted list, and the value units come from the `Rows`'
cached table.

**Measured** (trk's six descriptions, one thread each, the compiler's settings, main and branch side by side
on a shared machine of 4 cores and 8 threads with a load of 4 to 7 from other runs; user time, two rounds):

| description | main | branch | change |
|---|---:|---:|---:|
| adsp-2146x quiet | 108 / 102 s | 72 / 70 s | -34% / -31% |
| adsp-2146x plan | 176 / 163 s | 109 / 118 s | -38% / -27% |
| adsp-2156x quiet, unpinned | 182 / 181 s | 124 / 121 s | -32% / -33% |
| adsp-2156x quiet, pinned | 231 / 208 s | 176 / 179 s | -24% / -14% |
| adsp-2156x plan, pinned | 333 / 279 s | 236 / 237 s | -29% / -15% |
| adsp-2156x plan, unpinned | 443 / 360 s | 364 / 367 s | -18% / +2% |

The branch's times repeat within 1-8%, main's by up to 20% (it allocates and copies much more, so it suffers
more from its neighbours). The plan kernel's unpinned search gains least: a fifth of it is the pair matching's
relaxation itself (the SPFA's steps, which the effort counts and which stay). Every description gives the same
II, the same cache record apart from the key, the same per-II effort and the same kernel files. In the cold
compile of trk's bench (`SIR_CLOCK_JOBS` 4, back to back, load 3 to 7) the adsp-2156x loop's searches took
252 s (plan 178 s, quiet 74 s) against main's 375 s (249 s, 126 s), -33%; the adsp-2146x loop 59 s against
70 s. On the owner's quieter machine, where 5.11 projected 3.4 minutes for the adsp-2156x loop, a third less
is about 2.3 minutes.

**Not done.** Searching the plan kernel and the quiet kernel on one pool with a speculative quiet description:
the pool's packing gained 2-4% in 5.11 and the four threads are busy through most of each search, so the gain
is at the tails, against a speculation that crosses the clocking pipeline.

### 5.13 The cold search's time, a fourth time: the quiet kernel ahead and the colouring diagnosis kept (REQ-TC-1380..1382, drafts, 2026-12-20)

Agent ctime4. After 5.12 trk's loop on the adsp-2156x is four searches, one after the other in two races: the
plan kernel's pinned and unpinned forms (II 104 and 109), then the quiet kernel's (II 90 and 86), about 225 s cold
on a lightly loaded machine (plan 175 s, quiet 49 s). A sample of the race's processor use showed four threads
busy for most of the plan race and then one thread for its last 30 s (the unpinned form's II 103, 23 rounds one
after the other), with the quiet search waiting for the plan kernel's binding. Every change here leaves every
kernel, cache record and per-II effort as it was.

**The colouring diagnosis kept** (REQ-TC-1381, `colorsat.rs` `diagnose`). The repair rounds of an II ask the SAT
diagnosis of a register colouring again and again with the same lives: on trk's unpinned plan description 508 asks
of 126 different ones, at II 103 469 of 118. The answer is a function of the units, each unit's life rows and
register mask, the register set and the conflict budget (the solver is deterministic), so a thread keeps its
answers by exactly these and gives them again; an answer the wall-clock safety cap stopped is never kept. The
diagnosis counts no search effort, so the budget reads the same. A build with debug assertions solves again and
compares. At II 103 a round takes 15 s instead of 31 s.

**Searches in the background** (REQ-TC-1380, `idle.rs`, `sweep.rs`). A search handed to `idle::when_idle` starts
when a thread of a foreground pool finds no II left to take; it runs under `idle::in_background`, whose pools take
an II only while the foreground's threads still taking IIs and the background's running ones are fewer than the job
count, so the processor sees no more threads of search than `SIR_CLOCK_JOBS`. A stop flag, read before each II and
between an II's rounds, ends it. The per-II runs are pure (5.8), so a search in the background gives the result it
gives alone, at any thread count (`tests/idle.rs`).

**The quiet kernel searched ahead** (REQ-TC-1382, `sir::clock` `prefetch_quiet`, sharc-cc `clockk_spec.rs`). The
quiet kernel's description does not depend on the plan kernel's binding: sir describes it before the plan kernel's
search (`describe_kernel`, factored out of `bind_kernel`) and hands the request to the driver's prefetch
(`set_kernel_prefetch`). sharc-cc works out the search the request will start (its forms, raced whole or not, their
cache keys and priors, as `kernel_of` and `schedule_raced` do) and hands it to `when_idle`: it fills the plan race's
tail. When the real request comes, a search ahead with the same descriptions, mode, keys and priors gives its
result (waited for when it runs) and the request goes on as if it had searched; one that differs, or one that has
not started, searches as before (a not-started search never starts). The search ahead is stopped when the loop's
binding ends. Not under the cost decision's deferring, nor when every form is known (the second compile of a
process). `SIR_CLOCK_AHEAD=0` turns it off; `SIR_CLOCK_KSD_DIR` logs whether it was taken.

**Measured**: 5.14's table, whose "before" columns are this section's tip (ctime4).

**Not done.** The rest of the time is the constant factor of the placement and the pair matching (the SPFA steps,
which the effort counts), the address repair's trial evaluations (42% of which repeat, but an evaluation reads the
whole schedule), and allocation (10-15%). More threads than four gain 12-16% on a machine with two threads per core;
the default stays 4.

### 5.14 The compile's time around the search: functions, orders, compiles and finishes side by side, the search started early (REQ-TC-1390..1394, drafts, 2026-12-21)

Agent ctime5. After 5.13 a cold compile of trk's loop module (`sharc-cc -c -O2 -ffast-math`, the profile beside
it) takes 390 s on the adsp-2156x and 360 s on the adsp-2146x on a loaded machine, a warm one (every kernel in
the cache) 194 s and 314 s. Sampling the main thread splits it: on the 2156x the search 250 s, the compiles of
the cost decision (4.35 in clocking.md: the stand-ins', the plain one and the searched one) 41, 17 and 75 s, the
sir passes 7 s; on the 2146x the search 67 s and the three compiles 100, 38 and 146 s. Each compile runs the
machine-level compiler over the module's functions one after the other on one thread, and the largest,
`_computetrk`, takes 49 s of the searched compile on its own: two compiles in turn (the pressure order and its
replay, `compile_press_choice`), each in both register orders when the orders are close
(`compile_both_orders`). Every change here gives the same assembly, the same noted choices and the same kernels
as one thread; the threads are those of `SIR_CLOCK_JOBS`, shared with the search.

**Functions side by side** (REQ-TC-1390, sharc-cc `par.rs`, `compile_apart`). A function's compile reads the
module and its own sir and writes only its machine function and the constant pools it adds; the module's
function order puts them together. `par::map` hands the functions out largest first to as many threads as
`SIR_CLOCK_JOBS` and the search leave (`idle::try_place`, `idle::working`: the background search counts the
compile's threads as foreground), and gives the results back in the module's order. A thread starts with a copy
of the caller's settings (the scope cells of sharc-cc and sir, `par::Settings`); its counters (refusals, skipped
blocks, peephole proofs, rematerializations) are added to the caller's in function order. Not with machine-IR
passes or observers, or with a module-wide allocation (IPRA); `SHARC_CC_PAR_FUNCS=0` turns it off.

**The two register orders side by side** (REQ-TC-1392, `orders.rs`). When the probe at the first allocation
finds the orders close, the second order starts on a thread of its own (once a place is free) with the SIMD
trials decided by then, while the first goes on. The first order's later work can change only what the second
reads in two ways: a SIMD trial decided later (the trial decisions are kept per function and reused, `slptrial`
DECIDED) and the stream variant hint (set by the first stream search). The second waits for the hint, and logs
each trial it decides itself; after the first ends, when the first decided one of those trials otherwise the
second is compiled again in turn, else its logged trials, noted choices, hint, pressure note and counters are
taken in the order they would have come. On trk every second order was taken. Functions below 400 sir
instructions, a search seed, machine-IR passes or `SHARC_CC_PAR_ORDERS=0`: in turn, as before.

**The stand-ins' compile and the plain one side by side** (REQ-TC-1393, `par::beside`, clockgain.rs `gated`).
The two read only the source; the plain one runs on a second thread with the caller's settings.

**A variant choice's finishes side by side** (REQ-TC-1394, `par::trials`). rotary's loop function takes 80 s
on one thread in one order (its probe finds the orders clearly apart), most of it finishing candidates: the
close rotations of REQ-TC-1332 each finished to choose, and `finish_function`'s orders without slot filling or
index windows. Each finish is a function of its candidate and the settings; they run on the free places for a
function of 400 instructions and more, and the costs are read in the candidates' order as before (the first
observer finding, the tie-breaks). With machine-IR passes, observers or a search seed each finish runs when it is
asked for, as before. `SHARC_CC_PAR_TRIALS=0` turns it off. The two finished sizes of the multiplier/ALU pair
choice side by side gave nothing measurable (the current code's size is mostly a memo hit) and were left out.

**The search started early** (REQ-TC-1391, clockk.rs `deferred`, `clockk_spec::early`). The cost decision's
first compile records each kernel request without searching; the search for it (the same forms, keys and priors
5.13 works out) now starts on a thread there and then, beside the compiles of the decision, instead of after
them. The searched compile's request takes it as 5.13's requests do (same descriptions, mode, keys and priors;
waited for when it runs). A search the decision refuses is stopped at the end of the compile (with_early). The
search ahead of 5.13 stays, but not for a search already listed (the early one). An early search runs in the
background (5.13), behind the compiles' threads; so that the plan kernel's search does not share the threads
with the quiet one while the compile waits for it, the search a request waits for goes first
(`idle::urgent`: another background search takes no place while one of its threads waits for one). Without
that, and with the quiet search listed twice, the first measurement of the early search was 714 s against
ctime4's 628 s. `SIR_CLOCK_EARLY=0` turns it off.

**Measured** (wall seconds of `sharc-cc -c -O2 -ffast-math -mcpu=CPU trkp.sir` with the profile beside it,
and of rotary's module; `SIR_CLOCK_JOBS` at its default 4; ctime4's tip against this branch, run back to back on
a machine of 8 threads shared with other jobs at a load of 11-14, about 1.5 to 2 times an idle machine's times;
the objects equal; cold: an empty search cache, warm: the cache the cold run left):

| compile | 2156x before | 2156x after | 2146x before | 2146x after |
|---|---|---|---|---|
| trk cold | 578 | 461 | 402 | 261 |
| trk warm | 244 | 134 | 334 | 218 |
| rotary | 101 | 71 | 84 | 74 |

On the 2146x the search (68 s) is now hidden behind the decision's compiles; on the 2156x the plan kernel's race is
still the cold compile's longest part (303 s waited for at this load). With 8 threads instead of 4 a warm trk
compile took 150 s against 146 s on the 2156x and 238 s against 275 s on the 2146x; the default stays 4.

**Not done.** The search itself (about 140-250 s cold on the 2156x) is the larger part of a cold compile and is
untouched here; 60 s for a cold compile of trk needs a faster search. In a warm compile the searched compile's
`_computetrk` is the longest chain left: the pressure order's compile and its replay are in turn (the replay
needs the first's choices), and within an order the variant chain's steps each read the step before. A pure
memo shared by the three compiles of the decision (the same sir functions compiled three times, the loop's own
function differing) is the next candidate.

## 6. Validation and fallback

Every kernel the engine returns has passed, in the engine:

1. **Encode and rule check**: the emitted text assembles with `sharc-as` (so every multifunction obeys the register
   groups and every instruction form exists) and the assembler's loop and hazard rules (`sharc_as::loops`,
   `hazards`) report nothing (e.g. no call in the last instructions of a loop).
2. **Symbolic lane-aware check** (`validate`, `symx`, `symref`, slp_tv style): the kernel is linked with a stub
   guard routine and its decoded words run per processing element on terms (`symx`: pair accesses, broadcast
   loads, `S` register exchange, post-modify and circular buffers, the hardware loop, SISD stretches), registers
   and memory holding hash-consed terms of uninterpreted operations (commutative operands sorted, integer
   operations on concrete operands computed). The description runs on the same initial memory (`symref`; table
   entries labelled `OBJ.x` / `OBJ.y` in every copy). For counts D+peel+1, D+peel+2 and D+peel+4 (prologue
   passes, steady state, peeled last iteration, epilogue passes; `Kernel::min_count` is the first) the check compares every word either side wrote (scratch aside), the
   guard's condition and kept values in each iteration and lane, the contract's pointers and biases at each call,
   the context block's iteration base and ring phases after the call, and the caller's registers (docs/abi.md).
   This subsumes a register allocation check for the kernel: every register read is shown to hold the value the
   description reads.
3. **Timing**: the evaluator's cycles are computed from the emitted words.

`sharc-ksyn --emit` writes a kernel only after it validates and declines it otherwise; the search keeps only
schedules the emitter can address.

In sharc-cc (S2) the kernel then also passes `racheck` (as an allocation of the kernel's own values) and the MIR
layout TV. Any failure, an unsupported construct, or an engine cycle count not below the conventional compile's
estimate, keeps today's code for that loop: the engine can decline but cannot make a loop slower under the model.

## 7. Lessons applied from S0

- The S0 Python generators deadlocked on registers above ~55 ops per pass because values were allocated before
  their consumers were placed and nothing could free a register. KSYN treats register shortage as a search event
  (remat, spill, move), not a failure, and keeps each class's pressure in the priority function.
- Per-instance state in one memory block costs DM+PM same-block stalls: KSYN places the DM-side and PM-side words
  of a kernel in different blocks and checks every type-1 pair against the placement.
- The event slice as compiled C cost ~354 cycles per no-event call: routines are compiled by KSYN with the guard's
  register contract (only clobbered preserved registers are saved) and the no-event path laid out first.
- On SHARC+ a single-sample list schedule is ~10 % worse than a rotated/modulo one: KSYN is modulo-native.

## 8. Gates (S1)

| gate | target |
|---|---|
| G1 | the hand trk loop from its description: <= 64 (2146x) / <= 70 (2156x) instructions per sample, out hash 5e6318e4 (short) and 33cb0aaf (long) |
| G2 | a 90-op rotary pass (hand L2 size) without deadlock, within 5 % of the hand pass cycles |
| G3 | trk's rare/event routine compiled by KSYN, within 2x of the hand's no-event path (~30 cycles) |

Status (2026-12-12). G1 passed: the engine's trk schedules at II 64 (adsp-2146x) and II 70 (adsp-2156x) give
out hashes 5e6318e4 (short) and 33cb0aaf (long) on both CPUs; `_trk_kern` 73.6 / 80.5 cycles per sample against
the hand's 73.9 / 81.4. The schedules are reproducible from the description, CPU, seed and budget
(`KSYN_FIX=pre=0,single=1,rotation=6`, seeds 42 / 101, climb 20000 / 150000). Emission (layout, addressing,
rotation prologue) still runs through an external prototype emitter (outside this repository, on the
clean-room generator), which needs one load per value (`single`) and rotation 6.

G1 from Rust (2026-12-12): the in-crate emitter, evaluator, validation and cache replace the glue. The same
searches give II 64 / 70; `sharc-ksyn --emit` validates the kernels (evaluator 64.00 / 70.00 cycles per
iteration) and the harness gives out hashes 5e6318e4 (short) and 33cb0aaf (long) on both CPUs, `_trk_loop`
74.3-74.6 / 81.3-81.5 cycles per sample (hand 73.9 / 81.4; the loop now includes the guard's call and the
pointer contract). The rare routine is still the hand's, bound to the kernel's contract by an external test harness
(G3).

G2 (2026-12-13). The rotary L2 pass (clean-room `build_L2`: both stages of one sample, 91 compute ops, 21 table
constants, 9 broadcast record loads, 16 record stores) schedules without
deadlock at II 72 (adsp-2146x, 24k attempts, 27 s) and II 84 (adsp-2156x, 51k attempts, 53 s) and validates;
evaluator 2478 / 2869 cycles per 32-sample call, 77.4 / 89.7 cycles per sample against the hand pass's 83.8 / 87.8
(-7.6 % / +2.1 %). It needed offset addressing (above): with post-modify chains only, the 50+ accesses ran out of
modify and index registers at any II. The hand's stage A -> B scratch stream (`rk_g`) is a register value here.

G3 (2026-12-13). trk's rare routine (127 blocks, transcribed from the clean-room generator's semantics) is compiled by KSYN (822 / 832 instructions on adsp-2146x / adsp-2156x) and replaces
the hand routine in the external harness. Every block validates (`rvalidate`,
`rexec`, `rsem`: per-block symbolic run of the linked words against the description from the allocation's
invariant, six ring phases, division as a term, the ABI call sequence and the kernel's registers checked). Out
hashes 5e6318e4 (short), 33cb0aaf (long) and 008d70a0 (held tone) on both CPUs. `_trk_rare` cycles per sample
(hand in brackets): short (no-event path) 7.4 (7.4) / 9.5 (9.4), long 14.2 (13.4) / 13.9 (13.8), held tone
63.4 (56.9) / 57.1 (56.4); at most 1.11x the hand's.

## 9. Requirements and decision (drafts, `model/`)

- ADR-TC-KSYN (proposed): one kernel synthesis engine in a separate crate, description contract, exact model from
  `sharc_isa::machine`, deterministic budgeted search with a content-hash cache, in-engine validation plus sharc-cc
  racheck/TV, fallback to today's path.
- REQ-TC-780: kernel description contract (parse, check, refuse unsupported constructs with a reason).
- REQ-TC-781: integrated modulo scheduling with register allocation and multifunction packing; register shortage
  resolved by remat/spill/move.
- REQ-TC-782: deterministic budgeted search and content-hash cache.
- REQ-TC-783: exact timing evaluation from the shared machine model; differential test against the simulator.
- REQ-TC-784: validation of every emitted kernel (encode, loop rules, symbolic lane-aware check), fallback.
- REQ-TC-785: routines (blocks, branches, calls) with a caller register contract.
- REQ-TC-822: guards on fixed-point ALU results (`iadd isub iand imin imax`), conditions `le lt eq ne`.
- REQ-TC-821: lane stores (section 3.2): one lane's word of a SIMD kernel, the other word unchanged.
- REQ-TC-841: multi-stage emission (section 5.1): iterations longer than II run over prologue, loop and
  epilogue passes; chains moved where skipped stages break their walk; exit guards at every site.
- REQ-TC-850: scatters (`store R@K idx i span N v`, section 3.2) to still streams and rings; gathers and
  scatters of a ring count from its base.
- REQ-TC-820: exit guards (section 3.6): leave the loop before any store of the fired iteration, the routine runs
  it, re-entry through the prologue with the iterations left; validated with fire courses, always-fire cost.

## 10. Open points

- The modulo schedule needs no rotating registers: lifetimes over II are split by moves or spills; unrolling by 2
  (modulo variable expansion) is a later search move. Measured on trk's quiet kernel (5.10) it would not lower the
  II: its values are short of registers, not of II.
- Register-carried recurrences (a value kept in a register across iterations) are part of the contract
  (`carry v = init OBJ next w`) but the first version routes recurrences through records.
- SHARC+ WCET: sharc-wcet analyses the 2146x only (`sharc_wcet::machine`); its branch cost already takes the
  predictor's worst case, the not-taken mispredict (11) is charged once SHARC+ analysis exists.
