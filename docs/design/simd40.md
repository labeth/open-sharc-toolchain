# The second processing element for 40-bit loops

What the two processing elements can do for loops of 40-bit floats (`-fdouble=40`, `__f40`),
what they cannot, and what was built (REQ-TC-1590 to 1596, ADR-TC-SIMD40;
`crates/sharc-cc/src/simd/mixed.rs`). The measurements are in docs/perf.md, "40-bit loops in
both processing elements".

## The hardware

| Fact | Source |
|---|---|
| A data-register access of a 40-bit word (a block with IMDW set) makes only the explicit access in SIMD mode; the register may be one of PEy (`Sx = DM(..)`). | PGR 7-44, figure 7-18; PRM 7-29 |
| The long word of the default form goes through PX, of which there is one; a long-word access is the same in SISD and SIMD mode. | PGR 7-48 |
| `Rx = PX` in SIMD mode writes Rx and Sx (PX has no complement); `PX = Rx` reads Rx only. | PGR tables 4-43, 4-44 |
| `Rx <-> Sy` exchanges all 40 bits and is the same in both modes; it shares an instruction with a computation (type 5). | PGR 2-7, 9-22 |
| A dual move (type 1, DM and PM in one instruction) names data registers of PEx only; an S register is a universal register (types 3, 5, 15). | PGR 9-4, 9-10 |
| A broadcast load (I1 with BDCST1, I9 with BDCST9) writes the same 40-bit word to Rx and Sx. | PGR 6-24, figures 7-26, 7-27 |
| The computations of both elements round to 40 bits with RND32 clear; MODE1 is shared. | PGR 3-37 |
| The halves `PX1 = DM(a)`, `PX2 = DM(a + 1)` are complements of each other: in SIMD mode a move of one also moves the other at the next address. | PGR 2-13, table 4-41 |
| On SHARC+ a floating-point ALU or multiplier result takes two cycles to the next computation. | PRM table 4-36 |

So the memory bandwidth of 40-bit data is one value per bus per instruction in either mode,
and no code changes that. What SIMD mode adds is a second computation per instruction.

## Survey

- **Superword-level parallelism** (Larsen and Amarasinghe, PLDI 2000) packs isomorphic
  statements; `crate::slp` and `crate::simd` are this for 32-bit data, where one access moves
  both lanes.
- **Memory address congruence** (Larsen, Witchel and Amarasinghe, PACT 2002): a vector
  memory operation needs the alignment of its address known; where it is not, the operands
  are assembled from scalar accesses. Our case is the limit of that: no vector access exists
  at all for the type, so every lane is assembled.
- **Selective vectorisation** (Larsen, Rabbah and Amarasinghe, "Exploiting vector parallelism
  in software pipelined loops", MICRO 2005) is the model used here. A loop is unrolled by the
  vector length; each operation is then assigned to the scalar or the vector resources so
  that the *resource-constrained minimum initiation interval* of the modulo schedule is
  least, counting the transfers between the two sides as operations. Vectorising everything
  is not the optimum when the vector side has no memory port: the paper's result is that the
  split is decided by the schedule, not by what can be vectorised. Here the split is fixed by
  the hardware (memory moves scalar, computations vector) and the choice left is between
  the plain kernel, the paired one and the unrolled one, by the kernel each gets.
- **Partial vectorisation in production compilers** (LLVM's loop vectoriser scalarises
  accesses it cannot widen and charges `VF * (scalar cost + insert/extract)`; GCC's
  `vect_construct` / `vec_to_scalar` costs): the same accounting, with a cost table in place
  of a schedule. We have the schedule, so we ask it.
- **Modulo variable expansion** (Lam, PLDI 1988) and **accumulator expansion / partial-sum
  splitting** (Kuck's tree-height reduction; Rau, "Iterative modulo scheduling", 1994, for
  the recurrence bound `RecMII = latency / distance`): a reduction `s = s + t` with an
  addition of latency L bounds the kernel at L cycles an iteration. Unrolling by k with k
  partial sums gives L / k. It needs the additions to be reassociable (`-ffast-math`): the
  sum's rounding changes.

## The bound

Per iteration: `c` computation instructions (one ALU and one multiplier operation may
share one where the operand registers allow, so `c` lies between the larger of the two
counts and their sum), `L` values loaded, `S` stored, and a recurrence bound `r` (0 without a
reduction; 1 on the ADSP-2146x, 2 on the ADSP-2156x for a float sum).

| | instructions that hold a memory move or a transfer, per value | 
|---|---|
| native, SISD | 1 (two values in one instruction when one is in DM and one in PM) |
| native, PEy's lane | load: 2 (`Rt = DM(..)`; `Rt <-> Sx`), store: 2 (`Rx <-> Sx`; `DM(..) = Rx`) |
| default form, SISD | 2 (`PX = DM(..) (LW)`; `Rx = PX`) |
| default form, PEy's lane | 3 (the same two, and the exchange) |

Every such instruction can also hold a computation. The plain kernel is at least
`max(c, m, r)` with `m` the move instructions of one iteration; the paired kernel (two
iterations) is at least `max(c, m + m', r)` with `m'` those of PEy's lane; the unrolled one
`max(2 c, 2 m, r)` with a partial sum for the second copy. Pairing gains when
`max(c, m + m') < 2 max(c, m, r)`: for one value loaded and one stored that is `c >= 4`
(native: 2 + 4 = 6 moves a pass) and `c >= 6` (default form: 4 + 6 = 10 moves a pass).

Cycles an element on the simulator, before this change and with it, ADSP-2146x / ADSP-2156x;
the bounds are instructions an element with the smallest `c` (every multiplication sharing
its instruction with an addition), so a plain loop above its bound is one whose operations
did not pair. Kernels and budgets: `crates/sharc-cc/tests/simd40_sim.rs`.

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

With `-ffast-math` (the rows that differ):

| Loop | c | L, S | native: bound SISD, paired | native before | native now | default: bound SISD, paired | default before | default now |
|---|---|---|---|---|---|---|---|---|
| sum of v v + v (x in DM, h in PM) | 2 to 4 | 2, 0 | 2, 2 (two sums) | 3 / 5 | 2 / 3.5 | 4, 5 | 4 / 5 | 4 / 4 |
| dot product (x in DM, h in PM) | 1 to 2 | 2, 0 | 1 / 2, 1 (two sums) | 1 / 2 | 1 / 1 | 4, 5 | 4 / 4 | 4 / 4 |

The loops of `crates/sharc-cc/tests/mem40_cycles.rs` (docs/perf.md, "40-bit memory"),
unchanged but for the cascade in the default form, with the bound that says so (instructions an element, plain against lanes; for
the cascade and the FIR the measured cycles):

| Loop | c | L, S | native: plain, lanes | default form: plain, lanes | why no gain |
|---|---|---|---|---|---|
| copy | 0 | 1, 1 | 2, 3 | 4, 5 | only moves |
| a x + y | 1 to 2 | 2, 1 | 2, 2.5 | 6, 7.5 | moves |
| dot product | 1 to 2 | 2, 0 | 1 (2 on ADSP-2156x), 2 | 4, 5 | moves; on the ADSP-2156x the recurrence, which two partial sums halve with `-ffast-math` only |
| `double` times `float` | 2 | 2, 1 | 3, not built | 5, not built | a 32-bit access beside the 40-bit ones |
| `double` in a structure | | | no native form | 3, not built | a 32-bit member read beside it |
| biquad cascade | | | 12 (17), none | 20 (21), none | each section reads the result of the one before: no two iterations are independent. Unrolled, the default form is 19 on both processors (two instructions less a pass) |
| FIR, 16 taps | 1 to 2 a tap | 2, 0 a tap | 1.4 (1.6 on ADSP-2156x) a tap measured, 2 | 4.8 measured, 5 | moves; the taps are not at their recurrence |
| a value live across a call | | | | | a call: no straight-line body |
| dot product, unknown pointers | 1 to 2 | 2, 0 | | 6 (halves), none | the halves of PX pair in no SIMD form |

The polynomial of the first table is also a row of `mem40_cycles.rs` (its three memory
forms).

Not gaining, and why:

- **Loops as long as their memory moves** (copy, a x + y, `double` times `float`, the dot
  product and the FIR on the ADSP-2146x, the biquad section): the paired kernel holds the
  moves of two iterations plus PEy's exchanges, more than twice the plain kernel. The
  planner finds that and leaves them alone. Nothing changes this short of a second PX or a
  SIMD access of 40-bit blocks, which the processors do not have.
- **The default form through the halves of PX** (an address that may be in external
  memory): the two moves of the halves are complements of each other, so the SISD sequence
  is wrong in SIMD mode. Such a loop is unrolled at most, which gains where the plain loop
  has stalls or idle slots that a second copy fills (the polynomial through unknown
  pointers on the ADSP-2156x).
- **Loops with a value carried from one iteration to the next** (the biquad cascade, the
  per-sample stereo biquad): no two iterations are independent. Two channels with shared
  coefficients are lanes of one iteration: "Two results in one iteration" below.

## What was built

One mechanism, in the place where iterations were paired before (`crate::simd`): a body with
a 40-bit access is built in two more forms, each on a scratch copy of the function, and the
modulo scheduler plans the kernel of each (`sched::planned_len`, the search `sched::pipeline`
makes). The shortest per iteration is kept if it beats the plain kernel by more than its
set-up.

- **Lanes.** Computations and register moves as they are (both elements). A 40-bit access
  for PEx as it is; for PEy the same access one step further into the PEx half of a
  temporary and an exchange into the lane, or an exchange and a store. A move through PX
  for PEx as it is, and for PEy after the last reader of that value. Pointers step once a
  pass by twice their step, as offsets the scheduler's post-modify chains fold into the
  accesses. Loop invariants are copied to PEy before the region, a reduction keeps a partial
  sum per element. The odd iteration and the fallback loop are those of `crate::simd`.
- **Unrolled.** The body twice in SISD mode, the registers local to an iteration renamed in
  the second copy, both copies addressed from the pointer of the pass with one step after
  them, a float reduction with reassociable additions split into two partial sums. No
  memory order changes, so no pointer test. This form takes any straight-line body with a
  40-bit access, the halves of PX and 32-bit accesses included.
- **The choice by the kernel achieved.** The plan is made before allocation and is
  optimistic: it does not know which registers the allocator gives a multiplication and an
  addition that should share an instruction. So after the allocation the driver compiles
  the function without pairing as well and counts the body of each paired loop and of the
  same loop unpaired (instructions and SHARC+ result stalls, `do_body`). A form whose body
  is not below twice the unpaired one is refused for that loop and the function compiled
  again, which may then take the other form (`pair40_slower`, `MFunc::no_pair40`). An
  allocation that would spill inside the SIMD region is refused by the trials that judge
  every SIMD loop (`crate::slptrial`; a 40-bit value has no spill code in a region).

Both forms are built from the body with its result copies folded (`t = acc + x; acc = t`
becomes `acc = acc + x`, the word of a native object and its float one register): instruction
selection leaves these copies behind 40-bit results, and a reduction is recognised in the
folded shape.

`-ffast-math` marked only `float` operations as reassociable. It now marks additions and
subtractions of 40-bit floats too (REQ-TC-1597); a 40-bit division stays correctly rounded.
Without that mark no 40-bit sum is split, whatever the form.

Memory order: in the lanes form the accesses of iteration 2k + 1 that come earlier in the
body run before the later ones of iteration 2k. For every such pair with a store the words
must differ: one pointer, by the offsets; two pointers into different objects, by their
roots; else a test before the loop on the distance of the pointers, over all the words of
both accesses (three distances for two long words), with the original loop as the fallback.
Pointers that step by different amounts and are not known apart are not paired.

Without `-ffast-math` every value is computed by the operations of the source in their
order in its own element or copy: results are bit-identical. A loop with a volatile access
is not touched (`MFunc::no_pipeline`, as for pipelining and 32-bit pairing). The rounding mode is not touched: the
forms replace the loop inside the stretch of 40-bit arithmetic it is in (`crate::rndmode`),
and the partial sums are added there. A call in a loop makes it no straight-line body, so no
form applies. An interrupt saves and restores MODE1 and both register files as before.

## Two results in one iteration

A recursive filter allows no pair of iterations, but two channels through one filter are
two results of one iteration computed by the same operations: lanes of the lane pairer
(`crate::slp`), which pairs them for 32-bit values and refused every 40-bit access
(REQ-TC-1600 to 1606, ADR-TC-LANES40).

### The bound

Instructions for one stereo unit (both channels of a section, a tap or a frame). An
instruction holds one computation of each kind (so `c` lies between the larger count and
the sum) and beside it one DM move, or a DM and a PM move, or a register exchange. PEy's
value costs its access and an exchange (`Rt <-> Sx`); a value both lanes read is loaded
once (broadcast through I1 or I9 for a native word, the transfer `Rx = PX` for a long
word). "S access" is the bound with explicit accesses of S registers (`Sx = DM(..)`, a
type 3 move that holds nothing else), which are not built.

| Stereo unit | computations SISD, paired | values: shared, per channel | native: SISD, paired, with S access | default form: SISD, paired |
|---|---|---|---|---|
| biquad section (5 coefficients, 2 states loaded and stored a channel) | 10 to 18, 5 to 9 | 5, 4 | 10, 12, 10 | 26, 30 |
| FIR tap | 2 to 4, 1 to 2 | 1, 1 | 2, 3, 2 | 6, 7 |
| gain and offset, one frame | 2 to 4, 1 to 2 | 0, 2 | 4, 6, 4 | 8, 10 |

By the bound nothing gains: the moves of both lanes are still there and PEy's cost one
exchange more each, so the paired unit is never below the best SISD one. The FIR and the
gain are at their SISD bound in today's code and stay as they are. The biquad section is
not: its eighteen computations of two channels form one recurrence each, their operand
registers do not let multiplications and additions share instructions as the bound
assumes, and the SISD code loads four of the five coefficients again for the second
channel (a store lies between). Half the computations, with the coefficients loaded once,
is shorter than what the compiler makes, in both memory forms. That is what was built, and
the kernel the loop gets decides for each loop.

Cycles for one stereo section on the simulator (`crates/sharc-cc/tests/stereo40_sim.rs`,
which keeps them as budgets), unpaired and paired:

| Cascade | ADSP-2146x native | ADSP-2146x default form | ADSP-2156x native | ADSP-2156x default form |
|---|---|---|---|---|
| a state array for each channel | 23, 21 | 42, 33 | 31, 22 | 48, 37 |
| interleaved state | 23, 21 | 42, 33 | 31, 22 | 48, 37 |
| state in structures (default form always; coefficients native or default) | 32, 29 | 42, 33 | 42, 32 | 51, 37 |
| FIR tap; gain frame (not paired) | 2; 4 | 6; 8 | | |

(The unpaired ADSP-2156x numbers hold its result stalls, which the shorter chains of the
paired loop mostly avoid.)

### What was built

The rules of `crate::slp` for a body with a 40-bit access (`slp/lanes40.rs`); a body
without one takes the path it took, its code unchanged.

- **Preparation.** A move through PX and its transfer are one access of the data register
  (kind *long*); a copy that register allocation would join is forwarded, so that the
  planned kernel is the one the loop will have; a load of a word an earlier load of the
  pass already made (a coefficient read once for each channel) is that load, when no store
  between the two may write the word.
- **Pairing.** The seeds are the carried registers and the stores, as before. The two lanes
  of a 40-bit load or store are any two values of one kind, wherever they are: a state
  array a channel, interleaved state and structures pair alike.
- **Moves.** Lane 0's access as it is. Lane 1's load into the PEx half of a temporary and
  an exchange; lane 1's store after an exchange of the stored register with itself, or of a
  copy when the value is read again. A shared native word through a broadcast pointer when
  only shared loads go through its pointer, else loaded for each element; a shared long
  word once (its transfer fills both elements).
- **Memory order.** Lane 1's access moves to lane 0's place. Every two accesses that change
  order, one of them a store, must touch different words: by offsets and widths through
  one pointer, by objects through two (`crate::ptr_roots`, the globals a specialised
  copy's parameters point into included). Else the loop is not paired: there is no test
  before the loop in this form.
- **The choice.** The planned kernel must beat the plain one by more than the set-up over
  the passes (four assumed for an unknown count), and the paired iterations of the forms
  above must not be shorter; after allocation the driver's comparison applies with one
  iteration a pass (`pair40_slower`).
- **Validation.** `crate::slp_tv` proves every paired loop as before. It now models a native
  40-bit access in SIMD mode as the explicit access only, a broadcast load as both
  elements, and PX as one register for both elements that carries the two words of a long
  word; `crate::mirsim` writes PEy's register on a broadcast load of a native word.

Results are the bits of the unpaired loop with or without `-ffast-math`: nothing is
reordered. Volatile loops, `-Os`, the rounding mode, interrupts and spills in the region
are as for the forms above. The tests' switches `lanes40_off` and `lanes40_always`
(`hooks::inject`) compile a program without this pairing and with every possible pairing
kept; the simulator test runs each kernel all three ways against the SIR interpreter.

### Not gaining, and left out

- **Stereo FIR and gain**: at their SISD bound already (table above). Paired they would be
  3 for 2 instructions a tap and 6 for 4 a frame.
- **Accesses of S registers.** They would take the native section's bound from 12 to 10
  and its exchanges (four of the 21 instructions) away, at the cost of a machine-IR
  instruction that defines half a register in the allocator, the scheduler, the checkers
  and both validators. They give the default form nothing: PX is one register.
- **Unknown pointers.** Two state pointers that may meet are not paired (no test before
  the loop), and addresses that may be external move through the halves of PX, which no
  SIMD form pairs.
- **Straight-line code** (`crate::slpblock`, two channels without a loop around them): the
  same moves would apply; not built.
- **Indexed accesses the middle end leaves as computed addresses** (`o[2 * i]` and
  `o[2 * i + 1]` of interleaved frames in the default form, `k[5 * i + 1]`): the loop keeps
  a multiplication for the address in SISD code too, and the pairer refuses a computed
  address. Stepping pointers and `p[i].member` are reduced and pair.

## Left out

- **An explicit S-register load** (`Sx = DM(..)`, one instruction for PEy's lane instead of
  two): it defines half a register, which the machine IR has no instruction for
  (`LdC` means the 32-bit pair). It would make the native product sum on the ADSP-2156x 1.5
  cycles in lanes; the unrolled form gives 1 there, so it was not needed for that.
- **32-bit accesses in a paired 40-bit loop** (`double` times `float`): they move two words
  in SIMD mode and need the pointer rules of `crate::simd` beside those of the 40-bit
  lanes. Those loops are as long as their memory moves in any case.
- **The halves in SIMD mode**, where `PX1 = DM(a)` would load both halves in one
  instruction: a form of its own, faster than SISD for such loads, untested on hardware.
