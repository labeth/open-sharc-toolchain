# Clocking: guarded sample bodies from a lifted equation system (design)

Status: design for ADR-TC-CLOCK (proposed), stage S2 of the round-2 structural plan
(rules X1-X4 of its design F). Owner of the code: `crates/sir/src/clock/`
(unit FU-TC-SIR-OPT). Written before the code and kept current with it. On by default (sections 4.25 and 4.34,
ADR-TC-CLOCK-DEFAULT): every setting and its default is in `sir::clock::settings`; the master switch (`SIR_CLOCK`,
`SIR_CLOCK_KERNEL`) is on, a loop is bound to a kernel only when the gain decision keeps it (4.27), and without a
clocking profile only when every sample firing costs at most twice the plain loop (4.30); kept words and lazy
shadows (4.31) are off by default (4.34). `SIR_CLOCK=0` is the build without the pass; `sharc-cc -fwcet-safe`
(firmware and factory builds) and `-Os` keep every loop as it was.

## 1. Purpose

Event-driven sample loops (pitch trackers, gates, detectors) spend most of their operations on logic whose result
almost never changes: latches `x = c ? e : x'`, 0/1 mode words, counters. The clocking pass rewrites the body of
such a loop into

```
hot:   every-sample values F (the body simplified under "no event"), and a guard g
       cbr g -> cold | fast
cold:  the original body, minus the values the hot block already holds          (rare)
fast:  the stores of the F values that differ from "unchanged"; next iteration
exit:  if the loop ran: every shadow word gets its home word's value
```

The guard is a *superset* test: whenever any simplification the hot path assumed could be wrong, g is true, and the
cold path computes the unmodified reference equations. Outputs and every state word are bit-identical on every
input; only the cost moves. The hot part (straight-line float code plus one test) is what the kernel engine
(docs/design/ksyn.md) schedules as the loop; the cold part is the rare routine behind its `guard call`.

## 2. Stages

| stage | module | what it does | trust |
|---|---|---|---|
| lift | `clock::lift`, `clock::expr` | one iteration of a qualifying loop as hash-consed equations: `next(w)` per stored word, over `prev(w)`, stream reads, invariants and pure operations; joins become selects on path conditions | pass (re-emission is the inverse; interpreter differential tests, sir-tv) |
| rates (X1, X4) | `clock::rates`, `clock::dnf` | classifies each stored word: *shadow* (never read as found, same next value as another word: Faust's `x[0]` beside `x[1]`), *counter* (`k * (n' + 1)`), *held* (select chain ending in the word, or 0/1 mode word), *tick*; derives the exact change condition as a DNF over literals (mode word non-zero, float compare, opaque integer test) | analysis only |
| guard and hot values (X2) | `clock::plan` | makes an assumption only when every conjunction of its exact condition has a row (all its mode literals, one positive float compare); the hot value of a node is the node with the assumptions applied | row derivation is weakening only, see section 3 |
| emit | `clock::emit` | the body above: hot block from the equations, the original body as the cold path with hot values reused, the exit fix-up of shadows | pass |

### 2.1 Qualifying loops

An innermost counted loop whose body is acyclic, with every memory access either a word at a constant offset of a
`noalias` parameter object (the instance), or a stream access through a loop-invariant pointer at the induction
index, and with calls only to `nomem` functions. Anything else declines and the function is left as it is. No rule
names a program: the pass reads the equations.

### 2.2 Rates

- A word whose `next` is `sel(c, e, prev)` is **held** with change condition `c`.
- An integer word with a `range 0 1` fact is a **mode** word: held, change condition `nz(next) != nz(prev)`.
- An integer word with `next = k * (prev + 1)` is a **counter** with reset condition `not nz(k)`.
- Everything else is **tick**.
- Integer values that tick-rate float code reads (conversions, select conditions) are assumed zero on the hot path;
  their being non-zero joins the exact condition.

`nz` distributes over integer products (and), `|` (or), `1 - x` (not, with the 0/1 range), selects and compares
against zero; float compares are atoms; anything else is an opaque literal that no weakening may drop.

### 2.3 What stays exact

The hot path never rewrites float arithmetic: each F value is an N value, or an N value with selects folded.
A held word's F is "unchanged", so its store is only in the cold part. A counter's F is `prev + 1` (first version:
stored every sample; X4's lazy form, a time stamp materialised in the cold part and at loop exit, is a later step
of this pass and changes no value). A shadow word is not stored in the loop at all: the original body never reads
its old value, so only its value after the loop matters, and that is its home word's.

### 2.4 The mode-table guard (X3)

The rows of section 2.3 test mode words in the loop: for trk 31 rows, about 120 integer operations per sample.
`clock::table` moves the mode words out of the loop. The rows of one compare, `modes and (x < y)` (or `<=`, `==`;
`>` and `>=` with the sides exchanged), become one **difference test**: a float `d` that is not above zero whenever a
row holds. The mode words select **coefficient words**, float values carried around the loop (header parameters):
computed from the mode words before the loop, and again at the end of every cold iteration, the only place where a
mode word changes (a mode word that the hot path stores keeps its rows). Three forms:

| compare | test | coefficient words |
|---|---|---|
| a side is a constant, a value from before the loop, or computed from words the body never stores | `d = t - y` or `d = x - t` | `t`: the side while the rows are on, else `+inf` / `-inf` |
| both sides vary | `d = a * X - b * Y + k` (`x = c * X` if `x` is a product by a constant, else `X = x`, `c = 1`) | `a`, `b`: the constants while on, else 0; `k`: 0 while on, else 1 |
| two compares on the same two variables, on under complementary mode values (hysteresis) | `d = a * M - b * S` | `a`, `b`: per mode value the coefficient of `x - y` (a zero constant side is dropped) |

**Rows with several compares.** A row keeps every positive float compare of its conjunction that reads no
counter (`SIR_CLOCK_ROWS=1`: one compare, a cheaper guard that fires more often). Its test is the **maximum** of
its compares' differences: all must be at or below zero. In a shared test the first compare of each side shares
the difference and every other compare is a difference that is *open* (not above zero) while its rows are off.
Rows implied by a row with fewer literals are dropped first.

The guard is `not (min(d1, ..., dn) > 0)`, or-ed with the rows that stay. "Not above zero" rather than "below or
equal": a NaN difference (an infinite or NaN operand times a zero coefficient) fires. The test fires on equality
where a strict compare does not; that only costs a cold iteration.

For Faust trk, one compare per row: 31 rows on 11 compares become 6 difference tests (five hysteresis pairs
`sgn * z - kk * e`, and the shared threshold test), 11 coefficient words. With every compare: 10 tests of two
differences each (five hysteresis pairs with the crossing's `z' <= 0`, five "valid and total envelope above K and
band envelope above 0.01 total"), 30 coefficient words. No row left either way; the hot block has no integer
operation.

## 3. Proof obligations

- **Difference tests (REQ-TC-796).** Nothing in `clock::table` is trusted. For every row a test stands for, an
  obligation function is built *by the code that emits the test* (the same `coef_value`, `test_value`, `quiet`
  on another sink): parameters are the mode words, the variables and the outside values, all free; the result is
  "the row holds and the test is above zero". One more obligation covers the join by `min` ("the least is above
  zero and one difference is not"). A test is used only if the registered prover discharges every obligation of
  its rows; without a prover (the `sir` crate alone) or without a recorded proof (section 3.1), the rows stay.
  A fault injection (`clock_bad_coef`: a coefficient with the wrong sign) shows the prover refusing.
- **The prover (REQ-TC-795)** is `sir_smt::oblige` with `sir_smt::fexact`: every case of `sir::arith`'s 32-bit
  add, subtract and multiply that does not round is encoded exactly (NaN and infinity rules, zero operands, the
  sign of every result, exact cancellation, multiply by one); only the magnitude of a rounded result is an
  uninterpreted function, of the operand magnitudes in a fixed order, never a NaN. The reference arithmetic is one
  model of the encoding, so `unsat` holds for it (tested against `sir::arith` on 60000 operand pairs). This is
  less than a bit-exact adder and enough for sign arguments, which is what a superset test needs; an obligation
  that needs the rounded magnitude is simply not proved. Distinct obligation texts are decided once per process.

### 3.1 The proof ledger: no solver in a build (REQ-TC-797)

Generated code must not depend on what is installed, or on how fast a solver answers on a loaded machine. A compile
therefore never starts a solver. `sir_smt::ledger` keeps discharged obligations as text:

- **Entry.** An obligation function, named `@ob_<hash>`: a 64-bit hash of the encoding version
  (`ledger::ENCODING`, raised when `fexact`, `sem` or `oblige` change what a proof means) and of the function's
  text. An obligation is discharged when a ledger holds a function of **exactly its text**; the hash only names
  the entry, and marks entries of another encoding or edited by hand, which are ignored.
- **Ledgers.** One is compiled into the compiler (`crates/sir-smt/proofs/obligations.sir`, committed): the
  joins of 2 to 32 tests, the rows of the test loops and of the Faust tracker. A build adds its own file with
  `SIR_PROOFS=FILE` (committed with the program, like a lock file).
- **Locked compile (default).** Ledgers only. A missing obligation is not discharged, whether or not solvers are
  installed: the exact rows stay and `sharc-cc` warns, naming the entry. Same input and ledgers, same code.
- **Update mode** (`SIR_PROOFS=FILE SIR_PROOFS_UPDATE=1`, development and CI): a missing obligation goes to the
  solvers (both legs must agree, section 3) and, when discharged, is written to `FILE` (whole file, name order).
  The compile that records an entry produces what a locked compile with the new file produces. To refresh the
  committed ledger: `FILE` is `crates/sir-smt/proofs/obligations.sir` (absolute path), run the `sir-smt` tests
  `clock_table` and `ledger` and compile the programs whose rows it should hold, then rebuild.
- **Re-check.** `ledger_entries_are_proved` (`crates/sir-smt/tests/ledger.rs`) discharges every committed entry
  again whenever the solvers are installed (`SHARC_TEST_REQUIRE=1` in CI makes their absence an error), and checks
  that the file is its own rendering. A stale encoding that was not raised shows up there.

The trust added is the text comparison and the committed file; the file is re-proved by the test above.


- **Rows are sub-conjunctions.** Every assumption has an exact condition in DNF; it is made only if each
  conjunction has a row that is a subset of its literals. "Row false" then implies "conjunction false" without any
  arithmetic: the argument is set inclusion, re-checked where the assumption is applied (`Planner::refute`).
- **Hot compares.** A row's compare is evaluated on hot values, not exact ones. This is sound by induction over the
  node order: an assumption about a node has conditions built only from that node's operands, so the first violated
  assumption (in node order) has rows whose hot compares are still exact, and one of them is true.
- **Exact cold path.** The cold path is the original body; the hot block only adds loads of private words (always
  readable, ADR-TC-IFCONV-SPECLOAD), pure float operations and compares. Integer division in the hot values declines.
- **Checks.** Interpreter differential tests with fault injection (`clock_drop_row`: a guard without one row must
  change a result); sir-tv validates the pass like every other (`before` / `after`; UNKNOWN is acceptable, a
  counterexample never); bit-identical bench hashes.
- **More obligations come with the kernel producer.** It replaces a row's test by a cheaper superset
  (`a < b` by `fl(a - b) <= 0`, an OR across lanes by `MIN`, mode literals folded into coefficient words the rare path
  rewrites: X2/X3). Each replacement is one obligation "exact row true and kernel test false is unsatisfiable", a
  small SIR function per instance; the SIR pass already states and proves the ones of section 2.4, and the
  producer's lane form (one template per class, a guard on flags) adds its own in the same way.

## 4. From the clocked body to a kernel (next steps, in order)

1. **Flip guards** (held tones). What fires on a held tone in trk (from `SIR_CLOCK_TRACE=2`), and the design
   on the mode-table form of section 2.4:
   - *Rows weakened to one compare* (built, section 2.4 "rows with several compares"). A zero crossing is
     `mode and z > 0 and z' <= 0`; with one compare its row fires on every sample of the positive half wave.
   - *Level conditions.* The other rows are `valid and total envelope > K and band envelope > 0.01 * total`:
     the change condition of a latch `x = c ? e : x'` (the period that goes to the output). On a held tone `c`
     holds on every sample although `x` does not change. Not built. Design:
     - **Edge or level, proved.** A change condition is an *edge* when it cannot hold in two consecutive
       iterations: `c(t) and c(t+1)` with the words of `t+1` replaced by their next values of `t` is
       unsatisfiable (the crossing: `z > 0 and z' <= 0`, then `z' = z > 0`). One obligation per condition, same
       prover. Edges keep rows (one cold iteration per event). Everything else is a level.
     - **Frozen selects** for levels. A select (or `conv`) whose integer condition `n` is built from stable mode
       words, float compares (atoms) and integer operations gets the hot value `sel(W, hot(a), hot(b))` with `W`
       a carried word: `n` evaluated on the mode words and on a *guess* of every atom's truth. The guard fires
       when an atom's truth differs from its guess. Any guess is sound; the guess is the atom's hot value in the
       last cold iteration (false before the loop), and `W` and the flip coefficient words are recomputed where
       the coefficient words are (cold latches, preheader; the hot block's values dominate the latches, so the
       edge code must be emitted after the hot block). The latch is then a tick word of the hot path (one select
       and one store per sample); an edge-triggered form (no store while `e` is held-rate) is a later refinement.
     - **Flip test of an atom** `x > y`: a difference with a sign word, `d = s * x - t`: `s = 1, t = y` while the
       guess is true (quiet `d > 0` implies `x > y`), `s = -1, t = -above(y)` while it is false (quiet implies
       `above(y) > x`, that is `y >= x`; `above` is the next float, computed on the bits at the edge, with
       denormals as zero). Exact in both directions when a side is fixed, so a signal resting on its threshold
       (silence against `> 0`) does not fire. With two varying sides `d = s * x - s * y`, which fires on
       equality while the guess is false. Obligation per atom: "truth differs from the guess and the test is
       quiet" with the guess a free parameter.
     - `clock::table::Coef` becomes "a word computed at an edge from mode words and guesses" (today: a select
       chain over mode conditions); `Sink` gets `guess(atom)` (preheader: false; latch: hot value; obligation:
       parameter); `expr::Node` gets a carried-word leaf for `W`.
   - *Counter deadlines.* A compare of a counter (`reads_converted`) inside a frozen integer flips at a known
     iteration: the loop is split there instead of testing it per sample.
   Gate: held-tone trk below today's compiler.
2. **Lazy counters** (X4).
3. **Kernel description producer** (`sharc-cc` hook): lanes by anti-unification of the hot equations (classes of
   recursion cores, pairing), tables for invariants, records for tick state, the guard as `guard call`, the cold
   part as the rare routine (KSYN routine, G3) or a SIR function on today's backend; calls the engine and keeps
   today's code on decline or no gain.

### 4.3 Lane classes (first stage of the producer, REQ-TC-798)

`clock::lanes` reads the plan of a clocked loop (nothing is rewritten) and gives the SIMD formulation a kernel
description needs:

- **Units.** The words the hot path stores form a graph ("the next value reads the word"); its strongly connected
  components are the *recursion cores*. Every operation of the hot values (stored values, outputs, difference
  tests) belongs to one unit: the core whose next values need it first (in dependence order), a *shared* unit
  when several independent cores need it, a *tail* when no core does. Tails are split by the tail value (an
  output, a difference test) that needs the operation, so one test is one unit; operations several tail values
  need are a tail of their own.
- **Classes** by anti-unification against the class's first unit: the same operations with the same operand
  order, where a constant, a value from before the loop, a word the hot path never stores or a carried
  coefficient word may differ (a **table entry** with one value per lane), the unit's own words map one to one
  (**neighbour words**: the kernel reads lane x and lane y as one pair access; a word no operation of its own
  unit reads is matched through its next value), and outside values map one to one (a broadcast when both lanes
  read the same node, an earlier pair in lane order, else a gathered pair). Operand order is never changed, so no
  operation changes and no arithmetic identity is used; commuted operands and the +-1 adapters (a sign folded
  into a table entry) are a later widening and need the `sir::arith` identities stated as obligations first.
- **Pairs.** Two units of a class pair only if neither is computed from the other in the same iteration (the two
  stages of one cascade are not two lanes). Of the possible pairs the best is taken until none is left: first
  those whose producers are settled (paired, or without a possible partner), then the most outside values read
  as one register, then the most own words that are neighbours in memory already, then unit order; either unit
  may be lane x.

`sir::clock::lane_reports` gives the result in numbers (`SIR_CLOCK_TRACE=1` prints it, `=3` every unit). Faust
trk: 218 operations (168 of the hot values, 50 of the ten difference tests) in 39 units; classes of 10 (filter
stages), 6 (envelopes), 5 and 5 (the two kinds of test: each kind is one template), 5 and 5 (delay words,
counters) and three single units. 15 pairs cover 158 operations (79 SIMD operations), 60 stay single (the fifth
band, whose two stages feed each other; the input filter; the shared and the output operations): 139 operation
slots per sample instead of 218. 41 table entries. Every pair follows Faust's own layout: 14 of the 15 neighbour
word pairs are adjacent words of the instance, so no layout change is needed for them; the one that is not
(words 24 and 214: the total envelope with the fifth band's) stays two single lanes unless the lane-paired
layout applies. Outside values of the pairs: 4 broadcast, 14 aligned, 1 gathered.

### 4.4 The guard of a lane kernel: the fold (REQ-TC-830)

In the clocked loop the guard is `not (min(d1, ..., dn) > 0)`. In a two-lane kernel the tests of a lane pair are
one register (a test of a single unit is the same value in both lanes), and the kernel branches on the flags of
one instruction. `clock::fold` gives the guard in that form:

```
mx = float MIN of lane x's differences        my = float MIN of lane y's differences
g  = signed integer minimum of the words mx and my          fire when g <= 0 (fixed-point LE)
```

The last step is an integer operation on purpose. The flags of a float `MIN` do not say "not above zero": a NaN
result clears both AZ and AN (so `IF LE` does not fire), and a NaN difference is reachable (a zero coefficient
times an infinite value, infinity minus infinity). A float `MIN` gives no denormal and gives NaN as all ones, so
as an integer its result is positive exactly when it is a float above zero, and the integer minimum of the two
lanes is positive exactly when both are. A lane with one difference takes the `MIN` of it with itself. In a
kernel description this is `m = fmin ...` per lane register, `s = swap m`, `g = imin m s`, `guard ... if le on g`.

Obligation, built by `fold::obligation` and decided by the ledger like every other: for any differences, "the
fold is quiet and one difference is not above zero". With the row and join obligations of section 3 it gives:
a row holds, so its test is not above zero, so the fold fires. The ledger holds the folds of one to four pairs
with up to two single tests and the tracker's (six tests per lane). A fold without proof is not used (the
kernel producer then keeps today's code). The test `fold_without_minimum_is_refused` shows the solvers finding
the positive denormal when a difference's float word is read as an integer without the `MIN`.

### 4.5 The kernel description (REQ-TC-831)

`clock::kdesc` writes the description text the engine reads (docs/design/ksyn.md section 3) from the plan, the
lane pairs and the fold; `sir::clock::kernel_descs` returns it per loop with what the caller has to resolve, or
the reason there is none (`SIR_CLOCK_KSD=FILE` writes it during a compile). The `sir` crate does not depend on
the engine: the text is the interface, and the engine's parser and checker validate it.

- **Pairs that run.** A pair of the lane plan is kept only if its own words are neighbours in memory as the
  instance is laid out (lane y's word follows lane x's) and no outside value has to be gathered from two
  registers; any other pair is two single units (`Lanes::settled`), and the fold is the one of the pairs left.
  A lane-paired layout (P4) would widen this for a provably module-private instance type; it is not applied.
- **Regions.** `INST`: the instance as a still stream region (`step=0`), one object per word, read and written
  in place: a pair by a pair access, a single unit's word by a broadcast load and a **one-lane store**
  (`store INST@K v lane=x`). `S<n>`: one stream region per sample pointer (`base + induction`), read by a
  broadcast, written by a one-lane store. `TAB`: a table entry per distinct pair of lane values that no
  operation of the loop computes, with a reference per lane the caller resolves: `k:BITS` a float constant,
  `i:N` an integer constant, `c:N` carried coefficient word N, `v:N` a value from before the loop, `w:K`
  instance word K, which the hot path never stores. Never-stored instance words go through the table so that
  the instance's bus carries only the words that change every sample; the caller writes those entries when the
  kernel is entered, and again after a cold iteration for the words the body stores at all (with the
  coefficient words).
- **Single units compute the same in both lanes** (broadcast loads, table entries with one reference, values of
  other single units). A SIMD conditional call is taken only when both lanes agree, so no lane without meaning
  may reach the guard; a single unit that would read one lane of a pair declines the description.
- **Statements.** Every value on demand from the stores, the outputs and the tests, operands first, each
  operation once with its operands in the order of the equations (`fmul fadd fsub fmin fmax fabs`, `iadd isub
  iand imul imin imax`; a conversion of a constant is a table entry computed as the interpreter does); an
  exchanged pair is a `swap`. Then the fold and the exit guard, then every store: the guard stands
  before every store of its iteration, and when it fires nothing of the iteration is stored and the exact
  iteration runs instead (the engine's exit guard). Anything else (another operation, a second carried value, a
  stream access that is not `base + induction`, guard rows without a difference test) declines with a reason.
- **Engine forms used** (REQ-TC-820..822): the exit guard `guard exit SYM if le on g writes ...`
  (the `writes` list names the table entries with a coefficient word or an instance word: what the exact
  iteration may change), the one-lane store, and the guard on an integer result. The engine parses and checks
  the description (`bands_have_a_kernel_description`).

Faust trk: 145 compute statements (138 of the equations in 79 pair and 59 single statements, 7 of the fold),
55 table entries, 48 instance accesses (24 loads, 24 stores), an input and an output stream.

**What the engine does with it** (adsp-2146x; `sharc-ksyn` on the text `SIR_CLOCK_KSD=FILE`
writes): the description parses and checks, the bound is II 86 (86 ALU operations: 60 of the equations, 26 of
the tests and the fold; recurrence 34, critical path 33), and no kernel comes out, for three reasons, none of
them a matter of search effort:

1. *Two broadcast places on one bus.* A broadcast load goes through I1 (DM) or I9 (PM) only. The input stream
   and the single words of the instance are both read by broadcast and both are `bus=dm`, so the emitter runs
   out of index registers at every II, already for three bands (`bands(3)`: 766 of 766 schedules). With the
   input stream declared `bus=pm` the three bands give a validated kernel (II 24 against a bound of 14, always
   fire 23 cycles per event over the II); whether a caller's buffer may be read over the PM bus on the hardware
   is not decided here.
2. *The instance in place.* Without the guard and with the input on PM, the body schedules (loose length 102)
   and every emission fails in addressing (357 of 357): 49 accesses to 24 scattered places of one still region,
   nine of them broadcast loads that must share I1, against five loadable modify values per DAG. The engine's
   addressing is built for blocks it lays out in access order.
3. *Registers across the exit guard.* No store may precede the guard, and the guard ends a 33 cycle chain that
   97 of the 145 statements feed. With the smallest part before the guard, 18 computed values (pairs) are live
   across it, against 16 registers and no spill; the scheduler places about 50 operations and stops, at any II.
   Stores to a private frame before the guard would be harmless, but the contract refuses every store there.

So the kernel for trk waits for a decision: state in records the engine lays out (the per-call frame of the hand-written description, II 64 / 70 with copy-in/out and a call guard), or engine work on 1 to 3. The pairing also
sets the bound: 59 single statements keep the ALU at 86; a matching of the ten filter stages across stages
needs the compiler's layout of a module-private instance (P4).

Not built yet, in order: the cold part as a routine; the `sharc-cc` hook that resolves the table references,
places the kernel in the function and falls back on decline or no gain.

Two contract questions stop the description (for the coordinator):

- **Neighbour words with state left in the instance.** A pair access reads a word and the next one. With no
  copy-in/out, the five pairs above either stay single lanes (two accesses and a lane merge per pair, or the
  units unpaired), or the instance is laid out by the compiler: every function of the module addresses it at
  constant offsets of a `noalias N` parameter, so a module-level permutation of its words is checkable; it is
  not built and changes what a debugger or a C harness that reads fields sees.
- **The exact iteration after the hot stores.** The clocked SIR form branches before any store: the cold block
  is the original body on the words as the iteration found them. A kernel's guard call sees every store before
  it in program order done, and the stores after it still happen with hot values. So either the guard precedes
  all stores and the kernel must *skip* that iteration's stores after the routine ran the exact body (not in the
  engine's contract today), or the routine runs after the stores and needs the previous value of every word the
  hot path overwrote: Faust's two-word delay lines (`x[0]`, `x[1]`: the 48 shadow words) hold exactly that if
  the hot path writes `x[0]` and reads `x[1]` alternately (a ring of two, as the hand kernel's `HIST` ring),
  which is a layout the instance already has room for.

Coordinator decisions (2026-12-13) on the two questions, and what follows from them:

- **Neighbour words:** the approved lane-paired layout mechanism (`pairlayout`, ADR-TC-PAIR-LAYOUT) places
  the non-adjacent pairs, only when the instance type is provably private to the module (no field address or
  layout visible outside); otherwise those pairs stay single lanes. No other permutation. Not merged here yet.
- **Exact iteration:** a guard placement `before-stores` in the engine contract: the call is scheduled before
  every store of its iteration, and the routine runs the whole exact iteration. The ring-of-two form is rejected.
  What this placement has to mean, from the engine's dependence rules (`sharc-ksyn` `ir::guard_edges`):
  1. every store of the *previous* iteration is done before the call (a new order edge store -> guard at
     distance 1; today's barrier has only load -> guard and guard -> later accesses);
  2. loads of the next iteration come after the call (already so for the objects the routine writes);
  3. **the kernel's own stores of the fired iteration must not happen**: they would overwrite the routine's
     exact words with hot values, and the computations feeding them may be scheduled after the call, so the
     routine cannot hand exact values back in registers either. A scheduling constraint alone is therefore not
     sound. The sound form is an *exit*: on fire the kernel leaves the hardware loop at the call (with 1 and 2
     nothing of an earlier iteration is pending and nothing of a later one has started), the routine runs the
     exact iteration and advances the streams, and the kernel is entered again through its prologue with the
     remaining count: the shape of the clocked SIR loop (section 1). It costs a loop exit and a prologue per
     event, which belongs in the always-fire number.
  Point 3 changes the loop emitter, both evaluators and the symbolic check of the engine, so it is not a small
  contract addition; it is open with the coordinator and the engine's owner, and nothing was changed in
  `crates/sharc-ksyn`.

Open contract points (for the coordinator; the same questions arise in S3):

- **Per-instance private storage.** Mode-table coefficients (X3), lane-ordered records and the PM-side copies need
  words that belong to the DSP instance but not to Faust's struct, in two memory blocks. Proposed: the Faust SIR
  backend reserves a `private %0 OFF WORDS` region (zeroed by the init functions) and the compiler lays its records
  out there; a second-block region needs a second instance object or an allocation call in `init`.
- **Stream skew.** A kernel that reads input ahead of writing output is only valid when the buffers do not
  overlap; the producer versions on it.
- **Setup code.** Table entries are C text in the engine's description; from SIR they are invariant values of the
  loop preheader, stored by SIR code the producer emits.

### 4.6 Lane pairs across iterations: skew pairs (REQ-TC-832)

A lane pair needs two units of one class that do not depend on each other in the iteration. Units in series
(a filter and the filter of its output) stay single, and so does the unit at the head of the chain. A *skew
pair* runs them in one register in different iterations: lane x computes the first unit for iteration n + 1
while lane y computes its partner for n.

- **Who may lead** (`Lanes::leads`). The unit one iteration ahead is computed from stream samples, constants,
  its own words and words the loop never stores, and from nothing else: no value of the same iteration, no word
  of another unit, no coefficient word. Two things follow. Its values for n + 1 need nothing iteration n
  computes, so they can be computed during n. And its hot values are the exact values whatever any guard says
  (the hot and the exact equations differ only where a coefficient word stands for its expression), so a guard
  that fires in n does not make what was computed ahead wrong.
- **Classes.** A stream read (the load and its address) is an outside value of its unit, not an operation of it;
  the high-pass on the input sample is then of the class of the band filters.
- **The plan** (`Lanes::skewed`, after `settled`): a single unit that may lead is paired with the first single
  unit of its class that is computed from it. Every statement still computes the operations of one iteration of
  each lane in their order, so the values are the hot values (no reassociation, no new operation); only the
  iteration a lane works on differs. `LaneReport.skew`, `alu`, `skew_alu` give the pairs and the ALU statements
  without and with them.
- **Faust trk**: one skew pair, the input high-pass (unit 0) ahead of the first stage of band E (unit 22). ALU
  statements of the units 79 -> 73; with the 7 of the fold the engine's ALU bound goes 86 -> 80. The second stage
  of band E stays single (three units in a chain give one pair). The other single ALU statements are the two
  envelope followers on words 24 and 214 (4; a pair if the words were neighbours or loaded one lane at a time),
  the shared unit (3), the output tail (4), a counter (1) and the odd test of each of two test classes (3 + 3),
  which no pairing of whole units removes. The tests and the fold are 26 of the 86.

What a kernel with a skew pair needs, none of it built:

1. *The values that cross.* Every other unit reads the leading unit's values and old words of iteration n, which
   the lane computed one kernel iteration earlier: they are carried in words of the per-call frame (written
   after the guard, read before it). trk: three values of the high-pass.
2. *Mixed operands.* The pair's first operands are a stream sample in lane x and a computed value in lane y, and
   its own words are not neighbours. Both need a register built from two sources without an ALU statement:
   one-lane loads (the instance words; the sample and the computed value through two neighbouring frame words).
   A select per merge would cost the ALU statements the pair saves.
3. *The ends.* With A the leading units' part of an iteration and C the exact iteration without it (reading A's
   values from the frame): a block of N samples is A(0), N - 1 kernel iterations, C(N - 1); a guard that fires
   in kernel iteration k runs C(k) and A(k + 1) before the kernel is entered again. Without skew A is empty and
   C is the exact iteration, so the hook is one mechanism. The leading unit reads sample n + 1 before output n
   is written: the buffers must not overlap (the producer versions on it, as for any stream skew).

### 4.7 Binding a loop to its kernel: the hook and the exact iteration (REQ-TC-833..836)

`SIR_CLOCK=1 SIR_CLOCK_KERNEL=1` (both off by default, the master switch of 4.25): instead of the guarded SIR form of section 1, a clocked loop is bound to a
kernel of its description (4.5). `sir::clock::bind` rewrites the function, `sharc_cc::clockk` asks the engine and
writes the guard's routine. A loop without a kernel stays as it is (today's code, not the guarded form).

```
pre:    ok = the loop runs for at least the kernel's fewest iterations (one more than the passes an
        iteration spans), and no written stream overlaps another stream of its memory space
        cbr ok -> bound | header(start)              the loop stays in the function: the fallback
bound:  every table word (constants, values, coefficient words, never-stored instance words), in the
        kernel's instance k: a block of this frame (4.11)
        call kernel(k, instance, stream pointers.., count, outside values the exact iteration needs..)
        each shadow word = its home word
        br header(bound)                             the loop's own test leaves

kernel: hot iterations; when the fold fires in iteration n: CALL routine, then on with n + 1 (ksyn.md 3.6)
routine (shim, assembly): kernel mode off, registers pushed, exact(instance, pointers of n.., address of
        the outside values), restored
exact (SIR, compiled by the backend): one iteration of the original body at those pointers,
        then the table words the iteration may have changed (coefficient and instance words), again
```

- **The exact iteration** is a function of its own, built from the loop's blocks unchanged: the header enters
  the body without its test, every edge back to the header or out of the loop goes to the block that stores
  the table words again and returns. Its parameters are the instance pointer and one pointer per stream; the
  induction value is zero, so `base + induction` is the pointer of the fired iteration (an induction value or a
  stream pointer read in any other way declines). A value from outside the loop is computed again when it
  is a constant or computed from constants and the instance pointer (the word addresses); every other one (a
  parameter, a loaded value, anything computed from a stream pointer) is an **argument of the kernel's call**
  behind its count, in stack words of the caller's frame (unused argument words fill the registers first, so
  none of them is in a register the kernel would have to keep). The kernel does not read them; they are at
  `I6 + 1 + k` of its frame (docs/abi.md), and the routine passes that address as the last argument of the
  exact iteration, which loads the words it needs. So the values belong to the call: two instances, or a
  second call from an interrupt, never share them, and the binding defines no static storage (REQ-TC-837).
  Which values those are is known before there is a kernel (the coefficient words of the plan are all that a
  table can bring in), so the routine is written with or without the argument. The function runs through the function passes of the pipeline
  after the module's other functions (`sir::opt::optimize_added`).
- **The part ahead (A) and the rest (C).** The mechanism is the split of 4.6: a block is `A(0)`, the kernel,
  `C(N - 1)`, and a fired guard runs `C(k)`, `A(k + 1)`. `clock::split` holds the part ahead (the words it
  stores, the values it hands to C) and states "A, then C on the memory A left, computes what the exact
  iteration computes" on the lifted equations: every stored word, every other store's address and value and
  the carried values, as an obligation function ("some result differs") over any state words, samples and
  outside values. Where both sides are the same equations it holds by identity; otherwise it goes to the proof
  ledger like every other obligation, and a split that is not discharged does not bind. Without skew pairs A is
  empty, C is the exact iteration and the obligation is the identity; that is the only split bound today
  (a kernel with a part ahead needs the skewed description, 4.6). The test
  `a_part_ahead_is_exact_or_refused` shows both: a part ahead that stores a filter state and an envelope (words
  only their own equations read) is exact by identity; one that stores a mode word early is refused (the latch
  reads the word as the iteration found it; the solvers find the counterexample).
- **The shim** (`clockk::shim`, generic for any exit kernel, from the kernel's contract and docs/abi.md). At the
  routine's call the kernel is in its loop mode (`PEYEN` and the broadcast bits of MODE1), its chains are in DAG
  registers, its table blocks are circular (B and L set), no data register is live, and I6 / I7 are the frame
  and stack pointer of the kernel's own frame (it is entered by `CJUMP`, reserves its frame below the stack
  pointer and keeps its saves there, ksyn.md 5.6). The shim clears the kernel's MODE1 bits; pushes I4, I12, I13, M4, M12 (the DAG registers the
  ABI lets a callee change) and, for every index register whose L the kernel sets, its B, I and L (through R0:
  no data register is live), and clears that L (the ABI wants every L zero); passes each pointer as the chain
  register minus the contract's lead, then the address of the outside values, in R4, R8, R12 and from the
  fourth on in stack words below the pushed registers (REQ-TC-838); calls with `CJUMP` and the two pushes;
  restores (B before I: a write to B loads I) and drops its stack words; returns with `RTS (DB)` and the mode
  bits set in the delay slot. The registers the ABI calls callee-saved cover the kernel's other index and
  modify registers; the constant modify registers are never written by a kernel. Every word the shim writes
  is on the stack, and so is every word of the kernel (its frame, and its instance in the caller's frame:
  4.11); nothing of a bound loop is static.
- **Caller buffers.** A stream is read on the bus of its pointer's type: DM unless the program says PM. The
  three-band test program binds with its input in program memory and in data memory (there the input and the
  instance's single words are two broadcast places on one bus, which the engine has since REQ-TC-842). A PM
  read of a caller's DM buffer behind a run-time address check is not built.
- **The engine's budget** (`clockk::budget`): 40 attempts per II (`SIR_CLOCK_ATTEMPTS`), an iteration may span
  three stages (`SIR_CLOCK_STAGES`, REQ-TC-841), no spill rounds unless `SIR_CLOCK_SPILLS` gives some
  (REQ-TC-843: the kernel is then emitted from the description the engine rewrote and validated against the
  one it was given). The fewest iterations of a call are the kernel's (`Kernel::min_count`: one more than the
  passes an iteration spans, and one for a peeled last iteration).
- **Pointers.** Any number (REQ-TC-838): the kernel takes the fourth pointer on and its count from the stack,
  and so does the exact iteration from the routine.
- **Fallback** (the loop untouched): no plan or no description; the words are not those of one instance
  parameter; the header's test is not `induction < bound` from a constant start; an operand of the kernel
  defined in the loop; the exact iteration is no function (above); the split is not
  discharged; the engine refuses the description, finds no schedule, or its emitter or validator fails; the
  kernel keeps registers across its guard; the kernel's II is not below the instructions of one iteration of
  the loop as it is (an estimate of today's cost; `SIR_CLOCK_GAIN=0` skips it). At run time: fewer
  iterations than the kernel's entry takes (`Kernel::min_count`), or a written stream overlaps another one of the same memory space (the kernel orders accesses of
  different streams freely, so an exact in-place buffer also takes the loop).
- **Validation** (adsp-2146x simulator): `clockk_sim` runs the three-band program as it is, bound to its kernel
  and bound with the forced guard, for block sizes 1, 2, 3 and 64 with no event and with an event at the first,
  a middle and the last sample; instance and output words equal the interpreter's in every run (a block of one
  sample takes the fallback loop). `clockk_pipeline` does the same through the optimiser with the switches set,
  with the input block in program memory and in data memory. `four_pointers_bind` adds a second output block.
  `two_instances_take_turns` runs two instances with their own threshold argument, a block of each in turn.
  The simulator stub of the tests sets `CBUFEN` as crt0 does (docs/abi.md, machine state): a kernel's table
  chains are circular, and without the bit a chain reads past its block from the second round on (found with
  the second instance: the single program's wrapped words happened not to matter).
- **Forced guard** (`SIR_CLOCK_FIRE=1`, `KernelOptions.fire`): the last step of the fold is the word minus
  itself, so `le` holds on every iteration and every sample runs the exact iteration through the kernel's fire
  and re-entry code: the worst case, and a test of that path.

### 4.8 The guard after the stores: the hot iteration and the rest (REQ-TC-839)

Decision (coordinator, 2026-12-13): for a clocked loop the guard of the kernel is a **call after the stores**
of its iteration, and the routine runs what is left of the exact iteration. This reverses the exit before the
stores of 4.5 / 4.7 as the form a loop is bound with; the exit guard stays an option of the engine and of the
binding (`SIR_CLOCK_GUARD=exit`, `sir::clock::Guard::exit`), and both forms are tested.

Why. With an exit no store may precede the guard, and in trk 97 of the 145 statements feed the guard: 18
computed values are live across it against 13 usable registers (engine finding). The best
hand kernel does not have the problem because its conditional call stands behind the stores and its routine
only adds what an event changes (in the clean-room generator the call is ordered after the output,
history and envelope stores; the routine saves the registers that are live, when it runs). The general form:

```
exact(n)  =  H(n) ; R(n)        H: the hot iteration with every store it does
                                R: the rest, on the memory H left
```

**What R is** (`sir::clock::bind`, `Form::Rest`). R is built from the blocks of the loop, like the exact
iteration of 4.7, so it keeps the branches of the cold code. The equations of the lifted iteration say what
each value is (`Lifted::node_of`) and what H stored (`Plan::stores`, `Plan::outs`); nodes are hash-consed, so
equal nodes are equal values:

1. a value whose node H stored in an instance word is read from that word (in R's entry block, before any
   store of R), and its computation goes away with everything only it needed;
2. a load of a word as the iteration found it, where H has stored another value, is read from another word
   if H stored exactly that value there (a shifted delay word), else from the **frame** of the call;
3. a store of a word whose exact value is the hot value (the same node) is removed: H did it. A store to a
   stream with the address and value of a hot store is removed too;
4. a word H stored with a value that is not its exact one is first put back as the iteration found it (from
   the frame, after the loads of 1), and then the original code stores to it on the paths where it does;
5. every other load and store stays: the word is as the iteration found it;
6. a load of a later value of a word whose stores were removed (a word stored twice in the iteration and read
   in between) has no place in memory: the loop is not bound.

Then the table words the iteration may have changed are stored again, as in 4.7. Every step replaces a value
by the place that holds the same node, or leaves the original code on the memory the original code saw, so
"H, then R, is the exact iteration" holds by identity of nodes, the way the empty part ahead of 4.7 does; a
rest that needed an argument beyond that would go to the proof ledger as an obligation function. The tests
run H and R on every sample (the forced guard) against the interpreter.

**The frame** is not memory of the kernel: the guard *keeps* the registers the hot path loaded those words to
(`guard call .. keep r,..`, the engine's contract), and the routine's shim pushes both lanes of each onto the
stack and passes the address (frame word `2 i + lane`). So the words belong to the call, the kernel has no
extra access, and the cost is a register held from the load to the guard.

**The shim after a call guard** (4.7, `clockk::shim`): the kernel goes on after the routine, so both lanes of
every register of `Kernel::live` are pushed before and loaded after the call (a C function keeps neither the
caller-saved registers nor any PEy register).

**What `residual_reports` says** (the analysis, `SIR_CLOCK_TRACE=1`), Faust trk: the exact iteration stores
188 instance words, the hot path 38; R writes the other 150, 5 of the 38 again, and the output sample; it
computes 588 operations of its own (all rows together, as straight-line equations) and one the hot path also
computes; it reads 38 hot values back from memory and needs 5 words as the iteration found them (offsets 83,
84, 155, 156, 212).

### 4.9 Rows of an active mode are forced, not tested (REQ-TC-860)

Switch: `SIR_CLOCK_FORCE=1` (on whenever the master switch is since 2026-12-15, 4.25; `sir::clock::Guard::force` for a caller). The best hand kernel
has one difference test per lane where the clock pass had five: its level conditions (which hold for many
samples in a row while a voice is live) are no hot tests at all. A word in the spare lane of the fold makes
the guard fire on every sample of the live mode, and the routine evaluates the conditions exactly.

The general form, in the mode table (`table::forced`): a row is "these mode words have these values and these
compares hold". A row of an **active mode** has a mode word that is *not zero* in its conjunction. All of them
are taken out of the tests and become one **force**: a test without a difference, whose value is one
coefficient word,

```
force  =  -1.0   while one of the mode conjunctions of those rows holds
          +inf   else
```

**Only levels are forced** (REQ-TC-864). A row of an active mode that is an *edge* keeps its difference test:
it is proved that the row cannot hold in two iterations in a row. The obligation (`table::edge_obligation`) is
"a row holds, and one iteration later a mode condition and every compare hold again", the later iteration with
every word replaced by the exact value this one leaves (`Dag::later` over `Lifted::next`: an iteration whose row
holds is an exact one); what a load reads is a free value, and a compare or mode literal whose later value is
not known (it reads the next sample) is left out of the later half, which only strengthens the claim. A zero
crossing (`z > 0` and the sample before `<= 0`: the sample before is then `z`) and a row that clears its own
mode word are edges; a latch condition that holds while its mode lasts is not, and is forced. The choice is one
of cost only (either form has its own soundness obligation), so a missing ledger entry means "level".
Known wart: the edge obligation of a level is refused by the solvers and not recorded, so a compile with the
switch warns about it each time.

It is a coefficient word like the others (4.3): carried around the loop, computed before it and again after
every cold iteration, which is the only place a mode word changes. In the fold it is in both lanes. Rows of the
rest mode (every mode word zero) keep their difference tests, so the guard is quiet while nothing is active.

**Obligation** (ledger, REQ-TC-796): per row, "the mode condition of the row holds and the force word is above
zero" never holds. That is the row's own obligation without its compares (dropping them only makes the claim
stronger), and the solvers get it in that form: with the compares of trk they did not finish.

**Cost.** The guard fires on every iteration of an active mode: hot iteration + shim + rest, per sample. That
is the always-fire cost while a voice is live; the deadline counter (4.1c) is the planned way to cut it. For
the factory-WCET rule the always-fire cost has to be reported with every measurement of a forced kernel.

**trk** (Faust, 2146x, call guard): 10 difference tests become 5 and the force; operations 216 -> 186, ALU
statements 79 -> 67, multiplies 61 -> 55, loads 83 -> 72; the engine's II bound goes 86 -> 72. The engine
finds no schedule yet in either case (72..112 with the force: "an operand's load finds no free bus slot",
"no register for the result"); the guard keeps 6 registers for 10 words of the rest (4.8).

### 4.10 Measurements of the band program (2026-12-13)

Band program (3 bands, 2146x, quiet input, `measure_bands` in clockk_sim.rs; statements = assembly statements
of the whole module incl. the fallback loop and the routine's function):

| build | cycles a sample | block of 64 | statements |
|---|---|---|---|
| Loop (today's code) | 70 | 4562 | 530 |
| Kernel (call after the stores) | 18 | 1660 | 1011 |
| Fired (call, always fire) | 226 | 14725 | 971 |
| Exit (exit before the stores) | 22 | 1906 | 1116 |
| ExitFired (exit, always fire) | 249 | 16187 | 1037 |
| Forced (call, force term, rest mode) | 21 | 1845 | 1010 |

The always-fire cost is 3.2 times today's loop (226 against 70): under the factory-WCET rule a build that must
bound the worst case keeps today's loop. The Forced build is 3 cycles slower than Kernel on the quiet input
although it has fewer tests; not looked into. Since REQ-TC-866 the harness takes the processor and
`measure_bands` prints both (2026-12-13, after the merges of 4.11: Loop 70 / 73, Kernel 27 / 27, Fired 223 / 219,
Exit 29 / 30, ExitFired 246 / 252; Forced equals Kernel, its rows being edges).

### 4.11 The engine's instance contract and the routine's lists (REQ-TC-861, REQ-TC-862)

The engine no longer has static storage (ksyn.md 5.6): a kernel is `NAME(k, pointers.., count)`, where `k`
is its instance, memory the caller owns: the table words, the context words it keeps from call to call
and, for a description with rings or records, their words. The binding of 4.7 follows:

```
bound:  k = stack block of the kernel's instance words        (the bound function's own frame)
        every table word's value, then the stores to k; every other word of k = 0
        call kernel(k, instance, stream pointers.., count, outside values..)
exact(instance, stream pointers.., k, [outside values], [frame])
        ...  the table words the iteration may have changed, again, in k
shim:   passes k from the kernel's frame (`Kernel::inst_frame`: the kernel saves its first argument there)
```

- **Why a block of the call is right here.** The kernel of a clocked loop reaches all state of the loop
  through the instance pointer of the program (region `INST`); what the engine calls its instance holds only
  the tables and the iteration base. Nothing in it outlives the call, so it is made per call: two instances,
  or a second call from an interrupt or from the routine, each have their own. The price is the fill per
  call (trk: 94 stores and their values), as before this change, when the fill went to static blocks.
- **Not built: the block next to the program's instance.** Filled once per instance (`NAME_setup`) it would
  cost nothing per call, but the words have to be reserved where the C or Faust instance lives, which only
  the front end can do (the size is known after the engine has run). A kernel with state of its own (rings,
  records) will need it; a description of a clocked loop has none today.
- **Program memory.** A frame has no PM part. When the engine puts table words into PM, the hook asks again
  with the tables in DM (`region TAB table bus=dm`); a kernel that still needs PM words is not bound.
- **The lists of the guard** (the engine's residual call, ksyn.md 3.7). The routine's function is built
  first (the probe of 4.8 that also finds the kept words); `bind::touched` reads its loads, stores and calls:
  instance words by offset, stream words of the iteration by their base pointer, the pointers of the call
  (outside values, frame, `k`) aside; a call or an access anywhere else means "any of it". The description
  lists the objects with one of those places: `writes` (after the table words the fill may change) and
  `reads`. Only their accesses are ordered against the call. trk: of 38 instance objects and two streams the
  routine reads 24 instance objects (hot results it takes from memory instead of computing them again; no
  table word and not the input sample) and writes three and the output sample.
- **Engine budget.** `SIR_CLOCK_CORE` = `search::Budget::core`: 2 takes the constructive core and the serial
  schedule alone (ksyn.md 5.5), which every accepted description has.

### 4.12 trk through the compiler on the engine (2026-12-13)

Faust trk, `SIR_CLOCK=1 SIR_CLOCK_KERNEL=1 SIR_CLOCK_FORCE=1 SIR_CLOCK_CORE=2 SIR_CLOCK_GAIN=0`: the loop
is bound to the serial kernel of its description (II 280 on the adsp-2146x, 353 on the adsp-2156x; the guard
keeps 6 registers, no register is live across the call). Cycles a sample of the compute function with the
kernel, the shim and the routine's function, adsp-2146x / adsp-2156x, one run each; the output hashes are
today's in every run (bench 5e6318e4, long 33cb0aaf, held tone 008d70a0):

| run | today's code | bound to the kernel |
|---|---:|---:|
| bench (256 samples) | 189.6 / 203.3 | 901.0 / 953.6 |
| long (32768 samples) | - | 1150.6 / 1192.0 |
| held tone (4096 samples) | 505.2 / 486.1 | 1169.7 / 1209.1 |
| bench, guard always firing (`SIR_CLOCK_FIRE=1`) | - | 1187.0 / 1228.6 |

Statements of the module's assembly: 3113 today, 5467 bound (kernel 643, routine's function 1394, shim 79,
the compute function 1581 with the loop kept as the fallback, against 1345).

Reading. This proves the path (description, engine, validated kernel, instance per call, shim, rest of the
iteration, both CPUs), not a gain: the bound loop is 4.7 times today's code on the bench and 2.3 to 2.5 times
on the held tone. Two causes, both known: the serial kernel is 280 / 353 cycles where the description's bound
is 72, and with the force term (4.9) the guard fires on every sample of a live voice, which is most of these
inputs, so nearly every sample pays the routine as well (always firing costs 1187 / 1229, the bench 901 / 954).
The always-fire cost is 6.3 / 6.0 times today's bench. The switches stay off; the fallback is today's loop.

### 4.13 Why the force fired on nearly every sample, and what is left (2026-12-13, clock8)

Counted per sample on the three inputs (the Faust C with the harness inputs, compiled natively with a probe
in the loop; scratch only). "Events" are the samples where the exact iteration is needed at all: a zero
crossing of an armed band, a band arming, or a level condition of a valid band changing its truth.

| input | samples | some band armed | some band valid | force of 4.9 as built | events | level flips |
|---|---:|---:|---:|---:|---:|---:|
| bench | 256 | 66.8 % | 0 % | 66.8 % | 4.3 % (7 crossings, 4 armings) | 0 |
| held tone | 4096 | 97.0 % | 87.8 % | 97.0 % | 3.7 % | 0 |
| long | 32768 | 93.9 % | 13.0 % | 95.6 % | 4.0 % | 4 samples |

So the inputs do not have an event on every sample (about 4 %); the predicate was over-conservative, twice:

1. *Armed* (a band between its negative threshold and the next rising crossing: most of the time on any
   signal) was an active mode, so its crossing rows were forced, though a crossing is an edge with a cheap
   test. Fixed: only levels are forced (4.9, REQ-TC-864). The trk guard is now 5 tests (arming and crossing
   of a band share one, as without the force) and the force of the five "valid" level rows.
2. *Valid* (a period is latched) holds on 88 % of the held tone, and its rows are levels: the output adds the
   latched period while they hold. Their truth changes on 0 to 4 samples of these inputs. Not fixed: this
   needs the frozen selects of section 4 item 1 (the hot path carries the guessed truth and the guard tests
   a flip), which is the next step for the held tone.

A fault found on the way (REQ-TC-865): the description of a call guard wrote the fold after the stores, so
the crossing test read the sample before *after* the hot store of that word, and no crossing was ever seen.
The forced rows had hidden it (every sample of an armed band ran the rest anyway); with item 1 the held tone
and long hashes were wrong until the fold moved before the stores.

Faust trk bound to the serial kernel, as 4.12, cycles a sample adsp-2146x / adsp-2156x, one run each, every
hash today's (5e6318e4 / 33cb0aaf / 008d70a0):

| run | today's code | 4.12 (every active row forced) | now (levels forced) |
|---|---:|---:|---:|
| bench (256) | 189.6 / 203.3 | 901.0 / 953.6 | 357.8 / 433.7 |
| long (32768) | - | 1150.6 / 1192.0 | 466.8 / 538.6 |
| held tone (4096) | 505.2 / 486.1 | 1169.7 / 1209.1 | 1110.1 / 1168.5 |
| bench, always firing | - | 1187.0 / 1228.6 | 1205.7 / 1243.1 |

Reading (2146x): the numbers fit `hot + fires * (fired - hot)` with hot about 302 and fired about 1189: bench
4.3 % fires, long 16.5 %, held tone 89 %. The serial hot iteration alone (302) is above today's bench (189.6),
so no input wins yet. What each remaining step buys, by the same arithmetic: frozen selects bring every input
to about 4 % fires, about 355 on this kernel, which is below today's held tone (505) but not today's bench; a
kernel at the description's bound (II 72) with 4 % fires of today's routine (about 900 cycles each: shim and a
rest of 588 operations) is about 125, still above the bench gate of 92, so the routine's cost per fire has to
come down as well (36 of those cycles). The always-fire cost stays 6.4 / 6.1 times today's bench.

Not built, in this order of use: the frozen selects; the kernel instance next to the program's instance
(4.11; the fill it would save is at most the whole of the compute function outside the kernel, 17.0 / 15.8
cycles a sample at blocks of 32, which is 1.4 % of the fired and 5 % of the hot cost today); the clocked
state in engine-owned paired records instead of lane stores to the instance (the engine's DM traffic bound).

### 4.14 Frozen values: levels without a force (REQ-TC-867)

Switch: `SIR_CLOCK_FREEZE=1` with `SIR_CLOCK_FORCE=1` (on whenever the master switch is since 2026-12-15, 4.25; `sir::clock::Guard::freeze` for a
caller). This is the frozen select of section 4 item 1, built in `sir::clock::freeze` on the mode-table form.

**Which conditions.** Planning runs in rounds (`plan::plan`). The first round is the plan of 4.9; the rows its
force stands for are the *levels* (4.9: a row without the edge proof). The next round does not assume those
rows false (`Planner::refute` refuses them), so the select or integer-to-float conversion that needed the
assumption is planned as a frozen value instead; rows that only appear then (a compare inside a frozen
condition that is itself guarded by a level) are found by the following round. The rounds end when no row is
forced (at most 6); if a level cannot be frozen, a flip test is not proved or the join of the tests is not, the
plan of the first round stands (the force).

**What is frozen.** The integer `n` of the condition (the select's condition, the conversion's operand) must
be built from mode words the hot path does not store, constants, ordered float compares and integer
operations; a part that is zero on the hot path by rows that are edges is zero. `n` is computed *at the
edges* (before the loop and after every exact iteration, where the coefficient words are computed) from the
mode words as they are there and a **guess** of every float compare, and is carried:

| the value | hot form |
|---|---|
| a float select whose arms change at edges only | one carried word (the whole select is computed at the edge) |
| any other select | `select(W != 0, hot a, hot b)` with `W` the carried integer |
| `(float) n` | the carried converted word |

"Changes at edges only": constants, values from before the loop, words the hot path does not store, other
frozen values, and operations of those. So a chain of selects over held words costs the hot path nothing, and
a latch `x = c ? e : x'` is one select and one store per sample (it is a tick word of the hot path now).

**The guess** of a compare is the compare on the state an exact iteration leaves: a side that changes at
edges only as the hot path will read it; a varying side with every value the iteration stored read back from
its word (`fRec19[0] > K` is guessed from the word `fRec19`). A compare with a sample or a header value in a
varying side has no guess and its integer is not frozen. Any guess is sound; this one is the compare's truth
if the varying side does not move.

**Flip tests** (`table::flip`). Per guessed compare with a varying side, one difference test
`d = s * p - s * q`, `p` the side that is greater when the compare holds, `s` a carried sign word: `+1` while
the guess is true (`d > 0` only if `p > q`), `-1` while it is false (`d > 0` only if `q > p`). The product of a
side that changes at edges only is a word of its own (`s * p - t`). A compare whose two sides change at edges
only needs no test: its guess is its truth. The test fires on equality (for `>` while the guess is false, for
`>=` while it is true); the `above(y)` refinement of section 4 item 1 is not built.
A test is *on* only while a frozen integer depends on its compare: for every assignment of the integer's mode
words and guesses the integer is evaluated (at most 16 of them, else nothing is frozen), and the mode
assignments under which flipping the guess changes it become the mode condition of the words (off: `s = 0`
and an offset of one, or a threshold of minus infinity, so the test is quiet).

**Obligation** (ledger): for any sides, mode words and guess, "the compare matters, its truth is not the
guess, and the test is above zero" never holds (`table::flip_obligation`). With every flip test quiet every
guessed compare has its guessed truth, the mode words are those of the last edge, so each frozen integer is
the exact one, by the induction of section 2.3 over the node order.

**Carried words.** `Plan::words` are carried words that are no coefficient of a test; word nodes number them
first, and an integer word has an integer header parameter and an `int` table entry. The description gets
`isel` / `fsel` for a select on a compare (the else operand copied first, the engine's rule) and `floatby`
with a zero scale for a counter read as a float.

**Edges are questions** (REQ-TC-868). "This row is an edge" decides between two forms that are each sound,
so a no is an answer and not a fault: `sir::clock::set_asker` registers a second prover for such claims, the
compiler reports nothing for a no, and the ledger records the no as an entry named `@no_..`
(`ledger::Proofs::ask`), so update mode asks no solver for it again. This replaces the five "was not
discharged; the exact guard rows are kept" warnings of a forced compile of trk, whose text was wrong for
this kind of claim.

**trk** (2026-12-13; serial kernel as 4.12, `SIR_CLOCK_GUARD=exit`; cycles a sample adsp-2146x / adsp-2156x,
one run each; every hash today's). The guard is the 5 crossing tests and 11 flip tests (one envelope level,
and per band its share of the envelope and its counter against the period), no force; 13 carried words are
frozen values. Fires are entries of the routine per sample.

| run | today's code | exit, levels forced | exit, levels frozen | fires, forced | fires, frozen |
|---|---:|---:|---:|---:|---:|
| bench (256) | 189.6 / 203.3 | 342.1 / 406.6 | 455.1 / 521.2 | 4.3 % | 4.3 % |
| held tone (4096) | 505.2 / 486.1 | 1167.8 / 1149.9 | 446.6 / 512.8 | 88.2 % | 3.7 % |
| long (32768) | - | - | 451.1 / 516.7 | - | 4.0 % |
| bench, always firing | - | - | 1656.6 / 1604.2 | | |

The frozen fire rates are the event counts of 4.13 (11, 150 and 1324 samples). The held tone is below
today's code on the adsp-2146x and above it on the adsp-2156x; the bench is slower than with the force,
because the flip tests and the frozen select are more work for a serial hot iteration (about 420 / 485
cycles). **Open:** with the default call guard the engine finds no schedule for this description ("no
schedule at II 98..=138 ... core: no schedule"); the guard keeps 8 registers for 12 words there (the latch's
two words are hot-stored now, so the rest needs them as the iteration found them). Until that is solved the
frozen form runs with the exit guard only, whose routine is the whole exact iteration.

### 4.15 What one fire costs, and a refill that did not pay (2026-12-14)

trk with frozen levels and the exit guard (4.14), adsp-2146x, per entry of the routine (simulator profile per
instruction; the bench run with every sample firing, `SIR_CLOCK_FIRE=1`, gives the same split):

| part | cycles a fire |
|---|---:|
| the shim (pushes, the call, restores) | 71 |
| the exact iteration's body | about 714 |
| the table words again (`Cx::fill`: values, then 103 stores) | about 584 |
| the exact function in all | 1298 |

Today's loop runs about 154 instructions per sample (190 cycles). The exact function runs 990 instructions on
every fire, for these reasons:

- **State in memory.** In the loop, today's code keeps the carried values in registers from sample to sample.
  The exact function loads every word it reads and stores the 188 words the iteration writes, once per fire.
  Only state that the kernel and the routine share in the engine's records cuts this (4.13, "engine-owned
  paired records"); the instance-resident block alone does not.
- **The table again.** 103 stores to the kernel's instance, each 2 cycles: the backend addresses the block
  through a DAG2 register (`PM(n, I8)`), so each store meets the instruction fetch on the PM bus. A word used
  by both lanes is stored twice (`PM(97)`, `PM(98)`: the same value). The values computed again are the
  coefficient words of every row and the frozen and flip words (4.14).

**Tried: store a table word again only when its source words changed** (built, measured, not kept). The
idea was general: a table word computed only from instance words the hot path never stores holds its value
until the exact iteration changes one of them. So the routine would compare those words' bits at entry and
at the end, one test per set of source words, and skip the group's computation and stores when none
changed. It is sound, and trk's hashes were today's on the bench and with every sample firing. It does not
pay: trk's table words fall into 26 to 63 groups by their source words (the two exact functions
of a compile). The sources (per band: the period, counter and envelope words)
change on every exact iteration, both on the events of a normal run and on every sample of the
always-firing run. The tests are paid every time, and the routine grew from 1298 to 1854 cycles a fire (bench
455.1 -> 479.0, always firing 1656.6 -> 2213.1, adsp-2146x). It needs table words whose sources change more
rarely than the routine runs, which trk does not have.

**What it means for firmware.** The always-firing cost is a fire on every sample: the serial hot iteration
(about 360 cycles) plus a fire. The serial hot iteration alone is already above today's whole sample (190), so
no change to the routine brings the always-firing cost to today's. Under the factory rule a firmware build
keeps today's loop, the WCET-safe variant, and the default does that today (the switches are off). The parts
that would lower the cost of a fire, in order of size:

1. the call guard (4.8), whose routine is the rest instead of the whole iteration (the engine's schedule
   for the frozen description is open);
2. state shared by the kernel and the routine in engine-owned records, with the table filled once per
   instance in the instance-resident block (4.13), which removes most loads, stores and table stores of a fire;
3. a pipelined kernel instead of the serial one, for the hot iteration.

### 4.16 The kernel's instance in the program's instance (REQ-TC-869, 2026-12-14)

The bound loop filled every table word of the kernel's instance on every call, in a block of the call's frame,
and the exact iteration stored every table word again after each fire (4.15: 584 cycles of 1298). Two
general changes cut that work.

**Store again only what may change.** After a fire the exact iteration stores again only the table words whose
sources it may have changed: coefficient words (computed from carried words) and instance words that the
loop body stores (`Cx::moves`). An instance word the loop never stores (trk: 28 of the 64 objects, the
parameters of the bands) holds from the fill before the call. This needs no fact and is on whenever the
kernel hook is.

**The reserve fact.** A front end that owns the instance states `reserve %k OFF WORDS` on every function it
writes for the instance (sir text, `sir::Reserve`): words `OFF..OFF+WORDS` of the object at parameter `k` are
the compiler's, the functions that state the fact are the only code that writes the object's other words,
and the environment writes a word of it only through an address one of those functions passes out (Faust's
controls). `sharc-faust --sir --reserve N` appends N words to the DSP struct and states the fact on its ten
methods (`gen::reserve_sir`; `noalias` grows by N).

**The survey** (`sir::clock::resident`). Before the module is optimised, the compiler reads every function
that states the fact (its stack slots promoted to values, as a front end's code keeps the pointer in one):
the words each function stores and the words whose addresses it passes out. `init` functions are left out:
they mark every resident kernel dirty at each return (`mark_inits`) and are not inlined. When the
facts disagree, or a function passes the object to code that does not state the fact, there is no survey or
that function may write any word.

**Resident table words.** For a bound loop with room in the reserve the kernel's instance and one dirty word
are placed in it, and the exact iteration finds the instance at the instance pointer plus that place (the
shim passes no instance pointer). A table word is *resident* when it is a constant, or computed only from
instance words below the reserve that no other function, no code of the loop's function outside the loop and
no shadow copy writes (the bound block sets the shadows after the call). The bound block stores the words
that are not resident on every call, then, when the dirty word is zero, the resident ones, and sets it to
one. The init functions and the fallback loop store zero: they change words the resident ones are computed
from. Zero is dirty so that an instance whose words start zero gets its table. The block never leaves the
instance, so two instances each keep their own (per-instance state, nothing static).

**trk** (frozen levels, exit guard, `--reserve 256`; cycles a sample adsp-2146x / adsp-2156x, one run each;
compute is the bound function, kernel the kernel and the routine):

| run | before (4.14) | store again only what may change | and the resident block (`--reserve 256`) |
|---|---:|---:|---:|
| bench (256) | 455.1 / 521.2 | 448.1 / - | 435.5 / 507.9 |
| held tone (4096) | 446.6 / 512.8 | | 427.3 / 498.4 |
| long (32768) | 451.1 / 516.7 | | 431.0 / 502.0 |
| bench, always firing | 1656.6 / 1604.2 | 1492.7 / - | 1432.1 / 1510.2 |

Every hash is today's (5e6318e4, 008d70a0, 33cb0aaf). The fire rates are those of 4.14.

The bound block now stores 98 of 128 table words once per initialisation; the 30 words it still stores on each
call are coefficient words of the bands' levels, computed from the hot-stored counters and envelopes (their
shadows hold what the last fire left). The breakdown of a fire:

| part (adsp-2146x, bench) | before | after |
|---|---:|---:|
| the bound function, per call (fill, call, shadows) | 766.8 | 438.1 |
| the shim, per fire | 71 | 68 |
| the exact function, per fire | 1297.8 | 1087.3 |

The exact function's remaining cost is the backend's code of the whole iteration (4.15): loads of every word
it reads, stores of the 188 words it writes, and the coefficient words it computes and stores again.

**Not built, with the reason.**

- *Records for the routine's loads and stores.* The exact iteration is the backend's whole-iteration code: it
  loads every word it reads and stores every word it writes, one at a time (4.15, about 290 cycles of pure
  loads and 95 of plain stores a fire). Moving those words into the engine's layout does not pair the
  backend's loads and stores; that needs long-word or SIMD stores in the backend's code of the exact
  iteration. Records do help the hot path's layout (4.17).
- *Broadcast single-word table entries* (36 of trk's 64 objects have the same word in both lanes). The engine
  gives every object a lane pair (`obj_words = lanes`) and broadcasts only through I1/I9; one word per such
  object needs a per-object width in the engine's layout, its setup words and broadcast chains, a change to
  the hot schedule's address registers. With resident words it saves the stores of the moving ones, about
  13 stores a fire; it stays open until the routine's other costs are down.
- *The stores through DAG2.* Each store to the kernel's instance in the exact iteration is `PM(n, I8)` and
  costs 2 cycles (204 cycles a fire before this change); the backend's choice of the instance pointer's
  register is the backend's open point and not changed here.

### 4.17 The hot words as a record of the kernel's instance (REQ-TC-900, 2026-12-14)

The kernel reads and writes the instance words of the hot path at the front end's offsets (region `INST`,
`stream step=0 bus=dm`): trk's 24 objects spread over words 11..220. Each needs an index register of its own or
an offset a compute instruction cannot encode, with five DM index registers; the engine (REQ-TC-899) reports
trk's call-guard description 16 to 19 registers short and falls back to a serial kernel.

With `SIR_CLOCK_RECORD=1` (`sir::clock::Guard::record`) and the kernel's instance in the reserve (4.16) the
description declares those words as a record, `region REC record bus=dm` with one object `REC.w<k>` per
instance object; the engine orders a record by first access, so the accesses share pointer chains with unit
steps and short offsets. The bound block copies the words into the kernel's instance before every call and back
after it (before the shadows); the exact iteration reads and writes them there (`bind::redirect`), so a fire
during a call sees the kernel's words; the routine passes the program's instance as the kernel's less its
place. The object of a single word is a lane pair whose lane y word nothing reads, so its one-lane store (two
instructions) becomes a pair store (one). A description in which a word would belong to two objects keeps the
instance. The form is general: it uses no fact of trk, and pairs any two words of a lane pair.

**Measured on the engine** (REQ-TC-899; the call-guard descriptions of trk, `trk_force_r` with forced
levels and `frz_call` with frozen ones, and their record form as `kdesc::as_record` writes it; same bounds on
both CPUs):

| description | II bound, instance | II bound, record | instructions with no other access |
|---|---:|---:|---:|
| `trk_force_r` | 79 (buses) | 72 (compute; buses 69) | 26 -> 6 |
| `frz_call` | 112 (buses) | 100 (buses; compute 98) | 34 -> 10 |

The pair stores of single words take the one-lane stores' second instructions out of the bus bound. With the
instance, the engine's exact phase reported `trk_force_r` 16 index registers short at II 90 and the kernel
fell back to the serial schedule (II 288); with the record no addressing shortfall is reported at II 72..81,
where the exact phase spends its effort (`SIR_CLOCK_EXACT=300000`) without a schedule within the run. The
record form is checked bit-exact in the simulator on both CPUs (call and exit guard, two instances, an init
between calls, a fallback call with an event); trk's cycles with the record wait for a schedule from the
engine.

**Open.** The record stays on the DM bus: an engine-chosen PM part needs per-instance memory in another
memory block (a DM and a PM access to one block in one cycle stall), and the program's instance is one DM
object. A front end could give a second reserve in program memory per instance; the description would then
say `bus=any`. Built in 4.18.

### 4.18 A part of the kernel's instance in program memory (REQ-TC-930, REQ-TC-931, 2026-12-14)

The engine's PM bus reaches memory in another block than the instance's (DAG2, `.pmdata`); a kernel whose
record or table words it puts there has an instance with a part in program memory (REQ-TC-882: word 0 of the
DM part holds that part's address). Until now the bound loop took no such kernel (`synth_dm` described the
tables again on DM, the record was `bus=dm`), because the program's instance is one DM object and the
kernel's instance has to be per instance, never static.

**The front end gives a second reserve.** `reserve %k OFF WORDS pm AT N` (sir text, `sir::PmReserve`):
word `AT` of the object, not one of the reserve's, holds the address of N words of program memory that are
the compiler's for this object alone. The environment writes word `AT` before the first call of a function
that states the fact on the object; nothing writes it after that. The design is a pointer word, not a fixed
relation between the two blocks (the part at the instance's address plus a constant): a pointer works for an
instance wherever the environment places it (static, in an array, in a block it allocates), needs nothing of
the linker and costs one load per call. sharc-faust `--reserve-pm N` (with `--reserve`): the DSP struct
gets one word more after the reserve; `NAME_h.c` gets `NAME_RESERVE_PM` and `reservePmNAME(&dsp, block)`,
which the environment calls before `init` with a block of its own per instance (`float __pm block[..]`,
placed by sharc-ld in `.pmdata` as any PM object); the bench harness does that. So the linker places the
part per instance as the program declares it; nothing about it is static in the compiler's code.

**The survey** (`sir::clock::resident`) keeps the part while the facts agree, `AT` is outside the reserve
and no function that states the fact stores word `AT` or passes out its address where the survey can see the
word (an `init` function's stores count here). As for the reserve's own words, the fact is the front end's
word for the rest: a store at a word the survey cannot tell (Faust's `instanceClear` clears its arrays in
loops) is the fact's to rule out. `pm_room` and `take_pm` hand out the part's words as `room` and `take` do
the reserve's.

**Binding.** With a part, the description puts the record and the table on either bus (`region REC record
bus=any`, `region TAB table bus=any`; `kdesc::Buses`), so the engine chooses: a record one bus for all its
objects, a table per access (what `crates/sharc-ksyn` supports today, docs/design/ksyn.md). The maker takes a
kernel whose PM part fits the part's room and whose DM part fits the reserve; else it describes both on DM
again, as before. The bound block loads the part's address from word `AT`, adds the kernel's place in it and
stores that in word 0 of the kernel's instance, then stores the table words, zeroes the state words and copies
the record words of each part. The exact iteration finds the part the same way, for the table words it
stores again and the record words it reads and writes (`bind::redirect`). `SIR_CLOCK_PM=1`
(`sir::clock::Guard::pm`) puts the record and the table on PM (for tests and measurements).

**Checked** in the simulator on both CPUs (`clockk_sim.rs` `pm_parts_match_the_interpreter`): the resident
program of 4.16 with a part of 64 words per instance in program memory, the record and table on either bus and
forced to PM, call and exit guard: the same words as the interpreter.

**Measured on the engine** (bounds of `sharc-ksyn`; the descriptions of 4.17 with the record on either bus):

| description | II bound, record on DM (4.17) | record on either bus | constructive core (serial layer), either bus |
|---|---:|---:|---:|
| `trk_force_r` | 72 (compute; buses 69) | 72 (compute; buses 69) | 268 |
| `frz_call` | 100 (buses; compute 98) | 100 (buses; compute 98) | 371 |

The bounds do not fall. The limit is the PM bus itself: a PM data access meets the instruction fetch of a
later instruction, and the conflict cache holds 32 of them per iteration (REQ-TC-894); each one more stalls
a cycle. The tables' loads (47 and 67 of them) already fill those 32 on PM, so the record on PM takes PM
slots the tables had: of 95 (122) accesses 32 can be on PM, so 63 (90) on DM, plus 6 (10) instructions
with no other access. For the same reason a choice of bus per record object (the engine has one per
region, and per access for tables) would not lower these bounds. The part pays for a kernel whose tables
have fewer PM accesses than the cache holds.

**Broadcast register (REQ-TC-932).** A first measurement gave 68 and 99 on either bus, and the
constructive core found no schedule for them (trk in the simulator: "core: no schedule" from 98 up). The
engine gave each bus's one broadcast index register (I1 on DM, I9 on PM) to the region with most
broadcast loads among the regions *fixed* on that bus; the record on either bus did not contend, so the
input stream kept I1 and the record, once placed on DM, had its broadcast loads on I1 too. Now a region
on either bus that is no table contends on both buses: the record (10 and 13 broadcast loads) keeps the
register, the stream's one broadcast load goes through a register transfer as with the record on DM, and
the bounds and core results above follow. `sharc-ksyn` `ir::broadcast_via`.

**Open.** trk's schedule at II near 72 / 100 (the engine's search, as in 4.17); the PM conflict cache is
the bus limit of these descriptions, so a lower bus bound needs fewer accesses (record words kept in
registers across iterations) rather than another bus. A record on either bus that the schedule puts on
PM, beside a fixed region on PM with more broadcast loads, would still share I9; the descriptions here
have none.

### 4.19 Where the frozen descriptions' floor comes from, and values computed at the edges (REQ-TC-933, REQ-TC-934, REQ-TC-936, 2026-12-14)

The engine's bound (`sharc-ksyn`, "ii bound" line, the same on both CPUs) of trk's call-guard and exit-guard
descriptions with frozen levels (4.14, record form 4.17) is 98 / 100, against 75 with the levels forced and 72 for
the hand-written `trk_force_r_rec`. Compute bounds them: the bound is the multifunction ALU operations plus the
single-field operations plus the instructions alone (`66 mul, 88 ALU, 6 single, 4 alone` = 98); the buses give 97
(52 record accesses on DM, 67 table loads of which 32 may be on PM, 10 instructions without an access), 100 with the
call guard's `keep`.

**Accounting** (frozen exit description against the hand-written one, 22 ALU operations more):

| what | ALU | produced by |
|---|---:|---|
| a second compare in each band's crossing row: `max(a*z - b*e, z' - K)` instead of `a*z - b*e + K` | 3 | the row's two compares (4.9: a row keeps every compare); also in the forced description (69 = 66 + 3) |
| the envelope level's flip test `s*E - t` | 1 | `table::flip`, one side changes at edges only |
| three share-of-envelope flip tests `s*p - s*q + off` | 6 | `table::flip`, both sides vary; the offset makes a test quiet while it does not matter |
| three counter flip tests `t - s*float(n)` | 3 (+3 `floatby`) | `table::flip` on a compare of a counter |
| the fold over 10 tests per lane instead of 4 | 6 | `kdesc::fold` |

And outside the ALU count: the two frozen latches of the output (`fRec0`, word 51; and word 52), each a broadcast
record load, a `copy` and an `isel` (`freeze::frozen`, "any other select"), and the output's clamp
`min(fConst1, max(fConst2, fRec0))`, two ALU operations on values that change at edges only (in the forced
description too: `fmax T35 T36`). The call guard's description loaded words 83, 155 and 212 twice: once for the
words its routine needs (`keep`) and once for the tests (`kdesc::describe` made the kept loads first and did not
record them).

**Values that change at edges only** (`SIR_CLOCK_HOIST=1`, `sir::clock::Guard::hoist`; on whenever the master switch is since 2026-12-15, 4.25;
`sir::clock::hoist`). A stored or output value whose largest parts are built from constants, values from before the
loop, words the hot path does not store and carried words has one value between two edges: such a part becomes a
carried word, computed where the frozen words are (before the loop and after every exact iteration) and read as one
table word. No operation changes and no new compare appears, so the values are the same bits.

**Frozen latches.** With the same switch, a select whose condition is frozen, one of whose arms is the word that the
select is the next value of and whose other arm changes at edges only is the carried word `select(W, a, x)` with `x`
the word as it is at the edge (`freeze::latch`). Between two edges `W` and `a` hold, so the select is idempotent: the
first hot iteration gives `select(W, a, x)` and every later one gives that value again. The word is still stored
every iteration: after an exact iteration it holds the exact value, which may differ from the carried one, and a
loop that ends right after an edge must leave that value (dropping the store needs a flag that says whether a hot
iteration ran since the edge, which the kernel's fire and exit code would have to provide; not built). The latch's
load, `copy` and select go, and an operation of it that changes at edges only (trk's clamp) becomes a carried word
too.

**One load for a kept word.** With hoisting the description makes the tests' loads before the words the call guard
keeps, so a kept word a test loads is kept from that load.

**Bounds** (`sharc-ksyn` "ii bound", identical on adsp-2146x and adsp-2156x):

| description | before | `SIR_CLOCK_HOIST=1` |
|---|---:|---:|
| frozen, exit guard | 98 (compute; buses 97) | 92 (compute 66 / 86 / 4 / 2; buses 86) |
| frozen, call guard | 98 (compute; buses 97) | 92 (compute; buses 86) |
| frozen, call guard with `keep` | 100 (buses; compute 98) | 92 (compute; buses 87) |
| forced, call guard | 75 (compute; buses 69) | 73 (compute 55 / 67 / 4 / 2; buses 67) |

**Rejected or open** (bounds measured on hand-edited descriptions):

- *Counter deadlines.* The three counter flip tests as one integer test of a carried deadline word (`K - n`, joined
  by an integer minimum after the lane fold) would take the frozen bound to about 85; dropping the counters'
  per-sample updates as well (the kernel runs to the earliest deadline and the counters are brought up to date at a
  fire and at the end) to about 82. The first is a change of the plan, the fold and the SIR guard; the second needs
  the kernel's trip count and fire code, the shim and the exact iteration to know how many iterations ran.
- *Plain loads of single record words* (both lane words written): the bound falls by at most 1 (the input stream
  gets the broadcast register back); it may matter for the engine's addressing, not for the bound.
- *Pairing singleton tests or the non-adjacent pair of envelope words 24 / 214:* SHARC has no lane merge without
  memory; with the merges the bound rises (by 6 to 10).
- *Factoring the flip test as `s * (p - q)`:* saves multiplies only, which do not bound these descriptions.
- What stays above the forced description after all of the above is the four float flip tests of the levels (the
  envelope level and the three shares, 11 compute slots with their fold steps): the cost of freezing instead of
  forcing.

### 4.20 Counter deadlines (REQ-TC-935, 2026-12-14)

Designed and implemented by Gemini 4 Neon under the clocking agent's direction; reviewed, measured and integrated by
the agent. With `SIR_CLOCK_DEADLINE=1` (`sir::clock::Guard::deadline`; on whenever the master switch is since 2026-12-15, 4.25; `sir::clock::deadline`), a
guessed ordered float compare one of whose sides is `float(n)` of an `i32` counter whose hot next value is `n + 1`
and whose other side `P` changes at edges only gets no flip test. At each edge the planner computes, per such
compare, the number `J` of hot iterations in `[0, 2^24]` over which the compare keeps its guess: from
`T = trunc(P)`, `J = max(0, min(T - 1 - c, u))` while the compare stays false as the counter rises, and `u` (or 0)
once it is past (`u = min(2^24, 2^24 - c)` keeps `c + j` exact in `f32`); a NaN `P`, a `P` or counter beyond
`2^24`, or the compare's mode being off give 0, `u` or `2^24` as the obligation allows. All stepping counters
advance together, so one carried word per counter `K = c + 1 + min J` covers every such compare, and the hot path
leaves when `K - next <= 0` (32-bit wrapping cancels `c`). The kernel description joins `dl = isub K n` to the lane
fold with an `imin` before the swap.

Nothing is trusted: each of the eight shapes (`<`, `<=`, `>`, `>=`, counter on either side) has one obligation over
all `(c, P, guess, on, j)`: `0 <= J <= 2^24` and `1 <= j <= J && on ==> (float(c + j) CMP P) == guess`. For it the
SMT obligations encode `conv i32 -> f32` (round to nearest even) and `conv f32 -> i32` (SHARC truncation, overflow
and NaN as all ones) bit-exactly instead of as uninterpreted functions; no existing obligation uses `conv`, so the
ledger's encoding version stays. The fold's deadline step has two integer obligations of its own. A compare whose
obligation is not discharged keeps its flip test.

trk: the three counter flip tests (`t - s*float(n)`, a multiply, a `floatby` and a subtract each, plus their fold
steps) become one `isub` and one `imin`: frozen descriptions 92 -> 85 on both CPUs (compute 63 / 77 / 6 / 2;
buses 78, 79 with `keep`). Not built: lazy counters (drop the counters' own per-sample update and bring them up to
date at a fire and at the end; about 82), which needs the kernel's trip count, its fire code and the shim.

### 4.21 What a fire costs, and the fast fire path (REQ-TC-951..956, 2026-12-14)

Designed and implemented by Gemini 4 Neon under the fire agent's direction; measured, reviewed and integrated by
the agent. trk with frozen levels and the exit guard (4.14, `--reserve 256`), per entry of the routine on the bench
(256 samples, 11 fires, 4.3 %) and the held tone (4096 samples, 150 fires, 3.7 %); simulator profile per
instruction:

| part a fire (adsp-2146x / adsp-2156x) | bench | held tone |
|---|---:|---:|
| the shim | 68 / 84 | 68 / 84 |
| the exact function | 1087 / 1129 | 1084 / 1103 |
| fires a sample (cycles a sample of the 433.4 / 507.8 bench) | 49.6 / 52.1 | 42.2 / 43.5 |

The hot kernel itself (the serial schedule) is 370.1 / 441.7 cycles a sample, so a fire is a ninth of the bench.
Of the exact function's 1087 cycles (adsp-2146x): 266 of pure loads, 173 of pure stores, 119 of branches (42
taken, the event blocks of the bands), about 514 of compute, and 356 of them the refill of the table words
(`Cx::fill`: every value first, then 63 stores, 21 spills, nine words stored twice). The copy of the loop's blocks
also stores every shadow word (115 cycles), runs each band's event block behind its own test and computes the
event values twice. The PM-bus stores of 4.16 are gone since the instance is resident. The shim pushed five
caller-saved DAG registers and the circular B, I, L registers through R0, two instructions each.

**The fast fire path** (`SIR_CLOCK_FAST_FIRE=1`, `sir::clock::Guard::fast_fire`; on whenever the master switch is since 2026-12-15, 4.25;
`sir::clock::fire`, `sharc-cc` `clockk_shim`):

- *The exact iteration from the equations* (REQ-TC-952, exit guard): the iteration is computed from the lifted,
  hash-consed equations instead of a copy of the blocks. Shadow words are not stored (the bound block sets them
  from their homes after the call, as before); a select nested under the condition of an enclosing select is
  specialised to its arm, so duplicated event values merge; held words that share a guard form a group computed
  only when the guard holds (a word guarded by a product with a group's guard as a factor joins that group), groups
  are staged by what they read, and a stage with several groups tests the or of their guards once. Values are
  emitted next to their stores, and a word's earlier value is kept only where a later store overwrites it: the
  first version kept values across stages and the backend spilled 90 frame words, which ate every saving (1087 ->
  1086). Float operations keep their order and operands. Integer division or remainder keeps the copy.
- *Short-circuited ors of gated terms* (REQ-TC-953): an integer or whose terms are zero when a cheap integer factor
  is (mode products, a select of a value or zero) tests the factors first; on most fires no band is in its mode.
- *The refill as it is computed* (REQ-TC-954): each table word the iteration may change is stored once, as it is
  computed; a group of single-case coefficient words with one mode condition is skipped when the condition does
  not hold and a word of the group whose two values differ in every bit pattern already holds its off value (every
  fill writes a whole group for one mode state, so that word tells the group's).
- *The rest of a call guard* (REQ-TC-955) keeps the copy of the blocks without the shadow stores it does not read
  again.
- *The shim* (REQ-TC-956) saves only the caller-saved DAG registers the kernel's chains, pointers and loaded modify
  registers use, sets constant circular lengths again from their constants, and moves DAG1 registers through a free
  DAG2 register in one instruction each.

Not chosen: lowering the routine through the engine's routine backend (`rgen`, `ralloc`, `remit`; ksyn.md 3.4).
It emits SISD code, one operation an instruction, without multifunction or SIMD packing and without spilling; the
backend's code of the exact function packs 62 compute-and-memory, 40 dual-compute and 112 SIMD instructions a
fire, so the routine backend would be slower on the body whatever it saves at the call. Branch-free selects for the
event blocks would run every band's division on every fire.

**trk** (cycles a sample adsp-2146x / adsp-2156x, one run each; every hash today's: 5e6318e4, 008d70a0):

| run | before | fast fire | a fire before | a fire with fast fire |
|---|---:|---:|---:|---:|
| bench (256) | 433.4 / 507.8 | 411.8 / 485.4 | 1155 / 1213 | 651 / 692 |
| held tone (4096) | 425.4 / 498.3 | 414.0 / 487.6 | 1152 / 1187 | 839 / 893 |

(a fire: shim and exact function.) The hot kernel is unchanged, so the factory WCET (the always-fire cost, 4.15)
does not rise; with the setting off every listing is today's. The next costs of a fire are the iteration's own
loads and stores (the exact function still loads every word it reads and stores every word it writes), and the
held tone's more frequent mode work (more bands armed on a fire). The interface to the exact iteration has room for
further arguments after the frame pointer (an elapsed iteration count and a committed flag for lazy counters, 4.20).

### 4.22 Lazy counters (REQ-TC-937..942, 2026-12-15)

Designed and implemented by Gemini 4 Neon under the clocking agent's direction; measured, reviewed and integrated by
the agent. This is the lazy form of section 2.3 (X4) and the step left open at the end of 4.20. With counter deadlines
(4.20) trk's frozen descriptions still load, increment and store three counters every sample, test `K - n` and store
the frozen latch's carried value (4.19); their only use in the hot path is the deadline test and their own stores.

**The mechanism** (`SIR_CLOCK_LAZY=1`, `sir::clock::Guard::lazy`; on whenever the master switch is since 2026-12-15, 4.25; `sir::clock::lazy`):

- *A budget instead of a deadline test.* The planner carries `D = min J` (the least number of hot iterations over
  which every counter compare keeps its guess, 4.20) as an integer table word, computed at the edges. The hot body
  has no deadline test; the kernel runs at most `D` hot iterations from an entry or re-entry and then runs the
  exact iteration for the next one (a **forced fire**), which is always correct.
- *Lazy counters.* A stepping `i32` counter whose old and next values no other hot value reads (rule over the lifted
  equations, not names) loses its load, add and store in the hot path.
- *Lazy latches.* A frozen latch whose old value no other hot value reads loses its per-sample store.
- *Elapsed.* The kernel keeps in a word of its instance the hot iterations since the entry or the last fire; it is
  zero at entry and after every fire, so the fire code of an always firing guard stores nothing. The exact
  iteration reads it through its kernel pointer (no new argument; the shims are unchanged), brings each lazy counter
  forward (`c + elapsed`, fused into the iteration's own `+ 1` when the iteration stores the counter on every path)
  and sets each lazy latch to its carried value when `elapsed > 0` (before its first read, or on the else arm of the
  one group that overwrites it). The kernel returns the last segment's count in R0; the bound block commits the
  same way after the call and decrements a resident budget word (a fallback run of the loop marks the resident
  table dirty, so the budget is computed again).

**The kernel description** (ksyn.md 3.6): `guard exit|call SYM if ... writes ... budget TAB.OBJ` (or `elapsed`
alone). The entry (`dispatch`) loads the budget, runs `seg = min(left, max(D, 0))` iterations through the usual
`one` / `fewM` / loop entries and keeps `left - seg`; each fire code adds it back to the iterations left; at a
segment's natural end with iterations left the forced fire runs the routine and re-enters. A tracked call guard
leaves the loop on a fire as an exit guard does. Table words the loop never loads (the budget, the latch's carried
value) go to a DM block of their own, so the table's circular length is unchanged. A description without the
clause is read, scheduled and emitted as before.

**Nothing trusted.** Obligations in the ledger (REQ-TC-938): `counter_step` (`c + 0 = c`, `(c + e) + 1 = c + (e + 1)`
wrapping, so `e` steps of `+1` are one add), `budget_min` (the min of horizons in `[0, 2^24]` stays in range and
below each), `budget_sub` (`D - e` after a call keeps every later hot step inside the proved horizon), and `latch`
for f32, i32 and u32 with either arm order (idempotent select; the commit is the latch after a hot iteration and the
old word otherwise, bit for bit). A word whose obligation is not discharged keeps its update. The engine's validator
runs budgeted kernels against the description's meaning with a budget (`symref`): budgets 0, the count, one less,
refills by the routine, forced and guard fires from every site, the elapsed word at every call and at the return and
the returned count; nine mutations of the entry and fire code are refused on both CPUs (REQ-TC-941).

**trk** (frozen levels, hoist, deadlines, fast fire, exit guard; `sharc-ksyn` "ii bound", identical on both CPUs):

| description | deadlines (4.20) | lazy |
|---|---:|---:|
| frozen, exit guard | 85 (compute 63 / 77 / 6 / 2; buses 78) | 80 (compute 63 / 77 / 1 / 2; buses 68) |
| frozen, call guard | 85 | 80 |

The engine's serial schedule (`SIR_CLOCK_CORE=2`, the kernel the bench runs): 308 -> 284 (adsp-2146x), 380 -> 355
(adsp-2156x) cycles an iteration; its always-fire path 287 -> 281 and 360 -> 352.

Simulator, cycles a sample adsp-2146x / adsp-2156x, one run each; every hash today's (5e6318e4, 008d70a0):

| run | before | lazy |
|---|---:|---:|
| bench (256, 11 fires) | 377.9 / 453.9 | 355.1 / 430.4 |
| held tone (4096, 150 fires) | 387.1 / 463.1 | 363.8 / 439.2 |
| every sample fires (`SIR_CLOCK_FIRE=1`, the factory WCET) | 1099.0 / 1202.2 | 1087.6 / 1196.6 |

A fire costs about what it did (exact function 826 -> 824 cycles on the adsp-2146x bench, shim 39 -> 39). The first
version passed `elapsed` as a stack argument and committed in a block of its own at the exact function's entry: the
always firing run rose (1099.0 -> 1103.0, 1202.2 -> 1224.9; on adsp-2156x the entry block held the nine callee-saved
saves without compute to pair with, and took a branch), so the word moved into the kernel's instance and the commit
into the iteration.

Not chosen: keeping one counter as the iteration index and deriving the others from it (no engine change, but the
deadline test stays in the loop; estimated 83). Open: what stays above the forced description (75) is the four
float flip tests of the levels (4.19).

### 4.23 Skew pairs in the kernel description (REQ-TC-985..989, 2026-12-16)

Designed and implemented by Gemini 4 Neon under the agent lanes1's direction; reviewed, measured and integrated by
the agent. This builds what 4.6 left open: the description, the ends and the fire of a kernel with a skew pair.

**The mechanism** (`SIR_CLOCK_SKEW=1`, off by default; record form and exit guard only; `kdesc.rs`, `lanes.rs`,
`split.rs`, `bind.rs`):

- *What runs ahead* (`Lanes::ahead_closure`). The leading unit of the pair and every single unit computed only from
  it, stream samples, constants and words the loop never stores (trk: the input high-pass, unit 0, and the shared
  tail of its output, n26..n32). No coefficient word, no word stored in the hot path, no counter.
- *Lanes.* The partner (trk: band E's first stage) runs in lane x for iteration k, the closure in lane y for k + 1.
  An ahead word shares a record object with a partner's home word (`REC.w198 = (w198(k), w15 ahead)`); the home
  words are stored after the guard with `swap`. A single unit that reads the partner's lane-x value gets it by an
  exact lane broadcast (`swap`, then `fsel.ne` on the lane test), not by a select per merge.
- *The ends.* The bound block runs A(0) before the call, calls the kernel for N - 1 iterations and runs the loop's
  own last iteration; a block shorter than two samples takes the loop. A fire in iteration k runs the exact
  iteration and then A(k + 1) (also after the fast fire path). The kernel reads sample k + 1 in iteration k, after
  the guard, so no path reads past the block; the overlap check covers the whole block as before.
- *The split* (`Split::for_skew`): the closure writes the ahead words and hands its values to the rest; `holds`
  proves that A then C is the exact iteration bit for bit. On trk every consumer of the high-pass reads it through
  n32, so the split holds by identity (no obligation, no ledger entry).
- *The resident table.* The loop's last iteration may change words the table fill reads. The bound block keeps a
  snapshot of those words (10 on trk: mode, held and latch words) and marks the table dirty only if one differs
  afterwards; a stepping deadline counter is compared with its value plus the iterations run. A word the fill reads
  that cannot be found falls back to marking the table dirty.
- *Lazy counters.* Declined for a plan with lazy counters (record form and lazy counters disagree on main already:
  bench 914149c1, tone 12083ee8 without skew); `SIR_CLOCK_SKEW_LAZY=1` measures it anyway.
- `SIR_CLOCK_SKEW=2`: the sample of iteration k + 2 pre-merged with the shared tail's output in a record word,
  so the pair's first operand is one load (tail 2, two loop iterations at the end).

**trk** (`sharc-ksyn` "ii bound", identical on both CPUs; statements mul / ALU / single / alone; buses):

| description | no lazy counters | lazy (`SIR_CLOCK_SKEW_LAZY=1`) |
|---|---:|---:|
| record form, exit guard (today) | 85 (63 / 77 / 6 / 2; 78) | 80 (63 / 77 / 1 / 2; 68) |
| skew, tail 1 | 83 (57 / 71 / 7 / 3; 80) | 78 (57 / 71 / 2 / 3; 70) |
| skew, tail 2 (`SIR_CLOCK_SKEW=2`) | 81 (57 / 71 / 7 / 3; 81) | 76 (57 / 71 / 2 / 3; 71) |

The pair saves 6 multiplies and 6 ALU statements; the broadcast costs one single-field statement and one alone.
The swing times do not schedule trk's description, with or without skew (standalone `KSYN_SWING=1 KSYN_CHAINS=1`,
lazy form, both CPUs: every II from the bound to the bound + 40 fails; the pair floor starts at 78 / 77 for tail 2
against 83 / 82 today), so the engine falls back to the serial schedule: 308 -> 305 (adsp-2146x), 380 -> 378
(adsp-2156x) cycles an iteration for tail 1 without lazy counters; 284 -> 264 and 355 -> 337 for tail 2 with them.

Simulator, record form, no lazy counters, serial schedule, fast fire, cycles a sample adsp-2146x / adsp-2156x; every
hash today's (5e6318e4, 008d70a0):

| run | today | skew, tail 1 | skew, tail 2 |
|---|---:|---:|---:|
| bench (256) | 376.2 / 453.4 | 381.4 / 458.2 | 388.4 / - |
| held tone (4096) | 385.2 / 462.2 | 389.4 / 465.9 | 396.2 / - |
| kernel a sample (bench) | 310.8 / 383.5 | 298.2 / 369.1 | 291.4 / - |
| bound block a sample (bench) | 24.7 / 26.5 | 41.6 / 45.0 | 55.5 / - |

The kernel gets cheaper, the bound block costs more: about 540 cycles a call of 32 samples (A(0), the loop's own
last iteration in compiled code, the snapshot) against about 400 saved in the kernel. A fire costs 18 cycles more
(A(k + 1)). At the hand loop's II the same ends would cost about 17 cycles a sample, more than the pair saves, so a
skew pair pays only when the last iteration runs inside the kernel: an epilogue pass that runs C(N - 1) without A's
loads and stores (an engine change, not made here).

What still separates the description from the hand loop (II 64 / 70): the second stage of band E and the shared
tail stay single (6 + 6, 3 + 3 statements); the two envelopes on words 24 and 214 are not neighbours (1 multiply
and 2 ALU statements if paired); the frozen levels' float flip tests and their fold (24 ALU, 13 multiplies before
the guard, 4.19); 51 table loads against 32 PM accesses without stalls. With lazy counters the buses (70) are
below compute (78); without them they tie at about 80.

### 4.24 Sliced fires (REQ-TC-957..959, REQ-TC-980..984, 2026-12-16)

Designed and implemented by Gemini 4 Neon under the fire agent's direction; measured, reviewed and integrated by
the agent. With deadlines and lazy counters (4.20, 4.22) a trk fire cost more than the fast fire path's first
measure (4.21: 651 cycles of exact function on the adsp-2146x bench; now 824): the refill computed the budget
`D = min J` over all five band horizons and every row coefficient select on every fire.

**Where a fire went** (adsp-2146x, cycles a fire, bench / held tone; simulator profile per block of
`_ckcomputetrk_1_exact`, before):

| part | bench | held tone |
|---|---:|---:|
| the shim | 39 | 38 |
| hot iteration recomputed, five crossing tests (the exit guard postpones the kernel's stores) | 313 | 319 |
| the five bands' group tests | 25 | 20 |
| event groups (about 95 a band group run) | 60 | 52 |
| lazy commits and the or of the mode words | 36 | 45 |
| frozen levels recomputed while a mode is on | 0 | 174 |
| the refill: budget over five horizons, row coefficient selects | 327 | 325 |
| output, epilogue and the rest | 63 | 22 |

Fires on the bench: 11 (9 guard, 2 forced by the budget); seven with a band event, four only a hysteresis arm
switch. Held tone: 150 (143 guard, 7 forced), 75 with a band event, 135 with a band in its mode. Lazy counters did
not grow the fire (the exact function without them is 1423 instructions against 1430); the 4.21 build had neither
deadlines nor the budget, so its refill had no horizons to compute.

**The mechanism** (`SIR_CLOCK_SLICE=1`, `sir::clock::Guard::slice`; takes effect with the fast fire path only; off
by default; `sir::clock::fire::{slice, budget, fill}`):

- *A change mask proved from the equations* (REQ-TC-958). Each guarded group of the exact iteration is a bit of a
  run-time event mask (at most 30; a group past them has no bit and its words are refilled on every fire). For each
  instance word the planner finds the least set of bits under which the word's next value can differ from its old
  one: the lifted equations with a group's guard false are specialised (the group's words become their old values)
  and compared as hash-consed nodes. A table word, coefficient or sentinel group is refilled only when its sources'
  bits meet the event mask; a word that cannot be classified is refilled every time. The invariant the refill keeps:
  at every entry of the exact function each table word holds its value for the state the iteration starts from;
  the setup and the resident refill on dirty establish it, every fire keeps it.
- *The budget per horizon* (REQ-TC-959). An epoch word `E` and one deadline word `T_i` a counter horizon sit after
  the kernel's words in its instance (after the dirty word when resident), so the hot loop and the kernel
  description are unchanged; `h_i = T_i - E`. A fire steps `E` by the elapsed count and computes again only the
  horizons whose bits are set. Obligations `epoch_sub` and `horizon_step` in the ledger next to `budget_min` and
  `budget_sub`; a horizon without a discharged obligation is computed on every fire.
- *Modes off* (REQ-TC-980). The integer mode words whose zero leaves a set of coefficients, latches and sentinel
  groups unchanged (shown the same way) are or-ed once; while they were and stay zero that work is skipped.
- *Reuse under proved laws* (REQ-TC-981). A refilled word takes a node the iteration already computed when the two
  agree after canonicalisation by zero identities (sub, add, or, xor), zero absorption (mul, and), nested selects
  with a zero arm and the commutativity and association of integer or and mul, each an obligation in the ledger.
  Float operations keep their order and operands.
- *Sentinel groups behind one test* (REQ-TC-982), *a no-event return* (REQ-TC-983: the two-state switch groups are
  updated from mismatch words computed once, then the routine stores the stepped budget and returns when no event
  bit is set, no mode is on and the budget stays positive) and *the event work out of line* (REQ-TC-984: a function
  attribute set only here makes the block layout follow false edges, so the event-free path falls through).

**trk** (4.22's build plus `SIR_CLOCK_SLICE=1`; simulator, one run each, every hash today's, 5e6318e4 and
008d70a0). Cycles a sample, and the shim + exact function a fire, adsp-2146x / adsp-2156x:

| run | before | sliced |
|---|---:|---:|
| bench (256, 11 fires) | 355.1 / 430.4 | 347.7 / 423.2 |
| a bench fire | 39 + 824 / 60 + 858 | 39 + 646 / 60 + 685 |
| held tone (4096, 150 fires) | 363.8 / 439.2 | 360.6 / 436.0 |
| a tone fire | 38 + 957 / 60 + 987 | 38 + 860 / 60 + 883 |
| every sample fires (`SIR_CLOCK_FIRE=1`, the factory WCET) | 1087.6 / 1196.6 | 798.7 / 906.3 |
| a fire there | 36 + 746 / 56 + 763 | 36 + 457 / 56 + 473 |

After (adsp-2146x bench, cycles a fire): the hot iteration 313, lazy commits and the mode or 46, latches and the
switch check 47, crossings and horizons of the bands with an event about 100, the no-event return or the event
tail 8-20, taken branches 77. On the held tone the bands in their mode still run their sentinel and level blocks one
by one: 158 cycles a fire of branches.

Open: the hot iteration recomputed by the exit guard (313 cycles) is now half of a bench fire and wants the call
guard's rest form or the kernel's own values; on the held tone, the per-band branches want branch-free selects.

### 4.25 One master switch and the WCET-safe option (REQ-TC-943..949, 2026-12-15; on by default since 4.34)

The owner approved the design: the pipeline of 4.7-4.22 on by default for normal builds, and a compiler option that
keeps today's loops for factory and firmware builds, whose timing budget is the worst case (a fire on every sample,
4.15). The infrastructure landed first with the master switch, `SIR_CLOCK` with `SIR_CLOCK_KERNEL`, off by default
(decision of 2026-12-16: no kernel won yet); the flip, the two defaults set to 1 in `sir::clock::settings`, is done
in 4.34 (the owner's decision), with kept words and lazy shadows off by default there. The text of this section
below is as of the infrastructure, the master switch then off.

**The settings in one table** (REQ-TC-943). `sir::clock::settings::SETTINGS` (crates/sir/src/clock/settings.rs) lists
every `SIR_CLOCK*` setting with its default and what it does; `sir::clock` and `sharc_cc::clockk` read each one
through `settings::value`, `on`, `not_off` or `number`, and no default is written anywhere else. A setting may have
its own default on a CPU (`Setting::cpu`, REQ-TC-1180: `SIR_CLOCK_UNPIN`, 4.38, and code-generation switches below); code that knows the CPU
it compiles for reads it with `settings::value_on` or `number_on`. A variable of the
environment overrides its default; `=0` turns a stage off. The engine's budget stays an effort (attempts, stages,
spill rounds, the core), never a time, so a kernel does not depend on the machine. Diagnostics and files
(`SIR_CLOCK_TRACE`, `SIR_CLOCK_DUMP`, `SIR_CLOCK_KSD`, `SIR_CLOCK_KSD_DIR`, `SIR_CLOCK_CACHE`) are not in the table;
`SIR_CLOCK_CACHE` names the kernel search cache file (`0` none; the per-user file without it, below).

| setting | before | default now | what |
|---|---|---|---|
| `SIR_CLOCK` | off | on (4.34) | the pass in the pipeline; the master switch |
| `SIR_CLOCK_KERNEL` | off | on (4.34) | clocked loops bound to kernels (4.7); without a kernel the loop stays as it is |
| `SIR_CLOCK_GUARD` | call | `call` (4.31; `exit` from 4.25 to 4.30) | the call guard (4.8); `exit` the exit guard (4.7) |
| `SIR_CLOCK_FORCE` | off | on | rows of an active mode forced (4.9; the freeze needs it) |
| `SIR_CLOCK_FREEZE` | off | on | frozen levels (4.14) |
| `SIR_CLOCK_HOIST` | off | on | edge values computed at the edges (4.19) |
| `SIR_CLOCK_DEADLINE` | off | on | counter deadlines (4.20) |
| `SIR_CLOCK_LAZY` | off | on | lazy counters and latches (4.22) |
| `SIR_CLOCK_FAST_FIRE` | off | on | the fast fire path (4.21) |
| `SIR_CLOCK_SLICE` | off | on | sliced fires (4.24; with the fast fire path) |
| `SIR_CLOCK_REST` | (new) | on | a call guard's rest from the equations, the shorter routine taken (4.28; with the fast fire path) |
| `SIR_CLOCK_WATCH` | (new) | on | resident table words read a shadow's home; words other code may change watched (4.28) |
| `SIR_CLOCK_COPYIN` | (new) | on | the record's words not cleared before the copy in (4.28) |
| `SIR_CLOCK_HOME` | (new) | off (4.34; on from 4.31 to 4.33) | the record's words kept in the kernel's instance from call to call (4.31) |
| `SIR_CLOCK_LAZY_SHADOWS` | (new) | off (4.34; on from 4.31 to 4.33) | the shadows stored before the code that may read them, not after every call (4.31) |
| `SIR_CLOCK_MODES` | (new) | 1 (4.37; 0 before) | one kernel per mode: 1 a second kernel without the level tests for the calls that start with no mode on; 2 that kernel alone, a measuring setting (4.33) |
| `SIR_CLOCK_AHEAD` | (new) | on | the quiet kernel's search started ahead, on the threads the first kernel's search leaves (ksyn.md 5.13); the kernels are the same either way |
| `SIR_CLOCK_EARLY` | (new) | on | the search for a kernel the cost decision's first compile asks for started there and then, beside the decision's compiles (ksyn.md 5.14); the kernels are the same either way |
| `SIR_CLOCK_CORE` | 0 | 2 | the engine's constructive core alone (ksyn.md 5.5) |
| `SIR_CLOCK_PRUNE` | (new) | on (4.31) | a test's compare of a word's previous value dropped where the hot iteration before implies it (4.32) |
| `SIR_CLOCK_PIN` | (new) | on (4.31) | float constants read by many statements pinned to registers in the kernel description (4.32) |
| `SIR_CLOCK_SWING` | off | on (4.31) | the core's times from the swing scheduler (off from 4.25 to 4.30: below) |
| `SIR_CLOCK_CHAINS` | off | on | index registers by the chains' steps |
| `SIR_CLOCK_GAIN` | on (II against the loop's sir count) | on (cost decision on the emitted code, below) | a kernel only when it beats the plain loop |
| `SIR_CLOCK_FIRE_RATE`, `SIR_CLOCK_FIRE_RATES`, `SIR_CLOCK_BLOCK` | (new) | `call` (one fire a call), none, 32 (4.27; were 125 per mille and 16) | the fire rate the decision assumes, per loop, samples a call |
| `SIR_CLOCK_UNPROFILED` | (new) | 2 | a kernel at the default rate kept only when every sample firing costs at most this many times the plain loop; `call`: no bound (4.30) |
| `SIR_CLOCK_RECORD` | off | on (4.31) | the hot path's instance words as a record (4.17) |
| `SIR_CLOCK_PM`, `_EXACT`, `_WARM`, `_CHOOSE`, `_LEVELS`, `_ROWS`, `_FIRE` | off | off | unchanged |
| `SIR_CLOCK_TF` | off | on (REQ-TC-902) | lane stores as one conditional store on the bit test flag (ksyn.md 5.5) |
| `SIR_CLOCK_TABLE`, `_ATTEMPTS`, `_STAGES`, `_SPILLS`, `_MIN_II` | on, 40, 3, 0, 0 | the same | unchanged |
| `SIR_CLOCK_WRITE_THROUGH` | (new) | on (REQ-TC-1174) | the record's words kept in the kernel's instance and written through after every call (4.40) |
| `SIR_CLOCK_PRESEARCH` | (new) | on | the gain decision weighs what it can before the search and skips the search of a loop it would refuse (4.35) |
| `SIR_CLOCK_LEAVE` | (new) | on | with `SIR_CLOCK_MODES=1`: the quiet kernel leaves after a fire that turns a mode on (4.36) |
| `SIR_CLOCK_LEAN_FIRE` | (new) | on | a re-entering kernel's exact iteration and the guard's shim save only what the routine writes (4.39) |
| `SIR_CLOCK_LEAN_CALL` | (new) | on (REQ-TC-1175) | a kernel does not save what every caller saves and no caller needs (4.41) |
| `SIR_CLOCK_UNPIN` | (new) | on for the adsp-2156x, off for the adsp-2146x (REQ-TC-1180) | each description also searched with its pinned constants loaded from the table, the shorter iteration kept (4.38) |
| `SIR_CLOCK_JOBS` | (new) | 4 | the threads of one compile: the engine's IIs (ksyn.md 5.8), the searches in the background (ksyn.md 5.13) and the compiles side by side (ksyn.md 5.14); the output is the same at any count |
| `SIR_CLOCK_EFFORT` | (new) | 6000 | the core's effort budget in millions of engine steps, 0 none (ksyn.md 5.8) |
| `SIR_CLOCK_SKEW`, `_SKEW_LAZY`, `_REGP`, `_DESCENT` | (new) | off | skew pairs (4.23), planned second loads (ksyn.md 5.9), the II descent (4.42) |

The rows below the master switch take effect when it is on. This is the configuration trk was measured with in 4.22 (`SIR_CLOCK_FORCE=1` is in its scripts: frozen levels are
told from edges by the force), with the engine's chain-step addressing, and with the gain decision
below.

**Code-generation switches** (REQ-TC-1334). `sir::clock::settings::CODEGEN` holds, in the same form, the switches
of code generation outside the clocking pipeline whose defaults may differ per CPU (the measurements are in
docs/perf.md). Each is on at `1`, and a variable of the environment overrides its default.

| switch | adsp-2146x | adsp-2156x | what |
|---|---|---|---|
| `SHARC_CC_COST_SIM`, `SHARC_CC_ROT_CLOSE`, `SHARC_CC_MODE_FILL`, `SHARC_CC_POSTMOD_PAST`, `SIR_SHARE_OFFSETS` | on | on | the simulator's terms in the estimate, close rotations, filled toggles, post-modify past pointer steps, shared tap offsets (REQ-TC-1335) |
| `SIR_STEADY_REENTRY` | on (REQ-TC-1372) | on (REQ-TC-1335) | steady copies entered after the first iterations |
| `SHARC_CC_IMM_FLOW`, `SIR_LOOP_TRIPS` | on | on | repeated immediates along the control flow, loop hints in the estimate (REQ-TC-1353) |
| `SHARC_CC_PM_ENTRY`, `SHARC_CC_WINDOW_LOOP` | on | off | first misses of cached PM-bus conflicts, loop-local index windows (REQ-TC-1372) |
| `SHARC_CC_PAR_FUNCS`, `SHARC_CC_PAR_ORDERS`, `SHARC_CC_PAR_TRIALS` | on | on | functions, the second register order and a variant choice's finishes compiled side by side on the threads of `SIR_CLOCK_JOBS`; the output is the same (REQ-TC-1390, REQ-TC-1392, REQ-TC-1394, ksyn.md 5.14) |
| `SHARC_CC_MUL_DIST`, `SHARC_CC_IMM_REUSE`, `SHARC_CC_COST_FIXUP` | off | off | REQ-TC-1333, REQ-TC-1350, REQ-TC-1352 |

The swing times (`SIR_CLOCK_SWING`) stayed off until 4.31 (which turns them on: the engine's tail rule of eba86f0e, REQ-TC-978, keeps the CALL out now): with them, then, the lazy call-guard kernel of `clockk_sim`
(`lazy_counters_and_forced_fires_match_the_interpreter`, "lazy-call") put its guard's `IF LE CALL` in the last
instruction of the loop on the 2156x, which sharc-as rejects (PRM 4-41: a CALL among a SHARC+ loop's last five
instructions); the engine's own tail rule (`Model::call_tail`) did not catch it (found 2026-12-16, main 9199095a;
`SIR_CLOCK_CORE=0` or `SIR_CLOCK_SWING=0` pass, `SIR_CLOCK_CHAINS=0` does not change it). trk gets the serial kernel
with or without them.

**Where it runs** (REQ-TC-944, REQ-TC-945). `sir::opt`'s clock step calls `sir::clock::pipeline`: nothing for a
function whose attributes say `wcet_safe` or `opt_size` (`FuncAttrs::clock`), whatever the settings say; else each
qualifying loop is bound to its kernel when the master switch is on, or, with `SIR_CLOCK=1` and `SIR_CLOCK_KERNEL=0`, rewritten into the guarded form of section 1
(a measuring aid; slower than the plain loop). `sir::clock::clock_loops` keeps the guarded form for its callers. The
`sir` crate alone registers no kernel maker, so there every loop stays as it is. `-Os` never clocks: a kernel, its
shim and its exact iteration grow the code, like the other transformations `-Os` turns off. A whole-program build
binds kernels as a single-file build does (`sharc_cc::wp` runs through `clockk::with`). The module's survey for the
kernels' instances (4.16: the reserve's init functions made `noinline`) runs only when a function of the module may
be clocked (`sir::clock::wanted`, REQ-TC-948); without that rule a WCET-safe build of a Faust program with a reserve
differed from today's in its init functions.

**Record and lazy words.** `SIR_CLOCK_RECORD=1` with lazy words gave wrong trk output (bench 914149c1, tone
12083ee8 instead of 5e6318e4, 008d70a0; 2026-12-16): the fault was in sharc-cc's SIMD run fusion (`slpblock`, a call
before the later run was not checked), fixed on main at 8c2d28b6. The record stays off by default (the measured
configuration of 4.22 without the record).

**The option** (REQ-TC-946, REQ-TC-947). `sharc-cc -fwcet-safe` makes every function `wcet_safe` (`FuncAttrs`,
text form `wcet_safe`; through `cfront::Options` for C and `sharc_cc::sirin` for `.sir`), so no loop is clocked and
the output is the output of the build without the pass (`SIR_CLOCK=0`), which is today's. `-fno-wcet-safe` undoes
it. The option wins over the environment: a developer's `SIR_CLOCK=1` does not make a firmware build clocked. The
name follows the driver: `-f` for a code-generation choice with its `-fno-` form, beside `-fwcet-info`; it names
the property a firmware build needs rather than the mechanism (`-fno-clock`), so a later transformation whose worst
case is above the plain code's joins it without a change to firmware builds; `-m` options are for the target
(`-mcpu`, `-mno-f1-loops`). `sharc-build -fwcet-safe` passes it to every compile (C and Faust modules),
`sharc-faust --sharc-cc BIN -fwcet-safe` to its compile, `SHARC_BENCH_WCET_SAFE=1` to sharc-bench's.
`sharc-cc --help` lists it.

**The kernel search cache** (REQ-TC-1400, 2026-12-21). The `sharc-cc` command keeps the engine's search results
(ksyn.md 5, `sharc_ksyn::cache`) per user by default, so a rebuild whose clocked loops did not change replays each
kernel's one attempt instead of searching (trk on the adsp-2156x: minutes cold, the replay seconds). The file is
`$XDG_CACHE_HOME/sharc-cc/ksyn-cache` (`$HOME/.cache/sharc-cc/ksyn-cache` without it; `$HOME/Library/Caches` on
macOS, `%LOCALAPPDATA%` on Windows), its directory made when missing. The choice, first match wins:
`-fkernel-cache=FILE` (that file) or `-fno-kernel-cache` (none) on the command line; `SIR_CLOCK_CACHE=FILE` (that
file) or `SIR_CLOCK_CACHE=0` or empty (none); else the per-user file. The default is the command's
(`clockk::default_cache_on` in its `main`), not the library's: tools and tests that compile in their own process
(sharc-bench, the sharc-cc tests) use a cache only when `SIR_CLOCK_CACHE` names one, CI sets `SIR_CLOCK_CACHE=0` for
the whole workflow, and the tests that run the command set it too, so their compiles stay cold and never write a
user's file. `sharc-build` passes both options to every compile.

A hit gives the kernel the search gives, byte for byte: the key holds the description, the CPU, the budget and the
engine's hash (REQ-TC-1276), each line carries a check (a line that does not check, a torn or damaged one, is a
miss), and the record is replayed and validated before use (a record that does not replay is a miss and the search
runs and stores again). Builds that write the file at once (`make -j`, the threads of one compile) append whole lines
under the file's lock (`FILE.lock` beside it, kept); a file the next line would take past 32 MiB is rewritten
with only this engine's records, oldest dropped first, to half of that, and renamed over the old one. A cache that
cannot be made or written (a read-only home, CI) leaves the build as without one; under `SIR_CLOCK_TRACE` one line
says why. Tests: sharc-cc `tests/kernel_cache.rs` (cold, default, warm, named, damaged and read-only give one
listing; the opt-outs write nothing), sharc-ksyn `tests/cache_file.rs` (four processes and four threads append
together, no record lost) and the unit tests of `cache.rs` (damaged lines, the search record over a beaten mark,
compaction).

**Tests.** `crates/sharc-cc/tests/clock_default.rs`: with no setting in the environment the band program's listing
is the listing with `SIR_CLOCK=0`; with `SIR_CLOCK=1 SIR_CLOCK_KERNEL=1` it is weighed and stays plain at the default
bound, and at a bound of 1% its loop is bound and computes the interpreter's words in the simulator; with
`-fwcet-safe` and with `-Os` its listing is today's; `-fno-wcet-safe` gives the clocked one (both CPUs). The tests of one stage (sir
`tests/clock.rs`, sir-smt `tests/clock_table.rs`, sharc-cc `tests/clockk_sim.rs`) start from `Guard::plain()` (the
pass's first form, whatever the defaults) through `sir::clock::with_guard`; where they checked that an unset stage
equals the stage off they now check that it equals the setting's value.

**The gain decision** (REQ-TC-949, `crates/sharc-cc/src/clockgain.rs`). The first check (`clockk::accept`) compared
the kernel's II with the count of the loop's sir instructions, every path before the backend: trk's serial kernel (II
292) passed it against 590, while today's loop runs in about 190 cycles a sample (independent review, 2026-12-15).
That check stays as a first filter; the decision is now made on the emitted code. A compilation through the driver
(`driver::to_asm`) that bound loops is compiled a second time without the pass, and per bound loop:

- `T`, the plain loop a sample, at least: the fewest instructions on a path through one iteration of the plain
  function's one hardware loop (stalls only add). No hardware loop, or several: no estimate, the loop stays plain.
- `B`, a call of the kernel besides its iterations, at most: its instructions outside its hardware loop, each once.
- `F`, a fire, at most: `B` (the kernel enters its loop anew) plus the longest paths through the guard's routine and
  the exact iteration. A fire that loops (a cycle of its control flow; a block placed out of line that jumps back
  to its join, as sliced fires have, is no loop) or calls another function: no estimate, the loop stays plain.
- the kernel is kept when `II + B / n + p F < T`, `n` the samples a call (`SIR_CLOCK_BLOCK`, 16) and `p` the bound on
  the fire rate (`SIR_CLOCK_FIRE_RATE`, 125 per mille; since 4.27 the terms, the rate and `n` are as 4.27 says). A note on standard error gives every term and the break-even
  fire rate `(T - II - B / n) / F`. Refused loops are compiled plain (all refused: the second compile is the output).

`SIR_CLOCK_GAIN=0` keeps every kernel (measurements). A whole-program build does not clock (`sharc_cc::wp` runs with
`SIR_CLOCK=0`): the decision needs the driver's two compiles. The estimate is loose on the fire side (trk: `F` 2115
against about 863 cycles measured a fire on the lazy build; with sliced fires 2413 against about 685, since the
longest path takes every slice's branch), so it errs towards the plain loop.

trk (the serial kernels of this main): `T` 163 / 173, II 292 / 364, `B` 736 / 824, `F` 2115 / 2249 (with sliced fires, main 7578b9fd: 2413 / 2532): no break-even rate
(the kernel is slower even without fires), the loop stays plain and the listing is main's on both CPUs. The band
program of the tests (`clockk_bands`, "pm"): `T` 71 / 72, II 23 / 27, break-even 7.9% / 7.8%: plain at the default
12.5%, kept at 1%.

**Listings.** Of 198 listings (the sharc-bench kernels, the integration programs and trk, both CPUs, `-O2`,
`-O2 -ffast-math` and `-Os`, against main 426b3a90), the default build (master switch off) changed none; the pipeline on with every kernel kept changed 6, all trk's
(`trk.sir` with `-O2 -ffast-math`, `trkr.sir` with `-O2` and `-O2 -ffast-math`); no `-Os` listing and no program
without a qualifying loop changed (the survey runs only where a loop may be clocked). `-fwcet-safe` changed none of
the 198. The sharc-bench golden hashes (`tests/golden_2146x.txt`) and budgets do not move.

**trk** (frozen-level inputs, `--reserve 256`; cycles a sample adsp-2146x / adsp-2156x, sharc-bench `--fast`,
one run each; every hash today's: 5e6318e4 bench, 008d70a0 held tone):

| build | bench | held tone | every sample fires | compile (cold) |
|---|---|---|---|---|
| main, and the default (switch off) | 192.0 / 205.9 | 517.9 / 499.6 | (no guard) | 24 s |
| `SIR_CLOCK=1 SIR_CLOCK_KERNEL=1` (the gain decision keeps the plain loop) | 192.0 / 205.9 | 517.9 / 499.6 | (no guard) | 291 s / 146 s (the search and one plain compile more) |
| kernel kept (`SIR_CLOCK_GAIN=0`, II 292 / 364, before sliced fires) | 355.1 / 430.4 (11 of 256 fire) | 363.8 / 439.2 (150 of 4096 fire) | 1087.6 / 1196.6 | 513-536 s / 240 s |
| kernel kept with sliced fires (`SIR_CLOCK_SLICE`, main 7578b9fd) | 347.7 / 423.2 | 360.6 / 436.0 | 798.7 / 906.3 (4.24) | (cached search) |
| `-fwcet-safe` | 192.0 / 205.9 | 517.9 / 499.6 | (no guard) | 24 s |

The listings with the switch on and the `-fwcet-safe` listings are byte for byte main's on both CPUs (`-fwcet-safe` also with
`SIR_CLOCK=1` in the environment). The kernels are the engine's serial schedules (II 292 on the 2146x, 364 on the
2156x), also with the swing times after their third round (main 9199095a, `SIR_CLOCK_SWING=1`: cold 1485 s / 1775 s
on a loaded machine): the swing times give the dumped call-form description II 95 standalone, but not this one inside the compiler. A warm
compile (`SIR_CLOCK_CACHE` replaying the search) gives the same listing.

**What stood in the way of the flip** (as of 2026-12-15; 4.27-4.33 answered (1), (4) and (5), and 4.34 says what
is left). (1) A kernel that wins: trk's serial kernel is slower than today's loop
even without fires, so a build with the switch on keeps today's loop after a full search. (2) Compile time: a build
with the switch on of a program with a qualifying loop pays the search whether or not the kernel is kept (trk cold 291 s / 146 s with
the defaults, 1485 s / 1775 s with the swing times, instead of 24 s); the effort budget or a cheaper first attempt must come down.
(3) Measured wins over today's code on short noise, long noise and the held tone on both CPUs, the hand gap reported
apart (section 6); the 92 / 100 bench target is an interim target, not the condition for the flip. (4) The fire
estimate is loose (2115 against about 863 measured; 2413 against about 685 with sliced fires), so the decision refuses kernels that would win at trk's fire
rates (4%); a tighter `F` (the exact iteration's longest path through its compiled branches, the re-entry path of the
kernel rather than all its code) widens what it keeps. (5) The swing times' loop-tail CALL on SHARC+ (above), before
`SIR_CLOCK_SWING` can help the search. Firmware and factory builds give `-fwcet-safe` whatever the
defaults become: the every-sample-fires cost of a kept kernel (trk 1088 / 1197) is 5.7 / 5.8 times the plain loop's.

### 4.26 Why trk's kernel stayed serial inside the compiler (REQ-TC-974..977, 2026-12-15)

Agent ksyn25. The standalone swing results (ksyn.md 5.5: the lazy-counter call 95 on the adsp-2146x) were taken on the
clocking pass's preliminary dump (`SIR_CLOCK_KSD`, `dump_ksd`): the call form without the routine's lists, which no
bound loop asks for. `SIR_CLOCK_KSD_DIR=DIR` (REQ-TC-974, `sharc-cc` `clockk_diag`) writes what `clockk::synth` really
hands the engine, every retry included, with the budget, the cache key, the result, whether the maker takes the
kernel, and the engine's first miss per II.

**What the compiler asks for.** trk (`-O2 -ffast-math`, the settings of 4.22 with `SIR_CLOCK_GUARD=call`,
`SIR_CLOCK_RECORD=1`, swing and chains) gets a residual call guard (ksyn.md 3.7): `keep` three old words, `writes`
the table words and `S1@0`, `reads` the 21 record objects. Same bounds as the dump (80). From II 93 on the
adsp-2146x: the description as given 96, without `keep` 96, without `reads` (no residual order edges) 95, the
preliminary dump 95. So the routine's lists cost one II at most; they are not why the kernel was serial.

**Root cause: a search whose kernel could not be taken.** trk's reserve (`trkr`) has no part in program memory
(4.18). The description still let the engine put the table on either bus; its kernel (II 96, 48 words in program
memory) did not fit, and the maker asked again with the record and the table on DM. With every access on the DM bus
the bound is 100 (94 accesses), and the swing core finds nothing from 100 to 140 (index registers short on DM near
the bound, register misses in round 0 above it), so the serial schedule stands (adsp-2146x 294, one search of 258 s
after the first). REQ-TC-976: without a part in program memory the maker describes the record and the table on DM
before the first search (one search instead of two). The DM-only search itself is REQ-TC-977 (engine, ksyn.md 5.5).

**With a part in program memory** (the front end's `--reserve-pm 256`, `trkp`; 4.18) the call kernel on the
adsp-2146x is the swing kernel with the table on either bus. On the adsp-2156x that description has no swing
schedule up to 120 (serial 380), so the maker also asks for the DM form when the first kernel is no better than the
serial schedule (REQ-TC-979) and takes the shorter. With the fourth swing round (ksyn.md 5.5, REQ-TC-977, -919):

| trk, call guard, gain check on | adsp-2146x | adsp-2156x |
|---|---:|---:|
| `trkr` (no PM part): II, compile cold / cached | 107 (DM form), 132 s / 72 s | 116 (DM form), 287 s / 36 s |
| `trkp` (PM part): II, compile cold / cached | 94 (either bus), 251 s / 32 s | 116 (DM form), 1180 s / 38 s |
| bench (256), `trkr` / `trkp` | 183.4 / 175.6 | 198.1 / 198.1 |
| held tone (4096), `trkr` / `trkp` | 189.3 / 180.8 | 203.7 / 203.7 |
| every fire (256), `trkr` / `trkp` | 1112.7 / 1143.5 | 1122.6 / 1122.6 |
| today (clocking off), bench | 192.0 | 203.3 |

Simulator, cycles a sample, one run each, on main 8c2d28b6 with this branch; every hash today's (5e6318e4 bench and
every fire, 008d70a0 tone). Before 8c2d28b6 the record form with lazy counters gave 914149c1 / 12083ee8 (sharc-cc
run fusion, on1's note in 4.25); the kernels here were not the cause (the same kernels give today's hashes after
it). The `trkp` cold compile on the adsp-2156x is two searches (the PM form, 869 s to its serial schedule, then the
DM form, 270 s). The bench a sample on the adsp-2146x `trkp`: kernel 103.5 (II 94 plus the entry), fires 41.0 (11
fires of 954 cycles in the exact function), the bound block 24.6. Against the gate of section 6 (92 / 100) trk is
still about 85 / 100 above it: the fire's exact function (about 950-1050 cycles) and the bound block outweigh the
kernel, and the kernel's II is 94-116 against the hand loop's 64 / 70.

On main b792d361 the cost-based gain decision (`clockgain.rs`, 4.25) declines this kernel: it estimates II 94 + a
call of 465 cycles over 16 samples + a fire of 2101 cycles at 12.5% = 386 cycles a sample against at least 163 for
the plain loop (break-even fire rate 1.9%), so trk keeps today's loop (192.0, 5e6318e4). Measured, the bench fires
4.3% (11 of 256) at about 1050 cycles (exact function and shim) and the kernel gives 175.6 against 192.0
(`SIR_CLOCK_GAIN=0`, same kernel, same hash): the estimate's fire rate and fire cost are both above the measured
ones.

### 4.27 A gain decision that keeps the kernels that win (REQ-TC-1000..1003, drafts, 2026-12-16)

Agent gain1. With ksyn25's kernels (4.26: II 94 / 107 on the adsp-2146x, 116 on the adsp-2156x) trk wins on the bench
and on the held tone with the kernel kept (`SIR_CLOCK_GAIN=0`), but the decision of 4.25 refused it: it estimated a
fire at 2101-2180 instructions (the longest paths, every slice's branch, and every kernel instruction outside its
loop again) against about 1100 cycles measured, and assumed 12.5% fires a sample against 4.3% on the bench and 3.7%
on the held tone. It also left out what the bound function costs around the kernel's call.

**Where trk's cycles go** (simulator profiles, adsp-2146x `trkp` / adsp-2156x, bench, 256 samples in 8 calls of 32,
11 fires; cycles):

| part | 2146x | 2156x | the decision's term (instructions) |
|---|---:|---:|---|
| plain loop a sample (in the loop's code) | 181.6 (172.3 instructions) | 195.4 (182.2) | `T` 163 / 173 (shortest path) |
| plain function a call outside its loop | 255 | 252 | |
| bound function a call around the kernel's call | 788 | 818 | `C` +560 / +613 beyond the plain one |
| kernel a call besides its iterations | 258 (207 instructions) | about 230 | `B` 229 / 222 (was 465 / 498) |
| a fire: kernel's way back, routine, exact iteration | 52 + 90 + 954 (841 instructions) | about 55 + 88 + 990 | `F` 40 + 80 + 808 = 928 / 42 + 62 + 843 = 947 (was 2101 / 2180) |
| the exact iteration's paths (instructions) | | | shortest 745, first order 808, longest 1556 (2146x) |

On the held tone a fire is 1051 / 1066 cycles in the exact iteration (930 / 975 instructions): the bands in their
mode recompute their levels on every fire.

**The terms** (`crates/sharc-cc/src/clockgain.rs`, REQ-TC-1000, REQ-TC-1001), in instructions read from the two
listings as before, `II` in cycles:

- `F`, a typical fire (REQ-TC-1000): the kernel's fewest instructions from where its guard leaves the loop (a local
  call, or a jump out of the body) back to its `DO`, plus the guard's routine and the exact iteration each *to first
  order in the events*: the path of a fire in which no guarded group changed (the cheapest successor at every
  branch) with the costliest single departure from it. Why: when the events are rare and independent a fire has one
  cause, two at once are second order; the expected cost of a fire is then the no-event path plus a weighted mean of
  the single events' costs, at most the costliest. The listing does not say which branches belong to one event (an
  event can refill several groups), so the estimate is low when one event takes several departures or when bands in
  their mode add work to every fire (trk's held tone: 930 against 808 instructions). The longest fire stays a
  separate number in the note.
- `B` and `C`, a call (REQ-TC-1001): the kernel's fewest instructions from its entry to its loop and from its loop's
  end to a return (the budget's forced fires and a count of one take other paths); and what the bound function's
  fewest-instruction path around the kernel's call costs beyond the plain function's path around its loop: the
  instance and the record set up and copied back, 16-18 cycles a sample on trk that 4.25 did not count. A SHARC+
  call (`JUMP _f (DB); ..; DM(I7, M7) = PC;`) is read as a call that comes back after its slots.
- `T`, the plain loop's shortest path, unchanged: a lower bound, so a kept kernel does not lose on any input at the
  assumed rate. Its longest path is reported (1014 / 1053 on trk): what an input that keeps the plain loop on its
  long paths, as the held tone does (505 / 486 cycles a sample there), gains.
- `n`, the samples a call: `SIR_CLOCK_BLOCK` is now 32, the block every Faust harness of the toolchain runs
  (`BENCH_B`); it was 16.

The kernel is kept when `II + (B + C) / n + p F < T`. The note gives every term, the rate and where it comes from,
the break-even rate, the cost a sample when every sample fires (typical, and with the longest fire) and the plain
loop's longest path (REQ-TC-1003).

**The fire rate** (REQ-TC-1002). The three options considered:

- *Derived statically from the guards.* Not sound for a guard that reads the input: the rate is a property of the
  input, not of the code. The band program of the tests (`clockk_bands`, "pm") fires on none of the samples of its
  quiet patterns, about half of those with an event at sample 32 and about 95% of those with an early event (its set
  condition, the filter below half the envelope, and its clear condition, the filter above zero, overlap, so its mode
  toggles on every sample while the envelope decays): 31 against 74 cycles a sample, then 310 against 74, with the
  same code. Counter horizons give a lower bound on the rate (the budget's forced fires), not an upper one; hysteresis
  widths bound the rate only for a guard over a smoothed value with a known slew, which the listing does not show.
- *A conservative bound.* With no static bound the only safe bound is every sample, the WCET case that
  `-fwcet-safe` covers; any lower "bound" is an assumption by another name.
- *A per-loop rate from the user*, with a stated default. Chosen: `SIR_CLOCK_FIRE_RATES=func=rate,..` (per mille,
  the function whose loop it is, with or without its `_`) for a loop whose rate is known (a profile: sharc-bench's
  per-function counts give the exact iteration's entries a sample), else `SIR_CLOCK_FIRE_RATE` (per mille) for every
  loop, else one fire a call, `1 / n` (3.1% at 32 samples). One fire a call is the control-rate unit of a
  block-processing loop (its controls are read once a call), so the default asks: does a call with one event in it
  beat the plain call? The decision answers for that assumption and says so; the note's break-even rate is what to
  compare a measured rate with.

The held/worst input does not override the decision: comparing with `T` already means the kernel wins on every
input at the assumed rate, and a rule that kept a kernel for its held-input gain would keep one that loses on the
bench. The held gain is reported instead.

**trk** (`SIR_CLOCK=1 SIR_CLOCK_KERNEL=1` with ksyn25's search settings: call guard, swing times, record; the search
replayed from its cache):

| CPU, form | II | `B`, `C` | `F` | at 3.1% | `T` | break-even | measured break-even | decision |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| 2146x `trkp` | 94 | 229, +560 | 928 | 148 | 163 | 4.8% | about 5.8% | kept |
| 2146x `trkr` | 107 | 216, +561 | 921 | 160 | 163 | 3.4% | about 5.1% | kept |
| 2156x `trkp`, `trkr` | 116 | 222, +613 | 947 | 172 | 173 | 3.3% | about 4.8% | kept |

Every sample fires: 1047-1089 cycles a sample estimated (1112-1144 measured, 4.26). The estimate's break-even is
below the measured one on all three (the plain loop's `T` is a lower bound, 163 / 173 against 172 / 182
instructions run a sample on the bench), so it errs towards the plain loop: at the bench's measured 4.3% the decision
would keep `trkp` on the 2146x and refuse the two kernels whose bench gain is smallest. The listings with the gain
decision on are byte for byte the listings with `SIR_CLOCK_GAIN=0`. Cycles a sample (sharc-bench `--fast`, one run
each; hashes today's: bench 5e6318e4, held tone 008d70a0):

| build | 2146x `trkp` | 2146x `trkr` | 2156x `trkp` | 2156x `trkr` |
|---|---:|---:|---:|---:|
| today (switch off), bench / held tone | 192.0 / 517.9 | 192.0 / 517.9 | 205.9 / 499.6 | 205.9 / 499.6 |
| switch on, gain decision on (kept), bench / held tone | 175.6 / 180.8 | 183.4 / 189.3 | 198.1 / 203.7 | 198.1 / 203.7 |

Fires: 11 of 256 on the bench (4.3%), 150 of 4096 on the held tone (3.7%). The bench row "today" is the total a
sample (4.26 gives 203.3 for the 2156x: the function's own cycles); the held tone is 2.5-2.9 times faster with the
kernel.

**The band program** (`clock_default.rs`): II 25 / 28, `B` 102 / 95, `C` +58 / +60, `F` 181 / 183, `T` 71 / 72,
break-even 22.7% / 21.4%: kept at one fire a call and at 1%; with its patterns' rate given for its loop
(`SIR_CLOCK_FIRE_RATES=f=500`) the listing is today's. So the band program is now refused for a documented reason:
its patterns fire on about half their samples, which only the user (or a profile) can tell the compiler; at the
default assumption its kernel is kept, and it does win on inputs whose guard is quiet (31 against 74 cycles a sample
on its quiet patterns). Programs without a bound loop, or whose estimate fails (no single hardware loop, a fire that
loops or calls), stay plain as before.

**Known bias.** The terms count instructions; stalls add 5-10% to the plain loop, 12-25% to trk's fire paths and
about 35% to the band program's (calls, loop pops and taken branches on short paths). The band program's fire is
181 instructions estimated (211 a sample with every sample firing) against about 230 instructions and 310 cycles a sample measured when nearly every sample fires. A stall
model over the listing (sharc_isa::machine's flow costs and hazards) would make both sides cycles; not done here.

### 4.28 What trk's clocked build pays outside the kernel loop (REQ-TC-1005..1009, 2026-12-16)

Agent fire3. trk `trkp` (the settings of 4.22 with `SIR_CLOCK_GUARD=call`, `SIR_CLOCK_RECORD=1`,
`SIR_CLOCK_SWING=1`, `SIR_CLOCK_GAIN=0`; 4.26) on main 1077c621: on the adsp-2146x 175.6 cycles a sample, of which
the kernel 103.5, the fires 41.0 + 3.9 (11 fires of 954 cycles in the exact function and 90 in the shim) and the
bound block 24.6 (788 cycles a call, 8 calls of 32 samples); on the adsp-2156x 198.1: kernel 123.6, fires 42.5 + 3.8
(990 a fire), bound block 25.6 (819 a call).

**Why a fire cost 954 and not 685.** The 685 of 4.21 and 4.24 is the exit guard's routine, built from the equations
(`exact_whole_fast`) with staged groups, promoted selects, lazy commits and the sliced refill. The call guard's
routine (`Form::Rest`: the rest of the iteration after the hot one, the words the hot iteration overwrote read from
the kept registers) still took the copy of the loop's blocks (`rest::exact_rest_fast`, 4.21): no slicing, no groups.
By block, a fire on the adsp-2146x (adsp-2156x): the unsliced refill of every table word 327 (341); the entry 76.5
(82, about 25 dead loads of the copied blocks among them); the copied band blocks and their branches the rest.

**By cause, the bound block.** 545 (579) of its 788 (819) cycles were the block that prepares the call: the refill
of the 18 table words that were not resident, the clearing of the kernel's 45 words and the copy in of the 33 record
words. Then the copy back and the lazy commits 107 (113), the shadows 37 (38), the entry and exit 77 (73). The 18
table words were not resident because they read shadow words, and the binding's own shadow stores after the call
(`shadow = home`) counted as another code's writes.

**The rest from the equations** (REQ-TC-1005, REQ-TC-1006, `SIR_CLOCK_REST`, `fire/whole.rs` `exact_rest_eq`). The
call guard's routine is built by the exit guard's builder from the same equations, seeded with what the hot
iteration left: a word it stored with the iteration's exact value (`plan.stores[k] == lf.next[k]`) is not stored
again, and its value (and the old value of a shifted word) is read from the word; a word it overwrote is read as the
iteration found it from a word still holding that value, else from the frame of kept registers (`Routine.old`); an
overwritten word the rest does not store on every path is put back first; the outputs the hot path wrote are left
out. With the builder come the groups, lazy commits and the sliced refill with its horizon words. The copy of the
blocks can be the shorter routine: it branches on what the hot iteration found, where the equations recompute (the
frozen-level bench of `clockk_sim`: 148 instructions against 242). So the binding builds both and takes the one with
fewer instructions; since it knows that only with the table words it binds, the probe that writes the guard's
statement (`rest_of`) describes the union of both (the words kept, the reads and writes), so the description holds
for either. No algebraic law is new: the reads are of words the hot path stored.

**Residency through homes, and watched table words** (REQ-TC-1007, REQ-TC-1008, `SIR_CLOCK_WATCH`, `resident.rs`).
A shadow is its home's value of the iteration before; at a call's end the binding makes it equal to its home, and
the refill reads the home. Residency now takes a shadow by its home (`Loop::home`): trk's 108 of 108 table words are
resident (90 before). A table word that reads words other code may change stays resident under a watch: each such
word's value at the last refill is kept per instance in the reserve after the kernel's instance and horizon words,
and the call refills when `((dirty ^ 1) | (w0 ^ s0) | ..) != 0`, compared where the loop is entered, after every store
of the function before it (`watch_test_obligation`, in the ledger). trk needs no watch after the homes; the test
`watched_table_words_match_the_interpreter` sets coefficients from a function that is not an `init` function.

**The copy in** (REQ-TC-1009, `SIR_CLOCK_COPYIN`). The setup cleared every word of the kernel's instance that is not
a table word, then copied the record over 33 of the 45: the record's words are no longer cleared.

| trk `trkp`, call guard, record, swing, `SIR_CLOCK_GAIN=0` | adsp-2146x main | this | adsp-2156x main | this |
|---|---:|---:|---:|---:|
| bench (256): total | 175.6 | 140.7 | 198.1 | 161.1 |
| kernel / fires (exact + shim) / bound block | 103.5 / 44.9 / 24.6 | 103.3 / 21.8 / 13.1 | 123.6 / 46.3 / 25.6 | 123.6 / 22.2 / 12.8 |
| a fire, exact function | 954 | 416 | 990 | 428 |
| held tone (4096) | 180.8 | 152.4 | 203.7 | 173.1 |
| every fire (256) | 1143.5 | 483.6 | 1122.6 | 492.3 |
| table defaults (exit guard; 4.25), bench: total / bound block | 347.7 / 19.8 | 337.3 / 9.5 | 423.2 / 19.9 | 413.3 / 9.7 |
| table defaults, every fire | 798.7 | 788.1 | 906.3 | 896.0 |

Simulator, cycles a sample, one run each; every hash today's (5e6318e4 bench and every fire, 008d70a0 tone). After,
by cause on the adsp-2146x (adsp-2156x): a fire 416 (428) cycles, its entry 88 (82) and two band blocks of 45 each
the largest; the bound block 420 (409) a call: the call's preparation 172 (159, the copy in and the 12 cleared
words), the copy back and lazy commits 112 (122), the shadows 37 (38), entry and exit about 70.

**What is left outside the loop.** The record form copies the 33 hot words in and back on every call (about 200
cycles a call with the commits, 6 cycles a sample): a record whose home is the kernel's instance itself (the
program's accesses outside the loop redirected) would remove it. The shadows (37 a call) are stores the binding could
leave to the next call's setup. The fire's entry loads the frame and the old values; the rest is the iteration's own
work, sliced.

**The kernel.** A description whose `reads` list is shorter (the rest from the equations alone reads 7 of the 21
record objects) gave II 100 on the adsp-2146x against 94 for the longer one: more freedom, a worse search result.
With the union the description is the same as before, the cache key too, so the kernel is today's (II 94 on the
adsp-2146x, 116 on the adsp-2156x). The engine's result is not monotone in the description's constraints; that is a
matter for the engine (ksyn.md), noted here.

### 4.29 trk's kernel with the fifth swing round, and without `-ffast-math` (REQ-TC-1010..1014, drafts, 2026-12-16)

Agent ksyn26 (engine: ksyn.md 5.7). trk end to end, the settings of 4.28 (`trkp`: call guard, record, swing, lazy
counters, `SIR_CLOCK_GAIN=0`, REST / WATCH / COPYIN on), on main bcacaadc with this branch; cycles a sample, one run
each, cold compiles with an empty cache; every hash today's (5e6318e4 bench, 008d70a0 tone).

| trk, call guard, gain check off | adsp-2146x before | after | adsp-2156x before | after |
|---|---:|---:|---:|---:|
| `trkp` (PM part): kernel II | 94 | 92 | 116 (DM form) | 107 (either bus) |
| `trkp`: bench (256) total / kernel | 140.7 / 103.3 | 139.8 / 102.3 | 161.1 / 123.6 | 159.7 / 119.5 |
| `trkp`: held tone (4096) | 152.4 | 151.5 | 173.1 | 170.7 |
| `trkp`: cold compile | 251 s, one search | 404 s, one search | 1180 s, two searches | 837 s, one search |
| `trkr` (no PM part, DM form): kernel II | 107 | 108 | 116 | 116 |
| `trkr`: bench / tone | - | 149.3 / 161.4 | 161.1 / 173.1 | 161.1 / 173.1 |

Before: 4.28's table for `trkp`, 4.26's IIs and compile times (main 1077c621, an idle machine); on the adsp-2156x
`trkr` before is the kernel `trkp` took before (the same DM form, II 116); the adsp-2146x `trkr` was not measured on
main bcacaadc. After:
a shared machine (two other agents building and measuring), so the compile times are upper bounds. The 2156x `trkp`
compile now ends in one search: its either-bus form schedules (107), so the maker no longer asks for the DM form
(REQ-TC-979). The 2146x `trkp` search takes longer per failing II (the round's repairs run more rounds below 92); a
cached compile replays the kernel (36-71 s on the shared machine, the same assembly as cold). The kernel per sample falls with the II (102.3 against
103.3 for 2 cycles of II on 2146x: the kernel loop is about half a sample's II per sample plus the always-fire work).

**Without `-ffast-math`** (REQ-TC-1014). The description maker expands `fmax` / `fmin` into selects that test a value
against itself (`fsel.ne x x c d`, the NaN test), which the engine refused, so trk had no kernel without
`-ffast-math` (ksyn25's `call-2146x-nofast`). The engine accepts them now (`COMP(Fx, Fx)` clears AZ only for a NaN,
the meaning of `ne` on an unordered compare in `sir::interp::compare`). trk `trkp` on the adsp-2146x, `-O2`, the
settings above (before the fifth round): II 119, compile 411 s; bench 207.1 against 239.0 with clocking off (same
hash 5e6318e4), held tone 211.7 against 592.7 (same hash f5c634cf, the tone's hash without `-ffast-math`).

**Still open.** The kernel is 102-120 of the 140-160 cycles a sample, at II 92 / 107 against the hand loop's 64 / 70
and the description's bound 80 (78 / 76 with skew tails, 4.23). The engine is now 12 / 27 above the bound; the
rest is the description (4.19, 4.23: the level tests, the unpaired envelope words, 51 table loads). The DM form lost
one II on the adsp-2146x (107 -> 108), an outcome of the heuristic search (ksyn.md 5.7, not monotone).

### 4.30 A measured fire rate: clocking profiles (REQ-TC-1020..1026, drafts, 2026-12-16)

Agent rate1. 4.27 weighs fires at an assumed rate, one fire a call by default. The band program of
`clock_default.rs` shows why that is not enough to turn the pass on by default: at one fire a call its kernel is
kept (break-even about 22%), and on its busy patterns it fires on up to about 95% of the samples and costs 310 against
74 cycles a sample; on its quiet patterns it wins (31 against 74). trk's kernel is kept at the same assumption and
wins (4.3% measured on the bench). The code alone cannot tell the two apart: the rate is a property of the input
(4.27). So the rate is measured, like a profile for profile-guided optimisation.

**The flow** (`crates/sharc-cc/src/clockprof.rs`, the driver, `sharc-bench`):

1. `sharc-cc -fclock-profile-generate`: a profile run's build. The gain decision weighs every bound loop as usual
   (its note is printed, with the key) but keeps every kernel, so the run takes each one, and records each loop: its
   function, kernel, guard routine, exact iteration and the *key* of its code (REQ-TC-1020).
2. The profile run (`sharc-bench ... --clock-profile-out FILE`, `sim::clock_profile`, REQ-TC-1024): the program
   built that way and built without the pass (`SIR_CLOCK=0`) both run whole in the simulator. sharc-bench's
   per-address histogram (executions and cycles) gives, per loop: *fires*, the entries to the guard's routine (the
   budget's forced fires included); *calls*, the entries to the kernel; *fire cycles*, the cycles in the routine and
   the exact iteration; and from the plain program *samples*, the iterations of the function's one hardware loop
   (the executions of its last instruction), and *plain cycles*, the cycles of that loop's body. The code under test
   is not instrumented and the simulator is not changed: counting entries by symbol needs neither. A function
   without a single hardware loop in its plain code is left out with a note (the decision has no `T` for it either).
   A pipelined plain loop would run a few iterations fewer than samples, which errs towards the plain loop.
3. `sharc-cc -fclock-profile-use=FILE` (REQ-TC-1021): for a loop whose function has a line with the loop's key, the
   rate is fires over samples, and the profile also replaces the terms of 4.27 that depend on the input: `T` by the
   plain loop's measured cycles a sample, and the routine's and exact iteration's part of `F` by their measured
   cycles a fire (the kernel's way back into its loop, `II`, `B` and `C` stay read from the listing). With
   `--clock-profile-out` sharc-bench then compiles and measures with the profile it wrote, in the same run
   (REQ-TC-1025); `--clock-profile-use FILE` measures with one written before. `sharc-build` passes
   `-fclock-profile-use=FILE` and `-fclock-profile-generate` to every compile, as it passes `-fwcet-safe`: profile on
   the simulator with sharc-bench, build the boot stream with sharc-build.

Why the measured `T` and fire too, not only the rate: 4.27's `T` is a lower bound (the shortest path) and its fire a
first-order estimate in instructions, so with only the rate measured the decision refused trk's kernel on three of
the four CPU and form pairs at the measured 4.3% (break-even 3.3-3.4% estimated, about 4.8-5.8% measured) although it
wins on all four (first run of this work: 2146x `trkr` refused at 4.3%, 192.0 against 183.4 kept). Both terms depend
on the input as the rate does (the held tone's plain loop runs about 505 cycles a sample, the bench's about 182; the
exact iteration 1051 against 954 cycles a fire), so with a profile they are measured on the same input. Without a
profile the decision is 4.27's, with the bound below.

**The profile file** (REQ-TC-1026):

```text
# sharc-clock-profile v1
# function key samples fires calls plain-cycles fire-cycles
_computetrk 73cfc44c70d82112 256 11 8 46490 11481
```

`#` lines are comments; lines with the same function and key add up, so profiles of several inputs can be
concatenated (as for `-fprofile-use`). The last three columns are optional (`function key samples fires` is a valid
line: the rate alone, with 4.27's `T` and fire).

**Stale profiles** (REQ-TC-1022). The key is a 64-bit FNV-1a hash of the instruction texts the decision reads: the
plain function, the kernel and the guard's routine. A change of the source, the options, the kernel search (cache)
or the compiler that changes that code changes the key. A line for the function with another key is stale: ignored,
the note says `stale profile line ignored: measured on other code`, and the loop is weighed as without a profile. A
line from a run that never ran the loop (no samples) is ignored the same way.

**Precedence.** `SIR_CLOCK_FIRE_RATES` for the loop (a measurement override), then the profile, then
`SIR_CLOCK_FIRE_RATE` for every loop, then the default. The note names the source, for example `measured: 11 fires
in 256 samples, 8 calls; the plain loop and a fire's routine and exact iteration in cycles measured`.

**Naming.** `-fclock-profile-use=FILE` and `-fclock-profile-generate` mirror the compiler's `-fprofile-use=FILE`
(the per-function cycle profile, `crate::profile`) and GCC's and Clang's `-fprofile-generate` / `-fprofile-use`
pair. The suggested `-fclock-profile=FILE` would not say which side of the flow it is, and the generate side needs an
option of its own (it changes the build: every kernel kept).

**The default without a profile** (REQ-TC-1023; the owner decides before the flip). A rate that is neither given nor
measured is an assumption, and a kernel kept on it can lose without limit on an input that fires on most samples.
The options:

| default (`SIR_CLOCK_UNPROFILED`) | band program, unprofiled | trk, unprofiled | worst loss on an unknown input | what clocks without a profile |
|---|---|---|---|---|
| `call`: one fire a call (4.27) | kept: 4.2x slower on busy input | kept (wins at 4.3%) | unbounded (every-sample-fires cost / `T`) | every kernel that wins at one fire a call |
| a number `k`: also refuse when every sample firing costs more than `k` x `T` (chosen, `k` = 2) | plain (211 / 71 estimated, 3.0x) | plain (1047 / 163, 6.4x) | `k` x, to first order | only kernels with cheap fires (none today) |
| refuse every unprofiled kernel (`k` at most 1) | plain | plain | none | nothing |

Chosen default: `k` = 2. It keeps trk only with its profile (its every-sample-fires cost is 6.4 times its plain
loop, so it never clearly wins unprofiled), refuses the band program on unprofiled input, and bounds what any kernel
kept without a profile can lose. The cost: with the master switch on, a build without a profile clocks nothing today;
clocking pays only in builds that profile (sharc-bench `--clock-profile-out`, or a profile kept with the sources and
given to sharc-build), which is what a measured rate implies. `call` keeps 4.27's behaviour (trk and the band program
kept unprofiled). The bound applies only at the default rate: a rate given for every loop (`SIR_CLOCK_FIRE_RATE`) or
for the loop, or a measured one, is weighed as it is.

**Tests.** `clock_profile.rs` (both CPUs): the band program with a harness over its busy patterns (events at samples
0, 1, 2) and over its quiet one (no event), 32 samples a call; the profile runs measure 384 fires in 384 samples on the busy input and 1 in 128 on the quiet one (both CPUs): with the measured plain loop (75 cycles a sample) and fire (275-282 busy, 224-245 quiet) the kernel costs 308 / 312 a sample busy (310 measured in 4.27) and 32 / 35 quiet (31); the busy profile
refuses the kernel and the quiet profile keeps it, each on either harness (the key is the loop's code, not the
file); without a profile the bound refuses it, with `SIR_CLOCK_UNPROFILED=call` it is kept; the busy profile with its
keys changed (stale) decides nothing; the driver reads the file. `clock_default.rs`: unprofiled, the listing is
today's; with `call`, 4.27's checks. Unit tests in `clockprof.rs` (parse, add up, stale lines, the key).

**trk** (ksyn25's kernels and search settings as in 4.27 with gain1's caches; `--clock-profile-out` on the bench,
then the held tone with the bench's profile; `--fast`, cycles a sample, hashes today's: bench 5e6318e4, held tone
008d70a0):

| CPU, form | measured: rate, `T`, `F` (4.27's estimate) | kernel at the rate | break-even | decision | bench: today / kept with the profile | held tone: today / with the bench's profile |
|---|---|---:|---:|---|---:|---:|
| 2146x `trkp` | 11 / 256 = 4.3%, 182 (163), 1084 (928) | 165 | 5.8% (4.8%) | kept | 192.0 / 175.6 | 517.9 / 180.8 |
| 2146x `trkr` | 4.3%, 182 (163), 1059 (921) | 177 | 4.8% (3.4%) | kept | 192.0 / 183.4 | 517.9 / 189.3 |
| 2156x `trkp` | 4.3%, 196 (173), 1120 (947) | 190 | 4.8% (3.3%) | kept | 205.9 / 198.1 | 499.6 / 203.7 |
| 2156x `trkr` | 4.3%, 196 (173), 1120 (947) | 190 | 4.8% (3.3%) | kept | 205.9 / 198.1 | 499.6 / 203.7 |

The measured break-evens are 4.27's "measured break-even" column (about 5.8% / 5.1% / 4.8%). Each profile line is
`_computetrk KEY 256 11 8 PLAIN FIRE` (plain-loop cycles 46490 / 50031, fire cycles 11481 / 11248 / 11854); the
held tone, measured with the bench's profile, fires on 150 of 4096 samples (3.7%). Without a profile (the default
bound) trk stays plain: 192.0 / 205.9, today's listing. The kept listings with the profile are the listings of 4.27
with the kernel kept (same cycles and hashes). With only the rate measured (an earlier state of this work) the
2146x `trkr` and both 2156x kernels were refused at 4.3% (estimated break-even 3.3-3.4%).

### 4.31 What a resident kernel keeps from call to call (REQ-TC-1030..1035, drafts, 2026-12-16)

trk's clocked build with the call guard, the record and the swing times (config K: `SIR_CLOCK_GUARD=call`,
`SIR_CLOCK_RECORD=1`, `SIR_CLOCK_SWING=1`, `SIR_CLOCK_GAIN=0`) paid 13.1 / 12.8 cycles a sample (2146x / 2156x) in
the bound block around the kernel, beside the kernel (103.3 / 123.6), the exact fires (17.9 / 18.4) and the shim
(3.9). Most of the bound block was the record: its 33 words copied into the kernel's instance before each call and
back after it (about 200 cycles a call), and the 48 shadows stored after each call (37 cycles a call).

**Kept words** (`SIR_CLOCK_HOME`, REQ-TC-1030, REQ-TC-1032..1034). The record's words live in the kernel's
instance, not in the program's, while the dirty word is not zero: the refill copies them in, no call copies them
back, and the exact function (redirected to the record, 4.17) and the stores before each call read them there
(the bound block's addresses of a record word are moved to the kernel's word). The program's words are stale
then. Who reads them first takes them back: the fallback loop's entry and each `init` function's entry (the
functions of the reserve fact, which `mark_inits` already marks dirty at their returns) test the dirty word and,
when it is not zero, copy the record back, store the shadows from their homes and zero the dirty word. Words are
kept only when no other code than the loop and the `init` functions loads or stores them (`Loop::owned`: not
escaped, not read or written by another function of the module (`Survey::reads`, new, and `by_fn`), not touched
by the loop's function outside the loop, not reachable from a call there that gets the instance), all in data
memory, with no watch (4.28); else the trace says "the record is copied: …". With the record kept, the stores
before a call clear neither the record's words nor the lane y word of a single-word object (nothing reads it,
4.17), and the part address word is stored by the refill only.

**Lazy shadows** (`SIR_CLOCK_LAZY_SHADOWS`, REQ-TC-1031). A shadow (the home's value of the iteration before) is
read by no code of the loop: it is stored where the words are taken back, not after every call. Under the same
ownership rule, and only when no table word stored on every call reads a shadow (such a word reads it as itself,
`sources_as(.., raw)`); else "shadows stored: …".

**The contract** (the reserve fact, `sir::Reserve`). Code outside the module reads an instance word only through
an address the module passes out; a harness that reads the state after running the loop calls an `init` function
first (`clockk_sim`'s and `clockk_bands`' harnesses now do). A program built by the toolchain meets it: its
`init` functions are its only entries that see the state.

Not built: the fire's entry (88 / 82 cycles, of which the exact function's callee-saved registers are about 40)
needs a shim that keeps the kernel's registers for the exact function (sharc-ksyn and the shim: another agent's
work); the context words still cleared before each call (3 stores) need the kernel's reads of them. No rewrite law
is new: the take-back is data flow (a copy and its inverse), checked by the interpreter in `clockk_sim`, not an
algebraic rule; the sir-smt ledger is unchanged (11 passed).

**Checks.** `kept_words_match_the_interpreter` (`clockk_sim`, both CPUs): the resident program with a record
under six guards (fire on every sample or not; exit guard; fast fire), each with the four settings combinations,
against the interpreter for 1, 2, 3 and `BLOCK / 2 - 1` samples a call; the listings with both on differ from both
off. The rest of `clockk_sim` (also with `SIR_CLOCK_SWING=1`), `clockk_skew`, `clock_default`, the sir clock unit
tests pass; the 192 listings of the identity check are today's (the master switch is off).

**trk** (cycles a sample, `--fast`, ksyn25's kernels as in 4.27; "main" is main bcacaadc, "kept" this branch with
both settings on; hashes today's on every run: bench and every-fire 5e6318e4, held tone 008d70a0):

| CPU, config, input | main: total (kernel / shim / exact / bound block) | kept: total (bound block) |
|---|---:|---:|
| 2146x K bench | 140.7 (103.3 / 3.9 / 17.9 / 13.1) | 135.3 (7.7) |
| 2146x K every fire | 483.6 (160.2 / 76.0 / 232.2 / 12.6) | 478.1 (7.2) |
| 2146x K held tone | 152.4 (102.9 / 3.3 / 23.1 / 10.4) | 146.8 (4.7) |
| 2146x C bench (call guard, record, no swing) | 338.7 (302.4 / 3.7 / 17.6 / 12.5) | 333.4 (7.2) |
| 2146x C every fire | 650.9 | 645.5 |
| 2146x C held tone | 350.6 | 345.1 |
| 2146x D bench (the table's defaults) | 337.3 (295.9 / 1.7 / 27.8 / 9.5) | 334.8 (7.0) |
| 2146x D every fire | 788.1 | 785.6 |
| 2146x D held tone | 348.6 | 346.0 |
| 2156x K bench | 161.1 (123.6 / 3.9 / 18.4 / 12.8) | 155.8 (7.4) |
| 2156x K every fire | 492.3 | 486.9 (6.7) |
| 2156x K held tone | 173.1 | 167.6 (4.4) |
| 2156x C bench | 424.0 | 418.7 (7.4) |
| 2156x C every fire | 733.2 | 727.8 |
| 2156x C held tone | 435.7 | 430.0 |
| 2156x D bench | 413.3 | 410.4 (7.3) |
| 2156x D every fire | 896.0 | 893.8 |
| 2156x D held tone | 423.9 | 421.2 |

The bound block drops by 5.2-5.7 cycles a sample on every run; the kernel, shim and exact fires are unchanged, so
every fire (the factory's worst case) drops too. The trace: "the kernel keeps 33 record words and 48 shadows from
call to call". What is left of K on the 2146x bench against the hand asm (84.0): the kernel 103.3, the exact fires
17.9, the bound block 7.7, the shim 3.9. On main acc354c7 (the fifth swing round) K's bench with both settings
on is 134.4 / 154.1 (kernel 102.3 / 119.5, bound block 7.7 / 7.8), hashes today's.

**The defaults** (REQ-TC-1035). The call guard with the record helps only with the swing times: without them (C)
the kernel is the serial one and costs as much as the table's earlier defaults (D); with them (K) it is 2.4-2.9
times faster than D on every run and CPU above (bench 135.3 / 155.8 against 334.8 / 410.4; every fire 478.1 / 486.9
against 785.6 / 893.8; held tone 146.8 / 167.6 against 346.0 / 421.2). The swing times were off for one reason
(4.25): the lazy call-guard kernel's CALL in a SHARC+ loop's last five instructions. With the engine's tail rule of
eba86f0e (REQ-TC-978) that test passes with `SIR_CLOCK_SWING=1` on both CPUs, and so does all of `clockk_sim`. So
the table's defaults are now `SIR_CLOCK_GUARD=call`, `SIR_CLOCK_RECORD=1`, `SIR_CLOCK_SWING=1`, with
`SIR_CLOCK_HOME` and `SIR_CLOCK_LAZY_SHADOWS` on (off again by default since 4.34: with the master switch on they
would hand programs that read instance words outside the module stale values), and 4.32's `SIR_CLOCK_PRUNE=1` and
`SIR_CLOCK_PIN=1` (II 92 / 107 -> 86 / 104 on trk, same hashes). The master switch (`SIR_CLOCK`,
`SIR_CLOCK_KERNEL`) stayed off here (on since 4.34): a default build was today's, and the 192 listings of the identity check against main f6ae85cb are the same (0 of 192 differ). `sir-smt`'s
`rows_keep_every_compare` now says `SIR_CLOCK_PRUNE=0` (it checks the unpruned row). With the call guard by default the gain
decision (on by default) met its first call guard: its estimate of a fire in the kernel (`clockgain::reentry`, the
way from the guard back to the loop's `DO`) knew only a guard that leaves the loop, so every call-guard kernel had
"no cost estimate (no path from its guard back into its loop)" and stayed plain (`clock_default`'s band loop at a
rate of 1%; trk is measured with `SIR_CLOCK_GAIN=0`). A call of the routine, a function that returns into the
loop, now costs the call alone; the routine and the exact iteration are weighed as before.

trk with the table alone (`SIR_CLOCK=1 SIR_CLOCK_KERNEL=1 SIR_CLOCK_GAIN=0` and no other setting; the program's
proof ledger `SIR_PROOFS` as for any clocked build, 3.1; `trkp`, `--fast`, cycles a sample, this branch on main
f6ae85cb; 4.32's K with pruning and pinning on main, without kept words, beside it; fires 11 of 256 and 150 of 4096;
hashes today's, 5e6318e4 bench and every fire, 008d70a0 held tone):

| trk | adsp-2146x: table alone | 4.32 | adsp-2156x: table alone | 4.32 |
|---|---:|---:|---:|---:|
| II | 86 | 86 | 104 | 104 |
| bench: total (kernel / shim / exact / bound block) | 128.7 (96.7 / 4.1 / 17.8 / 7.5) | 134.1 | 148.7 (115.4 / 4.1 / 18.7 / 7.6) | 154.2 |
| every fire | 487.2 | 492.7 | 525.5 | 530.8 |
| held tone | 140.2 | 145.9 | 159.8 | 165.7 |

So the table alone gives K, and the kept words take their 5.3-5.6 cycles a sample off on every run.

Cold compile of trk (`sharc-cc -S -O2 -ffast-math`, `trkp.sir`, an empty kernel cache, the table alone, one
compile at a time on a shared 8-core machine, the identity check running beside it): 333 s on the adsp-2146x and
711 s on the adsp-2156x, the first also proving 4.32's pruning obligation into the program's ledger
(`SIR_PROOFS_UPDATE=1`). Without that obligation in the ledger the guard keeps its exact rows (no pruning; II 93 on the
adsp-2146x) and the cold compile is 431 s / 827 s. A warm compile (`SIR_CLOCK_CACHE` replaying the search) is
seconds. The band suite in `clockk_sim` (`bound_bands_match_the_interpreter`), `clockk_pipeline`, `clock_profile`,
`clockk_skew` and `clock_default` pass with the new defaults (16 / 1 / 1 / 3 / 1; `clock_default` and `clock_profile` with the gain fix above); no Faust test turns the master switch on.

### 4.32 trk's description against the hand-derived one (REQ-TC-1040, REQ-TC-1041, drafts, 2026-12-16)

Agent desc1. The engine schedules G1's hand-derived trk description (ksyn.md 8) at II 63 / 78 but the compiler's call
description (`SIR_CLOCK_KSD_DIR`, `trkp`, call guard, record, swing) at 92 / 107. Both bounds (`sharc-ksyn` "ii
bound", the same on both CPUs): G1 54 (48 mul / 52 ALU / 0 single / 2 alone; buses 54, 84 accesses), the compiler's 80
(63 / 77 / 1 / 2; buses 68, 94 accesses). The 25 multifunction ALU statements and 15 multiplies between them, by cause:

| what | ALU | mul | why |
|---|---:|---:|---|
| the input high-pass (unit 0) single; G1 runs it one sample ahead in band E's first stage | 6 | 6 | skew pair (4.23), off: its ends cost more than it saves |
| the envelopes of words 24 and 214 single; G1 pairs them through a pass-through lane of band E's second stage | 2 | 1 | not neighbours, and their inputs come from two single units (a gather) |
| the crossing tests `max(a*z - b*e, z' - K)`; G1 `z*sgn - e*kk` | 6 | 0 | the row's second compare (4.19); **pruned below** |
| the envelope level and the three shares (`s*E - t`, `s*p - s*q + off`), and `0.01 * E` | 7 | 8 | frozen levels (4.14); G1 has no level test: its rare routine fires while a level matters |
| the fold over 7 tests a lane against 3 | 4 | 0 | follows from the tests |
| the output `(float(i) + E) + clamp` against one add | 1 | 0 | the hot path keeps `float(i)`, which may be 1 |

The 10 bus accesses: the level tests' 13 table words and the crossing tests' 3 against G1's sign and slope words, 2.0
as a table word (G1 pins it to a register), the call guard's 3 kept words. The two remaining differences are not
in the counts: G1 puts the state on PM and the scratch on DM, the compiler leaves both on either bus; and the
envelope pairing, the skew pair and dropping the levels each need what the compiler cannot prove or pay for here
(a gather costs what the pair saves; a forced level fires on every sample of a held tone, 4.13).

**Pruned compares** (`SIR_CLOCK_PRUNE=1`, `table::prune`, REQ-TC-1040). A test's difference whose only variable is a
word as the iteration finds it (`z' = fRec4[1]`), into which the hot path stores a value `v` the rest of the test
reads (`z`), is dropped when the ledger discharges `table::prune_obligation`: for any variables, mode words and
coefficient words, "the rest of the test is above zero with `v`, and the dropped difference is above zero in the next
iteration with `old = v`" never holds. A row with fewer compares is still a superset of the row, so the guard stays
sound whatever the obligation says, and every row obligation is proved again. The obligation bounds the cost: after a
quiet hot iteration the dropped difference is not above zero, so the full test was the rest; only the first hot
iteration after an edge can fire where the full guard did not. On trk the crossing row `z > 0 and z' <= 0` while
armed: quiet means `z < 0`, so the next `z' <= 0`. Three tests lose their second difference and maximum (6 ALU
statements, 3 table words): bound 80 -> 74. The fires are those of the full guard (below).

**Pinned constants** (`SIR_CLOCK_PIN=1`, `kdesc::pin_constants`, REQ-TC-1041). A float constant that is the same in
both lanes and read by at least four statements (at most two, `r7` then `r6`) is a `pin` instead of a table load:
the engine sets it at the entry and again after the guard's call (ksyn.md 3.1), as G1 does for 2.0. trk: 2.0
(six readers); one load fewer, one long value less for the colouring. Its table entry stays, so the binding is
unchanged.

**IIs** (first validated II inside the compiler, cold search; bound 80 -> 74 with pruning):

| description | adsp-2146x | adsp-2156x |
|---|---:|---:|
| main | 92 | 107 |
| pruned | 88 | 109 |
| pruned and pinned | 86 | 104 |
| G1 (hand) | 63 | 78 |

Pruning alone is worse on the adsp-2156x (the search is not monotone in the description, ksyn.md 5.7).

trk end to end (`trkp`, `SIR_CLOCK=1 SIR_CLOCK_KERNEL=1 SIR_CLOCK_GAIN=0`, call guard, record, swing; simulator,
cycles a sample, one run each, main acc354c7 against this with `SIR_CLOCK_PRUNE=1 SIR_CLOCK_PIN=1`; every hash today's,
5e6318e4 bench and every fire, 008d70a0 tone; the fires are the same, 11 of 256 and 150 of 4096):

| trk | adsp-2146x main | pruned, pinned | adsp-2156x main | pruned, pinned |
|---|---:|---:|---:|---:|
| bench (256): total / kernel | 139.8 / 102.3 | 134.1 / 96.7 | 159.7 / 119.5 | 154.2 / 115.4 |
| held tone (4096) | 151.5 | 145.9 | 170.7 | 165.7 |
| every fire (256) | 524.1 | 492.7 | 544.1 | 530.8 |

The fire cost is the same (exact iteration 414-418 / 436-442 cycles); every fire falls with the kernel's II and a
shorter guard routine entry. Against the hand loop's best clean-room total (84.0 / 94.0) trk is 50 / 60 above: the
kernel's II (86 / 104 against 64 / 70) and the 35-40 cycles a sample outside the kernel loop (4.28).

**What is left.** On its own bound the engine is 12 / 30 above (86 / 104 against 74). Of the description's 20 ALU
statements above G1, 13 are the frozen levels and their fold, the price of not firing while a level matters; a
kernel per mode (one without the level tests while no level is on, the edge picking which) would take them out of
the quiet modes, at the cost of a second search and a second binding. The skew pair needs the last iteration inside
the kernel (4.23). The envelope pair needs a gather that costs what it saves while the shares read the total
envelope in both lanes.

### 4.33 One kernel per mode: the level tests out of the quiet calls (REQ-TC-1050..1058, drafts, 2026-12-16)

Agent modes1. 4.32 left 13 of the description's ALU statements above G1's in the frozen levels and their fold: the
envelope level `t40*E - t41`, the three shares `s*p - s*q + off` with `0.01*E`, and the steps of the fold that join
them. They are there for the samples when a mode is on (trk: a period is latched and valid), and they cost the same on
every other sample. `SIR_CLOCK_MODES=1` binds such a loop to a second kernel without them and lets each call pick.

**What a mode is.** Nothing trk-specific: a level test is a flip test of a frozen value (4.14, `table::flip`), and
its coefficient words have cases `[(a.on, ..)]`, the condition on the frozen integer words under which the frozen value
depends on the guessed compare. Its *need* is the union of those conditions (`modes::need`); the loop's *modes* are
the union of the needs of its level tests (`modes::modes_of`). The plan keeps its flip tests last
(`Plan::levels`, the number of them, `table::build` joins them after the others), so they are found without a
search. trk: the five valid flags of the latched periods (`iRec20`, `iRec36`, `iRec52`, `iRec68`, `iRec84`), one
literal `w != 0` each. A loop whose modes are empty or contain an always-true condition, or whose plan keeps rows,
keeps one kernel (REQ-TC-1051, REQ-TC-1057).

**The quiet plan** (`modes::quiet`, REQ-TC-1050). The plan's tests without the level tests, and in their place one
*force* test (4.9): a test without differences whose value is its coefficient word, `-1.0` (`0xBF800000`) while any
mode is on, `+inf` otherwise. The guard therefore fires on every sample while a mode is on, and the routine runs the
exact iteration; while no mode is on the dropped tests could not have fired (their coefficient words are the inactive
constant). So the quiet kernel is sound in every mode, not only in the quiet ones: a call that starts quiet and in
which a mode switches on fires to its end.

**The proof** (REQ-TC-1052). For each dropped level test with need `N`, `modes::drop_obligation` is the function of
the frozen words that is 1 when `N` holds and the force's value is above zero (the guard quiet)
(`cmp.gt force(words), 0.0 AND N(words)`, with `table::quiet`); the ledger must discharge "never 1". It is built by the code that emits
the test (`table::coef_value`, `table::mode_cond`), as the row and flip obligations are (section 3). trk's are in
`crates/sir-smt/proofs/obligations.sir`, with the template for loops of 1 to 8 one-word modes
(`sir::clock::mode_drop_obligation`, `ledger.rs` `mode_drop_obligations_are_recorded`); z3 and cvc5 discharge each in
well under a second. Without a proof the loop keeps one kernel.

**The binding** (`bind_planned`, `bind::Alt`, `bind::reopen`, REQ-TC-1053, REQ-TC-1054). The plan's kernel is bound
as before. The end of the preheader it wrote (`cbr ok -> run | slow`) moves into a block of its own and the
preheader gets back its branch into the loop, so the second binding finds the loop as the first did; the quiet
kernel is bound with the names `_<kernel>q` (`_ckcomputetrk_1q`, `_ckcomputetrk_1q_cold`, `_ckcomputetrk_1q_exact`),
its own instance in the reserve after the first's and its own part in program memory. Its preheader test is
`ok && !modes` with the mode words as the preheader leaves them (`bind::modes_off`; with one-word modes the words are
or-ed and compared once, `modes::modes_on`, REQ-TC-1058); its fallback is the moved block: the first kernel when its
own test holds, else the plain loop. Each run path marks the other kernel's instance dirty (the words its resident
table words read are changed by the other's calls): the quiet path stores 0 into the first's dirty word, and the
first's path goes through the quiet kernel's fallback, which clears the quiet one's. When the first kernel keeps
words for the program between calls (4.31), the quiet path takes them back first instead (`bind::other_back`, its
take-back under its dirty word), as the fallback loop does. The quiet kernel keeps its words too: `owned` and the
residency analysis do not count the first kernel's binding (`resident::Loop::sibling`), which runs only after the
quiet kernel's fallback took its words back. On trk both kernels keep 33 record words and 48 shadows. Both keep every table word resident.
If anything of the second binding fails, the preheader gets the first binding's end back and the trace says
`one kernel: ...` (REQ-TC-1057).

**What runs while a mode is on.** Three choices: the plan's kernel (this design), the plain loop, or the exact
iteration (the quiet kernel alone, `SIR_CLOCK_MODES=2`, a measuring setting). On the held tone a mode is on in 3599 of
the 4096 samples and at the entry of 112 of the 128 calls (native probe of trk.c: one switch off -> on, none back),
so what runs there decides the tone. The plain loop runs about 505 cycles a sample on the tone (4.30), the plan's
kernel 96, the exact iteration over 600 a fire; measured below, the plan's kernel. A mode that switches on inside a
call costs forced fires to the end of that call (14 on the tone, about 1.5 cycles a sample); a kernel that hands the
rest of the call to the other one at the fire would save them, which needs the engine's kernel to return early from a
fire (not implemented: the next step if the tone is to gain).

**The gain decision and the profiles** (`clockgain::decisions`, `pair`, `joined`, REQ-TC-1055). Each kernel is a bid
(`Request::pairs_with` names the first for the quiet one). Each is weighed as in 4.27 and 4.30; the profile lines of
the two (each kernel has its own key; the profile run counts its own routine, kernel and exact iteration) are added
up for both, so the rate is the loop's. The quiet kernel is then kept only with its first, and only when it costs no
more than the first at the same rate and with every sample firing. The estimate does not see the forced fires after
a switch inside a call (above).

**Measured** (trk `trkp`, `SIR_CLOCK=1 SIR_CLOCK_KERNEL=1 SIR_CLOCK_GAIN=0` with the call guard, record, swing, prune
and pin, the kept words of 4.31 on; main d501e0ff against this; `--fast`, cycles a sample; hashes today's in every
row: bench 5e6318e4, held tone 008d70a0):

| | main 2146x | modes 2146x | main 2156x | modes 2156x |
|---|---:|---:|---:|---:|
| kernel II (bound 74 / 63 without the levels) | 86 | 86, quiet 75 | 104 | 104, quiet 90 |
| bench (256), all calls quiet | 128.7 | 118.3 | 148.7 | 138.9 |
| held tone (4096) | 140.2 | 141.5 | 159.8 | 161.9 |
| every fire (256) | 487.2 | 478.7 | 525.5 | 527.9 |

Before main took the kept words (main f6ae85cb, neither kernel keeping): bench 134.1 -> 123.6 / 154.2 -> 143.9, tone
145.9 -> 147.0 / 165.7 -> 167.8, every fire 492.7 -> 484.1 / 530.8 -> 533.4; the quiet kernel alone
(`SIR_CLOCK_MODES=2`): bench 122.7 / 143.1, tone 545.6 / 562.3, every fire 483.2 / 524.1.

Fires: bench 11 in both; the tone 150 -> 164 (134 of the first kernel, 30 of the quiet one: 16 quiet calls, one
of them with the switch). Per fire the quiet kernel's routine is shorter on the 2146x (80 against 96 cycles a fire;
2156x 110 against 106) and its exact iteration dearer (every fire 246 against 230 cycles, 241 against 223: about 20
more instructions a fire, spread over the iteration and the refill of the second instance, not one cause found). With
every sample firing the lower II wins on the 2146x (-8.5) and loses on the 2156x (+2.4, 0.5%): the every-fire worst
case of the clocked build rises there. The quiet kernel alone was below main on both (483.2 / 524.1 against 492.7 /
530.8), so the rise is what carrying the second kernel costs a call (the mode test, the other kernel's take-back or
dirty mark, the longer preheader), not the quiet kernel's fires. The quiet kernel alone is no option for the tone:
with every sample of an active mode firing it runs 545.6 / 562.3 there. Firmware and factory builds (`-fwcet-safe`)
clock nothing, so their worst case is today's. The gain decision refuses the quiet kernel when its every-sample-fires
estimate is above the first's (above), but the estimate counts instructions and not the call's extra, so a few
cycles may pass it. On the tone the preheader's mode test and the forced fires after the one switch cost more than
the quiet calls save (12.5% of the samples): +1.3 / +2.1.

**Compile time** (cold cache, the engine's search, swing core): the quiet kernel 144 s on the 2146x and 429 s on the
2156x, beside the plan's kernel (both together about 2.5 and 7.5 minutes; with the cache under a second each). The
2156x quiet search is above the 2-3 minutes a loop the owner accepts; its attempts budget is the plan kernel's.

**Against the hand loop** (84.0 / 94.0): the bench is 118.3 / 138.9, 34 / 45 above; the quiet kernel's II (75 / 90)
against the hand loop's 64 / 70 and the 35-40 cycles a sample outside the kernel loop (4.28) are what is left.

**Checks.** Off by default: the 192 listings are identical (`ident.sh`, 0 differences). `clockk_sim.rs`
`modes_switch_and_match_the_interpreter`: the loop of `clock_table`'s LEVELS over an instance with a reserve, in
calls of 5, 11, 16, 9, 3, 20 and 0 samples over an input that is quiet, loud with zero crossings and quiet again (calls
start with the mode off and on; it switches on and off inside calls and between them, checked in the interpreter),
bound to two kernels, on both CPUs, with the call guard and with every sample firing, each with and without a
record (with it the first kernel keeps its 3 record words between calls, 4.31, and the quiet path takes them back):
outputs and instance as the interpreter's. Unit tests: `modes::a_flip_test_is_needed_under_its_cases`, `clockgain`
`a_quiet_kernel_is_weighed_against_its_first` and `the_lines_of_two_kernels_add_up`.

### 4.34 The flip: the pass on by default (REQ-TC-944, REQ-TC-1080, 2026-12-16)

Agent on2, the owner's decision. `SIR_CLOCK` and `SIR_CLOCK_KERNEL` default to 1 in `sir::clock::settings`; every
other default is the table's, with three choices:

- `SIR_CLOCK_UNPROFILED` stays 2 (4.30): without a clocking profile a kernel is kept only when every sample firing
  costs at most twice the plain loop, so an unprofiled build loses at most about 2x on an unknown input, to first
  order. A profiled build (`-fclock-profile-use`, sharc-bench `--clock-profile-out`) gets the measured decision.
- `SIR_CLOCK_HOME` and `SIR_CLOCK_LAZY_SHADOWS` are 0 (REQ-TC-1080). Kept words and lazy shadows (4.31) leave the
  record's words and the shadows in the kernel's instance between calls; the fallback loop and the `init` functions
  take them back. The ownership rule (`Loop::owned`) sees the module's own functions only: code outside the module
  that reads an instance word through the instance pointer it passed in, after a call and without an `init` call
  first, reads a stale value. Programs written before 4.31 do not follow that contract, and the compiler cannot tell
  whether they do, so with the pass on by default the take-back does not cover every outside read. Cost: about 5.4
  cycles a sample on trk (bench 128.7 / 148.7 with them, 134.1 / 154.2 without). A build whose program meets the
  contract sets both to 1.
- `SIR_CLOCK_MODES` stays 0 (4.33: the held tone and the 2156x every-fire case are slower with it).

`-fwcet-safe` and `-Os` keep today's loops (4.25); `SIR_CLOCK=0` is the build without the pass.

**Listings.** The identity check (the sharc-bench kernels, the integration programs and trk; both CPUs; `-O2`,
`-O2 -ffast-math`, `-Os`; no setting given) against main 9b894d3d: 0 of 192 differ. The gain decision weighed
trk.sir's loop four times and refused it each time: with `-O2 -ffast-math` (II 290 / 360, every sample firing 938 /
1050 against 2 x 163 / 173, no break-even rate) and with `-O2` (no estimate: the exact iteration calls
`__sharc_fdiv`; the guard obligation of that form is not in the built-in ledger, so the compile also warns and keeps
the exact rows). No other loop reached the decision. The golden hashes, budgets and the ledger do not move.

**trk** (`trkp`, sharc-bench `--fast`, cycles a sample adsp-2146x / adsp-2156x, nothing set but the search cache;
fires 11 of 256 on the bench, 150 of 4096 on the held tone; every hash today's: 5e6318e4 bench, 008d70a0 held tone):

| build | bench | held tone | decision |
|---|---:|---:|---|
| main 9b894d3d | 192.0 / 205.9 | 517.9 / 499.6 | (no pass) |
| default, unprofiled | 192.0 / 205.9 | 517.9 / 499.6 | plain: every sample firing 461 / 466 > 2 x 163 / 173 |
| default, with its bench profile | 134.1 / 154.2 | 145.9 / 165.7 | kept: 122 / 141 a sample at 4.3%, plain loop 182 / 196 measured |

With the bench's profile the held tone is 3.5 / 3.0 times faster and the bench 30% / 25% faster; the kernel is the
table's (II 86 / 104), as 4.32's K without kept words.

**Compile time** (a shared 8-thread machine with the test suite and other agents' jobs running beside it, so
upper bounds): trk (`trkp.sir`, `-O2 -ffast-math`, empty kernel cache, the defaults) 108 s on the adsp-2146x and
167 s on the adsp-2156x, against 20 s / 21 s for main; `trk.sir` in the identity check (two compiles at a time
beside the test suite) 294-373 s, of which the `-O2` compiles search for a kernel the estimate cannot weigh. A warm
compile (`SIR_CLOCK_CACHE`) is seconds.

### 4.35 Profiles by default, and the decision before the search (REQ-TC-1090..1095, drafts, 2026-12-17)

Agent prof2, the owner's decision: a default measurement and a default build get the profiled decision of 4.30,
and the compile does not search for a kernel the decision will refuse.

**The flow.**

1. `sharc-bench PROGRAM` (no profile option) builds the program as a profile run's build
   (`-fclock-profile-generate`). When that build binds a clocked loop, it runs the program in the simulator on the
   measured input, with the plain build beside it, and writes each module's lines to `MODULE.clockprof` beside the
   module (`--sim A.c,B.sir`: `B.sir.clockprof`). Lines of the same function and key are replaced; other lines (the
   other CPU's, other options') stay, so one file serves both CPUs. Then it compiles with the profile and measures
   (REQ-TC-1090). A program with no clocked loop is measured from the profile run's build (it is the default
   build); nothing is written and nothing is compiled again. `--clock-profile-out FILE` writes FILE instead,
   `--clock-profile-use FILE` measures with a profile written before, and `--no-clock-profile` measures with the
   unprofiled rule. These three exclude each other. `--all` and `--update-budgets` measure without a profile.
2. `sharc-cc X` compiles with `X.clockprof` when it exists and no `-fclock-profile-use` or `-fno-clock-profile` is
   given, and says `note: clock profile X.clockprof (beside the source; -fno-clock-profile ignores it)`
   (REQ-TC-1091). A line whose key is not the loop's (an edited loop) is ignored with a note (REQ-TC-1022).
3. `sharc-build` passes `-fclock-profile-use`, `-fclock-profile-generate`, `-fno-clock-profile` and `-fwcet-safe`
   to every compile. A C input's profile is found by sharc-cc; a Faust program `NAME.dsp` is compiled with
   `NAME.dsp.clockprof`. Firmware and factory builds use `-fwcet-safe`, which wins over every profile: no loop is
   clocked (REQ-TC-1095).

A profile run's build and `-fwcet-safe` never read a file beside the source.

**The decision before the search** (REQ-TC-1092, REQ-TC-1093, `clockgain::gated`, setting `SIR_CLOCK_PRESEARCH`,
default 1). Without it, the driver compiles with every bound loop's kernel searched, then compiles plain, then
decides. trk.sir's loop was searched (II 290 / 360) and refused every time: 297 s / 206 s at `-O2` and
369 s / 245 s at `-O2 -ffast-math` (adsp-2146x / adsp-2156x). Now the driver first compiles with each loop bound to
a stand-in (`clockk::deferring`). The stand-in is the request's description with no search: no code, its table words
from the description in data memory after the elapsed count. Then it compiles plain, and for each loop takes:

- T, the plain loop's least path, and the plain function around its loop;
- C, the bound function's cost around the call less the plain one's. This comes from the stand-in, whose instance
  words are the fewest at the lowest offsets, so a kernel's caller is never cheaper;
- the exact iteration's typical path. It is a kernel's own exact iteration but for where the kernel's words are;
- II_min, the description's lower bound on the initiation interval (`sharc_ksyn::bound`, the same forms the
  search tries), capped at today's instructions.

The decision is refused before the search when any of these holds:

- there is no cost estimate, or the exact iteration calls out or has a loop. This is what the decision after the
  search refuses too;
- II_min reaches today's instructions: no kernel. The other loops are then compiled as before, and when the build
  without the refused loops is not the plain one (a reserve's init functions), the driver runs the full search;
- II_min + C/n >= T: the kernel loses at any fire rate;
- with no measured rate, II_min + C/n + exact > `SIR_CLOCK_UNPROFILED` x T: every sample firing costs more than the
  bound. A loop the profile names is weighed after the search, with its measured rate.

Each term is a lower bound on its counterpart after the search, so a loop refused before the search would have been
refused after it, and the listing is the one the search gave. The loops the check does not refuse are searched and
decided as before, with the refused ones left plain (`with_refused`). A search runs once a compile; the second
compile reads it from memory (REQ-TC-1094). Paired loops (4.33) are not decided before the search. Note:
`kernel _ckcomputetrk_1: before the search: II at least 105 and +730 in the caller at least over 32 samples = at
least 128 cycles a sample at no fire, the plain loop at least 163; every sample firing at least 363 with the exact
iteration's 235: the loop stays plain: no measured rate, and every sample firing costs more than 2 times the plain
loop (326)`.

**Listings.** With no profile beside a source, the identity check against main 94afcb40 (the sharc-bench kernels,
the integration programs and trk; both CPUs; `-O2`, `-O2 -ffast-math`, `-Os`; no setting given) finds 0 of 192
differing. The golden hashes, budgets and the ledger do not move. clock_beside.rs checks the band program, both
CPUs. Its busy profile refuses the kernel and its quiet one keeps it. The file beside the source is picked up with
the same listing. `-fno-clock-profile` and a stale file give the plain listing. A refusal before the search (bound
0.1) runs no search and gives the listing of `SIR_CLOCK_PRESEARCH=0`. A kept kernel gives the same listing with the
check on and off.

**trk** (`trkp`, sharc-bench `--fast`, cycles a sample adsp-2146x / adsp-2156x, nothing set but the search cache;
every hash today's: 5e6318e4 bench, 008d70a0 held tone):

| sharc-bench run | bench | held tone | profile written |
|---|---:|---:|---|
| default (a profile run on the measured input) | 134.1 / 154.2 | 145.9 / 165.7 | fires 11 of 256 / 150 of 4096 |
| `--clock-profile-use` the bench's profile | | 145.9 / 165.7 | (none) |
| `--no-clock-profile` | 192.0 / 205.9 | | (none) |

The default run gives the profiled numbers of 4.34 with no option: the bench 30% / 25% faster than main, the held
tone 3.5 / 3.0 times. The bench's profile decides the held tone as its own does. The default run takes about
160 s / 130 s with a warm search cache (the profile run's build, two simulator runs, the final compile, the
measured run), against about 90 s / 70 s without a profile.

**Compile time** (trk.sir, cold: no search cache, nothing set; main and the branch one after the other, on a
shared 8-thread machine):

| trk.sir | main 94afcb40 | this branch | listing |
|---|---:|---:|---|
| adsp-2146x `-O2` | 262 s | 70 s | the same (refused before the search: the exact iteration calls `__sharc_fdiv`) |
| adsp-2146x `-O2 -ffast-math` | 309 s | 61 s | the same (refused before the search: every sample firing at least 363 > 326) |
| adsp-2156x `-O2` | 208 s | 53 s | the same (as on the adsp-2146x) |
| adsp-2156x `-O2 -ffast-math` | 211 s | 55 s | the same (every sample firing at least 365 > 346) |

What is left is the compile with the stand-ins (about 23-26 s: the clocked function's back end, without a search)
and the plain compile (about 15 s), against about 17 s for `SIR_CLOCK=0`. The four compiles ran one at a time at a
load of 1.2-2.9; main's compiles for the identity check took 297 / 369 s (adsp-2146x) and 206 / 245 s
(adsp-2156x). A loop the check does not refuse costs the stand-in compile on top of today's search.

### 4.36 The hand-off: the quiet kernel leaves when a mode turns on (REQ-TC-1100..1106, drafts, 2026-12-17)

With two kernels (4.33) a call that starts with the modes off runs the quiet kernel to its end, and a mode that
turns on inside it costs a forced fire on every sample left (14 on the held tone). trk's quiet guard is a tracked
call guard: a fire already ends at a sample boundary, with the routine having run the rest of the sample and the
refill (docs/design/ksyn.md 3.6). The hand-off adds three things:

- **The leave word.** The quiet plan's force coefficient (4.33) is `-1.0` exactly while a mode is on, and the routine
  refills it for the next sample. `Quiet::force_word` exposes it. `KernelDesc::with_leave` adds `leave TAB.tN` for that
  table word to a tracked guard without skew pairs. No obligation is added: the leave condition is the force's.
  `SIR_CLOCK_LEAVE` (default 1) turns it on; it only matters with `SIR_CLOCK_MODES=1`. The search's cache key ignores
  `leave`, so trk replays its cached schedules (no cold search).
- **The resume block.** With the leave, `bind_planned` first puts a block between the preheader and the header. Its
  parameter is the first sample, and it becomes the loop's preheader (`resume_block`). Both bindings compute from it
  what they computed from the start: the run tests, the pointers and the count. `Count` accepts the parameter as
  its start.
- **The resume.** After the quiet kernel's call, commit and tail (record copy-back, shadows), the bound block loads
  the kernel's `left` word (`Bound::left_word`). If it is above zero, it enters the resume block again with
  `bound - left`, else it goes to the header as before. There the preheader's mode test sends the call to the plan's
  kernel. That kernel is dirty after the quiet kernel's calls and refills; its other kernel's words are taken back
  first, as in 4.31. If fewer samples are left than its least count, the call goes to the fallback loop. Every path is
  exact from any start, so the resume needs no new proof. Each pass runs at least one sample, so it ends.
  A's refill is not duplicated: A's code is in the resume block once.
- **The gain decision** (`clockgain::pair`, REQ-TC-1104) charges a leaving quiet kernel its hand-off: one more call of
  the first kernel (its call and what the caller adds) per hand-off. Each hand-off needs one of the quiet kernel's
  fires and makes one call of the first kernel, so the profile bounds them by the fewer of the two (at most one a
  call). The forced fires it saves are already absent from the measured fires.

Tests:
- crates/sharc-ksyn/tests/validate.rs: every course with the leave at every routine call (forced fires included),
  plus mutations.
- crates/sharc-cc/tests/clockk_sim.rs `modes_hand_off_at_every_sample_and_match_the_interpreter`: the modes loop
  with a lazy counter (a tracked call guard), the mode turning on at every sample position 0..10 of a call, a first
  call before it and an empty call after it; both CPUs, with and without a record. Outputs and instance (with the
  counter) match the interpreter's.

Measured (trk, sharc-bench defaults: the profile run on the measured input, `--fast`; cycles a sample, 2146x / 2156x;
hashes bench 5e6318e4, held tone 008d70a0 in every row):

| | main (MODES=0) | MODES=1, the hand-off |
|---|---:|---:|
| bench (256) | 134.1 / 154.2 | 123.9 / 144.3 |
| held tone (4096) | 145.9 / 165.7 | 145.5 / 166.2 |
| every fire (`SIR_CLOCK_FIRE=1`, 256) | 192.0 / 205.9 | 192.0 / 205.9 |

- With every sample firing, the gain decision keeps no kernel in either build, so that row is the plain loop.
- On the tone the hand-off saves 14 forced fires (164 -> 150) and 1.2 c/s on the 2146x (gain off: 147.0 -> 145.8).
- The two kernels' caller still costs about 1.4 c/s more a sample (the mode test and the second run test a call).
  merge_pure (one value per pure instruction of the shared preheader) takes 14 instructions a call off the 2156x
  path and 0.8 c/s off its bench, but not its tone.
- **`SIR_CLOCK_MODES` stays 0.** The 2156x held tone is 0.5 c/s slower than main, and the rule is: faster bench on
  both CPUs, a tone not slower, every fire not higher. Refusing the quiet kernel on the 2156x would keep its tone but
  lose its bench gain, so that fails the rule too.
- Next steps for the tone: the caller's per-call cost (the mode test, the dirty marks), and the first kernel's
  dearer fires in the two-kernel build (4.33).

### 4.37 The caller of two kernels: the mode test first, the marks under the refill (REQ-TC-1120..1122, 2026-12-18)

Agent modes2. After 4.36 the 2156x held tone was 0.5 c/s slower with `SIR_CLOCK_MODES=1` than without it, and the
caller `_computetrk` cost 12.0 against 10.6 c/s. The simulator's cycles by instruction (sharc-bench `--json`, trk on
the tone, 2156x) put a call with a mode on at 373 cycles of the caller against main's 335:

- the mode test and the conjunction `ok && !modes`: five loads, four ors, the not and the and, a taken branch (about
  9 cycles);
- the quiet kernel's fallback on the way to the plan's kernel: a store of 0 into its dirty word, the plan kernel's
  run test again, a taken branch (about 8);
- the resume block's join (4.36: the first sample a block parameter, so the pointers are added at run time): about 4
  (the caller with `SIR_CLOCK_LEAVE=0` runs 11.3 against 11.5 c/s); a binding of its own for the resume would cost a
  second copy of the plan kernel's call site, so it stays;
- three more callee saves (I10, I11, M8) of the larger function: 6.

Two changes, both only where a loop has two kernels (`SIR_CLOCK_MODES=1`):

- **The mode test first** (`bind::dispatch`, REQ-TC-1121). The preheader branches on the mode test alone. A mode on
  goes to the plan kernel's binding at once; with the modes off a block of its own tests the quiet kernel's run test,
  whose fallback enters the plan kernel's binding as before. The choice is the same as with `ok && !modes`; a call with
  a mode on tests nothing of the quiet kernel's.
- **The marks under the refill** (`bind::mode_on_target`, `Added::fills`, REQ-TC-1122). Each kernel's calls change
  words the other's resident table words are computed from, so 4.33 marked the other kernel dirty on every call (a
  store of 0 into its dirty word). Now each kernel marks the other where it refills: in the block that stores its own
  resident words when its dirty word is zero, before it sets that word to one. A kernel sets its dirty word only
  there, so at most one of the two is set, and a kernel whose dirty word is set has had no call of the other since its
  refill: its resident words are current. The plain loop changes the same words, so the way from the plan kernel's
  binding to the plain loop clears the quiet kernel's word too (the quiet kernel's own fallback already did). A call
  with a mode on goes from the mode test straight to the plan kernel's run test. Where a kernel keeps words for the
  program between calls (4.31, `SIR_CLOCK_HOME=1`), the take-back of 4.33 stays as it was.

Tests (`clockk_sim.rs`):
- `modes_switch_and_match_the_interpreter` (the modes switch on and off inside calls and between them, over resident
  table words in the program's instance, both CPUs, with and without a record and every sample firing) and
  `modes_hand_off_at_every_sample_and_match_the_interpreter` pass.
- `modes_mark_each_other_where_they_refill` (new): in the bound caller, on both CPUs, two dirty words, and every block
  that sets one also clears the other. With the plan kernel's refills not clearing the quiet kernel's word (a
  mutation) it fails; the simulator runs above still pass then, because no word the quiet kernel's table reads changes
  in one of their plan kernel's calls.

Measured (trk, sharc-bench defaults as in 4.36; cycles a sample, 2146x / 2156x; hashes bench 5e6318e4 and held tone
008d70a0 in every run):

| | main (MODES=0) | MODES=1 before (4.36) | MODES=1 now |
|---|---:|---:|---:|
| bench (256) | 134.1 / 154.2 | 123.9 / 144.3 | 123.9 / 144.3 |
| held tone (4096) | 145.9 / 165.7 | 145.5 / 166.2 | 145.3 / 165.3 |
| every fire (`SIR_CLOCK_FIRE=1`, 256) | 192.0 / 205.9 | 192.0 / 205.9 | 192.0 / 205.9 |

- The caller on the 2156x tone: 12.0 -> 11.4 c/s (the mode test first alone: 11.5); a call with a mode on 373 -> 358
  cycles.
- Some cycles move with the code's addresses on the 2156x (its branch target buffer): the plan kernel's exact
  iteration has the same listing in both builds and costs 670 -> 662 cycles a fire, `_bench_run` +7 cycles a call.
- The quiet kernel's calls on the bench are not slower (the bench has no call with a mode on).

**`SIR_CLOCK_MODES` is 1 by default** (REQ-TC-1120). The rule of 4.36 holds on both CPUs: the bench is faster
(-10.2 / -9.9 c/s), the held tone is not slower (-0.6 / -0.4) and every fire is not higher (equal; with every sample
firing the gain decision keeps no kernel in either build). `SIR_CLOCK_MODES=0` gives the one-kernel build. A loop gets
a second kernel only where it has level tests with a proved drop and the gain decision keeps both, so an unprofiled
build keeps none, as before (4.34). The 192 listings of the identity check (no profile) are identical with the flip, so their outputs are
too; trk with its profile gives bench 5e6318e4 and held tone 008d70a0 (the measurements above, and the default build
without the variable: 2156x tone 165.3). The cold search of a second kernel adds to the compile time of such a
loop (trk's 2156x quiet kernel: about 7 minutes cold, 4.33; under a second from the cache). Firmware and factory
builds (`-fwcet-safe`) clock nothing, so their listings are unchanged.

### 4.38 The quiet kernel's limiter, and the unpinned description (REQ-TC-1130, REQ-TC-1131, 2026-12-18; REQ-TC-1180, draft, 2026-12-19)

Agent quiet1, main b9f6ecf8. trk's quiet kernel (`_ckcomputetrk_1q`, the bench's kernel) is II 75 / 90 (adsp-2146x /
adsp-2156x) on a bound of 64 (55 multifunction multiplies, 61 ALU operations, 1 single, 2 alone; buses 56;
recurrence 29 / 53). The hand-derived description G1 (bound 54) gets 63 / 75 from the same engine: the engine's loss
above its bound is about the same on both (11 / 26 against 9 / 21), so the quiet description's remaining op count
(the high-pass in both lanes, the skew pair of 4.23; the envelope pair) and the adsp-2156x's own loss are the two
gaps. The first miss of each II (`KSYN_CLIMBLOG`):

| | adsp-2146x | adsp-2156x |
|---|---|---|
| *Times* (the pair packing) | 64-69 (70-71 with addressing) | 64-77 |
| *Registers* | 72-74: 24-28 live values against 15 | 78-89: 28 -> 16 live from 78 to 84; from 86, 15 / 15 with no group excess and still no colouring |

At 86-91 on the adsp-2156x the exact colouring's unsatisfiable cores are role-group cores, never circular-arc wrap:
16-18 of 17-20 units narrowed to a role group, half of them computed values held 10-32 rows in a group of three or four
registers. Probes (not kept): an exact colouring that chooses each packed commutative op's operand order with the
registers never colours a miss of the greedy groups; dropping the groups of computed values (an upper bound for
register copies) colours no II below 90 either; dropping those of loaded values colours one state at 86. Spill rounds
4, the exact times (200000 conflicts an II: *Times* at every II tried) and an exact rewrite that re-reads the band
outputs after their stores (85 / 97) do not help. The multiplier's second role group has three registers, as the pin
of 2.0 (4.32) holds r7: the quiet description with 2.0 loaded instead gets 77 / **86**, trk's first kernel 88 / 109
against 86 / 104. The engine is not monotone in the description (ksyn.md 5.7), and which form wins differs by
kernel and CPU, so the compiler can search both and keep the shorter.

**Mechanism** (`SIR_CLOCK_UNPIN=1`, off by default). `KernelDesc::unpinned` (REQ-TC-1130) gives the description with
each pin replaced, where it stood, by a load of the first table entry holding the constant's bits in both lanes
(none when a pin has no such entry); the entry is in the table either way, so the binding and the setup code are the
same. `clockk::make` (REQ-TC-1131) also searches that description (its own search, cache record and validation, as
the program-memory and data-memory forms of 4.26) and keeps its kernel when its iteration is shorter; a tie keeps the
pinned one.

trk (`sharc-bench`, the regp6 search caches, so each run also searches the unpinned descriptions cold; cycles a
sample; hashes 5e6318e4 and 008d70a0 in every run):

| | adsp-2146x main | `SIR_CLOCK_UNPIN=1` | adsp-2156x main | `SIR_CLOCK_UNPIN=1` |
|---|---:|---:|---:|---:|
| quiet kernel II / first kernel II | 75 / 86 | 75 / 86 | 90 / 104 | **86** / 104 |
| bench (256) | 123.9 | 123.9 | 144.3 | **140.7** |
| held tone (4096) | 145.3 | 145.3 | 165.3 | 164.9 |
| every fire (`SIR_CLOCK_FIRE=1`, 256) | 192.0 | 192.0 | 205.9 | 205.9 |
| bench run, wall (s) | 164 | 339 | 224 | 387 |

Off by default: the adsp-2146x keeps its kernels (the bench is not faster there), and each kernel's cold search is
done twice (about +80 s a kernel on the adsp-2156x). With the setting off the 192 listings are identical.

**On by default on the adsp-2156x only** (REQ-TC-1180, agent unpin2, 2026-12-19). Measured again with today's
defaults (the lean fire, the written-through record, the lean call, MODES; the call1 search caches; cycles a sample;
hashes 5e6318e4 and 008d70a0 in every run):

| | adsp-2146x `SIR_CLOCK_UNPIN=0` | `=1` | adsp-2156x `SIR_CLOCK_UNPIN=0` | `=1` |
|---|---:|---:|---:|---:|
| quiet kernel II / first kernel II (pinned; unpinned) | 75 / 86 | 75 / 86 (77 / 88) | 90 / 104 | **86** / 104 (86 / 109) |
| bench (256) | 118.5 | 118.5 | 138.4 | **135.0** |
| held tone (4096) | 139.3 | 139.3 | 160.4 | **159.5** |
| every fire (`SIR_CLOCK_FIRE=1`, 256) | 192.0 | 192.0 | 205.9 | 205.9 |

The cost is the second search: with trk's four adsp-2156x records taken out of the cache (an otherwise idle machine,
`SIR_CLOCK_JOBS=4`), the first kernel's search took 83.6 s pinned and 128.8 s unpinned, the quiet kernel's 62.9 s and
44.0 s: about +173 s for trk's loop, +86 s a kernel on average, the worst kernel about two minutes. A cached kernel
costs nothing more (each form has its own cache record).

So `SIR_CLOCK_UNPIN` has its own default on a CPU (4.25): 1 on the adsp-2156x, 0 on the adsp-2146x, where the
unpinned kernels are never shorter and the second search would only cost time. `clockk::with_unpinned` reads it with
`settings::number_on` for the CPU of the kernel; a value set in the environment still wins on both CPUs. The adsp-2146x
listings are identical; so are all 192 listings (none of them makes a kernel without a profile). `SIR_CLOCK_UNPIN=0` gives the single
search on the adsp-2156x.

### 4.39 The lean fire: saves only where the routine writes (REQ-TC-1150..1152, drafts, 2026-12-19)

Agent fire5, main 49e27405. On the adsp-2146x bench trk's quiet kernel fires 11 times in 256 samples, at about 607
cycles a fire (2156x: 671): the kernel's fire code and restart about 69, the shim 80 (2156x: 113), the exact
routine 459 (492). Of the routine's 459, 28 were its prologue and epilogue: the ten callee-saved data registers. Of
the shim's 80, the saves of ten DAG registers (seven DAG1 registers through R0) and four circular lengths. Neither
protects anything for trk:

- A guard that exits on its fire (an exit or tracked guard, `Kernel::exits_on_fire`) holds nothing in a data register
  across the call (`call_regs`: live 0); the kernel enters again and sets its pins there. Its own frame already saved
  the callee-saved data registers for its caller, and restores them on every way out.
- The shim saved every caller-saved DAG register the kernel names, and the base and index of each circular buffer,
  because the routine is compiled later: the shim did not know which of them the routine writes. trk's routine writes
  I4, I12 (its return) and I13; B0, I0, B1, I1, B4, B12 and M4 were saved for nothing, and the routine never uses I0
  or I1, so L0 and L1 need not be zeroed.

**Mechanism** (`SIR_CLOCK_LEAN_FIRE`, on by default since REQ-TC-1152; with the fast fire path, 4.21):

- *Scratch data registers* (REQ-TC-1150). `clockk::scratch_routine` gives the callee-saved data registers the
  kernel's frame saves (`Kernel::saves`) when the kernel exits on its fire, none otherwise; `Bound::scratch` carries
  them to the routine's `FuncAttrs::fire_scratch`, and the frame pass (`frame::saved_regs`) does not save those.
- *The shim trimmed to the routine* (REQ-TC-1151). Each DAG save and restore of the shim carries a comment
  `//@w REGS ROUTINE`, each circular length `//@u I<c> ROUTINE`. When the module is emitted every function is
  finished, and `clockk_shim::trim` drops a `w` line when the routine writes none of its registers and a `u` line when
  it neither reads nor writes the index register; else the line is kept without its comment. A circular buffer's
  index register is guarded by its base register too (writing B loads I); a callee-saved index register by its base
  alone, since the routine keeps it itself. Where the routine's registers are not known (a call, whose callee may
  write B registers; inline or verbatim assembly; an indirect jump other than the return; a routine not in the module)
  every line stays. The assembly is valid with the comments, so nothing else needs to read them.

Tests: `clockk_sim` `lean_fires_match_the_interpreter` (with the setting: the quiet kernel's hand-off at every sample
position 0..10 of a call, with and without a record, and the lazy counters' forced fires under exit and call guards,
with and without fast fire and a record, against the interpreter, both CPUs; the lean listing has no comment left,
a shorter shim and no routine save of a register the kernel saves); `clockk_shim` unit tests
`a_mark_keeps_what_the_routine_writes`, `a_length_stays_where_the_routine_uses_its_index`,
`an_unknown_routine_keeps_every_save` (a `touches` that skips a call, the mutation, fails it).

trk (sharc-bench defaults: the profile run on the measured input, `--fast`; cycles a sample; hashes bench 5e6318e4 and
held tone 008d70a0 in every run):

| | adsp-2146x main | `SIR_CLOCK_LEAN_FIRE=1` | adsp-2156x main | `SIR_CLOCK_LEAN_FIRE=1` |
|---|---:|---:|---:|---:|
| bench (256) | 123.9 | 121.7 | 144.3 | 141.7 |
| a bench fire: shim + routine | 80 + 459 | 50 + 441 | 113 + 492 | 67 + 476 |
| held tone (4096) | 145.3 | 143.2 | 165.3 | 164.7 |
| every fire (`SIR_CLOCK_FIRE=1`, 256) | 192.0 | 192.0 | 205.9 | 205.9 |

With every sample firing the gain decision keeps no kernel, so that row is the plain loop in both builds. On the
adsp-2156x held tone the plan kernel's routine runs 17 fewer instructions a fire but its branches stall 24 cycles more
(the code moved; the branch target buffer, 4.37), so the tone gains 0.6 there against the bench's 2.6. The search
is not touched: the kernels and the compile time are today's.

**On by default** (REQ-TC-1152): the bench is faster on both CPUs (-2.2 / -2.6), the held tone not slower (-2.1 /
-0.6), every fire equal, the compile time the same. `SIR_CLOCK_LEAN_FIRE=0` gives the shims and routines of before.
The 192 listings of the identity check (no profile, no kernel) are the same.

### 4.40 A record kept and written through (REQ-TC-1170..1172, drafts, 2026-12-19)

Agent call1, main 16dd98b4. With the lean fire (4.39) trk's quiet kernel is called 8 times in 256 samples on the
bench, and a call of `_computetrk` costs about 425 cycles outside the kernel (13.3 c/s). The largest part is the
record (4.17): its 33 words copied into the kernel's instance before every call (about 52 cycles), back after it
(about 45), and the shadows stored from the homes the copy back just stored (about 70). Kept words (4.31,
`SIR_CLOCK_HOME`) remove all three: trk's bench 121.7 / 141.7 -> 116.6 / 137.1 with `SIR_CLOCK_HOME=1
SIR_CLOCK_LAZY_SHADOWS=1`. They stay off by default because code outside the module would read stale words (4.34).

**Written through** (`SIR_CLOCK_WRITE_THROUGH=1`, off by default; `bind.rs` `keeps_through`, `Keep::through`). The
record stays in the kernel's instance from call to call, as with kept words, but the program's words stay current:

- the copy in is in the refill, the block that runs when the dirty word is zero (before the first call, after an
  `init` function, the fallback loop or the loop's other kernel, 4.37) or a watched word changed (4.28); the stores
  before each call no longer clear or copy the record's words (REQ-TC-1170);
- after every call the words the loop's body stores are copied back (`copy_back_stored`, REQ-TC-1171): the kernel
  and the exact iteration store only what the loop stores, so a record word the loop never stores holds what the
  refill copied in, in both instances;
- each shadow whose home is such a word is stored from the value the copy back loaded (`fused_shadow`,
  REQ-TC-1172): one load for the home and the shadow, where the backend reloaded the home it had just stored.

No take-back is needed, so the rule is the residency rule of 4.16 for writes alone (`Loop::foreign`): no other
function stores a record word or passes out its address, the loop's function stores none outside the loop (its
shadows among those stores) and gives the instance to no call there, and no lazy commit (4.22) stores one; reads by
any code are fine. Else the trace says "the record is copied in on every call: ...". Not with a skew tail (the tail
runs the loop on the program's words after the call), as kept words. With `SIR_CLOCK_HOME=1` kept words win.

Tests: `clockk_sim` `written_through_records_match_the_interpreter`: with the setting, the quiet kernel's hand-off at
every sample position 0..10 of a call and the two kernels that switch modes inside calls and between them (each
kernel's refill marks the other, so neither keeps a record the other's calls changed; the harness reads the instance
with no `init` call), the lazy counters' forced fires (exit and call guards, fast fire or not, record or not), and the
resident program (two instances in turn, an `init` function between calls, a call that takes the fallback loop) under
six guards, read through an `init` function and, in `open_module`, without one, against the interpreter on both
CPUs; the listings differ from the setting's off. In `writer_module` a function that is not an `init` function writes
words of the hot path: the listing is the setting's off (with the check of `foreign` removed, the mutation, it is not).

trk (sharc-bench defaults with `SIR_CLOCK_LEAN_FIRE=1`, `--fast`; cycles a sample; hash 5e6318e4 in every run; the
trace: "the kernel keeps its record of 33 words, 33 written through after each call"):

| bench (256) | adsp-2146x | `_computetrk` | adsp-2156x | `_computetrk` |
|---|---:|---:|---:|---:|
| lean fire | 121.7 | 13.3 | 141.7 | 13.3 |
| and `SIR_CLOCK_WRITE_THROUGH=1`, without the fused shadows | 119.9 | 11.5 | 140.3 | 11.9 |
| and the fused shadows | 119.2 | 10.9 | 139.3 | 11.0 |
| kept words and lazy shadows instead (4.31; the bound with the contract) | 116.6 | 8.2 | 137.1 | 8.8 |

The kernels, the routines and the search are not touched: the compile time is today's.

**On by default** (REQ-TC-1174): with the lean fire on, the bench is faster on both CPUs (121.7 / 141.7 -> 119.2 /
139.3), the held tone too (143.2 / 164.7 -> 140.5 / 161.9; hash 008d70a0), every fire equal (192.0 / 205.9: the gain
decision keeps no kernel there), the compile time the same. Unlike kept words it asks nothing of code outside the
module. `SIR_CLOCK_WRITE_THROUGH=0` gives the copy in and back of every call.

### 4.41 The lean kernel call: saves its callers make and need nothing of (REQ-TC-1173, draft, 2026-12-19)

Agent call1. A kernel saves the callee-saved registers it writes in its frame and restores them on every way out, as
any C function does, and so does the bound loop's function that calls it: trk's quiet kernel saves 21 registers on
each call, 16 of which `_computetrk` saves too. The kernel is the compiler's own leaf, called from its binding only,
so whether one of its saves protects anything is known once the module's functions are finished.

**Mechanism** (`SIR_CLOCK_LEAN_CALL=1`, off by default; `crates/sharc-cc/src/clockk_call.rs`). When the kernel is
made (`clockk::make`) each save and restore line of its frame (a callee-saved register to or from frame words
`0..frame_ctx`, `DM(-2-j, I6)` or `PM(-2-j, I12)`) gets a comment `//@s REG KERNEL`. When the module is emitted
(`emit_file_asm`, beside the lean fire's trim of 4.39) a marked line goes when every call of the kernel is in one of
the module's finished functions (at least one), each such caller's frame saves the register (`MFunc::frame_saves`,
set by `frame::finish`; it restores it for its own caller on every way out), has no inline or verbatim assembly and
is no interrupt handler, and the register is not live after any of its calls of the kernel (`slp_tv::live_after`
over the finished code). Else the line stays without its comment. Nothing before emission changes: the caller's
allocation, the kernel's schedule and its search are today's. A fire's routine whose scratch registers are the
kernel's saves (4.39) clobbers them inside the call, which the dead-after-the-call rule already allows.

Tests: `clockk_call` unit tests `the_save_area_alone_is_marked`, `a_save_goes_where_the_caller_saves_and_needs_nothing`
(a trim that ignores liveness, the mutation, fails it), `an_unknown_caller_keeps_every_save`; `clockk_sim`
`lean_calls_match_the_interpreter` (with the setting: no mark left and fewer kernel saves in the hand-off program's
listing; the hand-off at every sample position 0..10, the two kernels switching modes, the lazy counters' forced
fires and the resident program under six guards against the interpreter, both CPUs).

trk (sharc-bench defaults with `SIR_CLOCK_LEAN_FIRE=1 SIR_CLOCK_WRITE_THROUGH=1`, `--fast`; hash 5e6318e4): the quiet
kernel keeps 9 of its 21 saves on the adsp-2146x (R3, I8, I14, I0, I2, M0..M3: live after the call, or not saved by
`_computetrk`); bench 119.2 / 139.3 -> 118.5 / 138.4 (kernel 84.7 / 102.3 -> 83.9 / 101.3 c/s).

**On by default** (REQ-TC-1175): the bench is faster on both CPUs (above), the held tone too (140.5 / 161.9 -> 139.3 /
160.4; hash 008d70a0), every fire equal (192.0 / 205.9), the compile time the same (only the emission changes).
`SIR_CLOCK_LEAN_CALL=0` gives the kernels' full frames.

### 4.42 The II descent: the kernel search tries below its first schedule from its own times (REQ-TC-1200, draft, 2026-12-19)

Agent mve1. The task was the quiet kernel's II (75 on the adsp-2146x, 86 on the adsp-2156x unpinned, against hand
assembly's 64 / 70 and a resource bound of 64), with rotating registers (modulo variable expansion) the candidate.
Measured first (ksyn.md 5.10): the IIs from 70 to 74 (78 to 85) get times but no registers, 24-35 values live
against 15; relaxing the rule that a value lives at most II cycles changes neither the IIs that fail nor why, so
expansion would not lower the II. Neither do more effort, attempts, stages or the exact times. What differs between
the II found and the ones below is the placement: the sweep's fresh placements at a tighter II hold 1.3 to 2 times
the register-rows its schedule at 75 does.

**Mechanism** (`SIR_CLOCK_DESCENT=N`, off by default; `KSYN_DESCENT` for the engine; ksyn.md 5.10). After the core's
sweep has a kernel, the N IIs below it run again, seeded with the kernel's own times placed again at the lower II in
their order, the rest of the II's rounds repairing as the sweep's do; a kernel found is the new best and the descent
goes on below it. In the cache key when on.

| trk, sharc-bench defaults (`--fast`) | adsp-2146x | adsp-2156x (`SIR_CLOCK_UNPIN=1`) |
|---|---:|---:|
| quiet kernel II, off -> `SIR_CLOCK_DESCENT=2` | 75 -> **74** | 86 -> **85** |
| plan kernel II | 86 -> 86 | 104 -> **101** |
| bench c/s (hash 5e6318e4) | 118.5 -> **117.7** | 135.0 -> **133.7** |
| held tone c/s (hash 008d70a0) | 139.3 -> 139.2 | 159.5 -> **157.0** |
| kernel search (`sharc-ksyn`, 2 threads), quiet kernel | 46 s -> 50 s | 90 s -> 93 s |
| kernel search, plan kernel (a loaded machine) | 2m47 -> 2m46 | 8m18 -> 9m39 |

Off by default (a draft requirement): the gain is 1 to 3 cycles an II, about 1 cycle a sample in the bench, for up
to about 1.5 more minutes a kernel. Hand assembly's 64 / 70 stays out of reach: the rest of the gap is the
description (the hand kernel has fewer operations: 52 ALU ops and 48 multiplies against the description's 61 and
55) and registers.

## 5. Requirements and decision (drafts, `model/`, status proposed)

- ADR-TC-CLOCK: clocked sample bodies (lifted equations, superset guard, exact cold path), off by default (before 4.25).
- ADR-TC-CLOCK-DEFAULT: one master switch, on by default (the flip done, 4.34), `-fwcet-safe` for firmware and factory builds (4.25).
- REQ-TC-790: lifting a qualifying loop body to equations and declining otherwise.
- REQ-TC-791: rate classification and the exact change condition (X1).
- REQ-TC-792: superset guard rows by weakening only, with a per-instance obligation (X2).
- REQ-TC-793: the guarded body is bit-identical to the original body (hot = simplified under the guard, cold = exact).
- REQ-TC-795: obligations as functions, discharged with sign-exact float arithmetic (`sir-smt`).
- REQ-TC-796: the mode-table guard: difference tests on carried coefficient words, each row proved (X3).
- REQ-TC-797: the proof ledger: a compile decides obligations from recorded texts and starts no solver.
- REQ-TC-798: lane classes of the hot equations (units, anti-unification with kept operand order, pairs).
- REQ-TC-830: the guard of a lane kernel as a fold with an integer last step, proved per shape.
- REQ-TC-831: the kernel description of a clocked loop's hot path, over the instance in place.
- REQ-TC-832: lane pairs across iterations (skew pairs) for units in series.
- REQ-TC-833: binding a clocked loop to a kernel; the exact iteration as a function.
- REQ-TC-834: the kernel hook of the compiler and its fallback.
- REQ-TC-835: the split of an iteration into a part ahead and the rest, with its obligation.
- REQ-TC-836: the shim from a kernel's fire code to a C ABI function.
- REQ-TC-861: the kernel instance of a bound loop is a block of the call; no static storage.
- REQ-TC-862: the guard call lists what the routine's function reads and writes.
- REQ-TC-863: the pairing validator bounds the terms of a load (found with the routine of trk).
- REQ-TC-864: only the level rows of an active mode are forced; an edge, proved, keeps its test.
- REQ-TC-865: the tests of a call guard read their words before the hot stores.
- REQ-TC-866: the simulator harness of the tests takes the processor; bound loops run on both.
- REQ-TC-867: levels are frozen: the integer of a level condition is carried, computed at the edges from
  guessed compares, with a proved flip test per compare.
- REQ-TC-868: a claim that chooses between two sound forms is a question: a no is recorded and not reported.
- REQ-TC-869: with a reserve the kernel's instance is in the program's instance, its resident table words
  stored once per initialisation (4.16).
- REQ-TC-900: the hot path's instance words as a record of the kernel's instance, copied in and out per call
  (4.17).
- REQ-TC-930: a front end's reserve in program memory per instance (`reserve .. pm AT N`, sharc-faust
  `--reserve-pm`) holds the part of the kernel's instance in program memory (4.18).
- REQ-TC-931: with such a reserve the record and the tables are described on either bus, so the engine
  chooses (4.18).
- REQ-TC-932: a record on either bus contends for each bus's broadcast register with the regions fixed on
  that bus (4.18).
- REQ-TC-933: values of the hot path that change at edges only are carried words (4.19, `SIR_CLOCK_HOIST=1`).
- REQ-TC-934: a frozen latch whose other arm changes at edges only is a carried word (4.19).
- REQ-TC-935: the compares of stepping counters with edge values as one deadline test (4.20, `SIR_CLOCK_DEADLINE=1`).
- REQ-TC-936: a word a call guard keeps that a test loads is loaded once (4.19).
- REQ-TC-951: the fast fire path builds a bound kernel's routine (4.21, `SIR_CLOCK_FAST_FIRE=1`).
- REQ-TC-952: an exit guard's exact iteration from the equations: no shadow stores, guarded groups, stores in order.
- REQ-TC-953: ors of gated integer terms test the cheap factors first (4.21).
- REQ-TC-954: table words stored again as they are computed, mode-off groups skipped by a sentinel word (4.21).
- REQ-TC-955: the rest of a call guard without the shadow stores it does not read again (4.21).
- REQ-TC-956: a guard shim that saves only the DAG registers the kernel holds (4.21).
- REQ-TC-937: lazy counters and lazy latches of a bound loop, a carried budget instead of the deadline test (4.22,
  `SIR_CLOCK_LAZY=1`).
- REQ-TC-938: the obligations of lazy counters, budgets and lazy latches (4.22).
- REQ-TC-939: a budget or elapsed clause on a kernel description's guard (4.22, ksyn.md 3.6).
- REQ-TC-940: a kernel's segments bounded by its budget, forced fires and the elapsed word (4.22).
- REQ-TC-941: validation of budgeted kernels with forced fires (4.22).
- REQ-TC-942: the commit of lazy words at a fire and after the kernel's call (4.22).
- REQ-TC-985: the ahead closure of a skew pair and its record objects in the kernel description (4.23).
- REQ-TC-986: the ends of a skewed kernel: A(0), N - tail kernel iterations, the loop's own last iterations (4.23).
- REQ-TC-987: a fire of a skewed kernel runs the exact iteration and then A(k + 1) (4.23).
- REQ-TC-988: the split of a skewed iteration checked before binding (4.23).
- REQ-TC-989: the resident table kept across the loop's own last iterations by a snapshot of the words it reads (4.23).
- REQ-TC-1005: a call guard's rest from the equations, the shorter of it and the copy of the blocks taken (4.28,
  `SIR_CLOCK_REST=1`).
- REQ-TC-1006: the rest of a call guard refilled by slices (4.28).
- REQ-TC-1007: resident table words that read a shadow read its home (4.28, `SIR_CLOCK_WATCH=1`).
- REQ-TC-1008: table words that read words other code may change, resident under a watch (4.28).
- REQ-TC-1009: the record's words not cleared before the copy in (4.28, `SIR_CLOCK_COPYIN=1`).
- REQ-TC-1030: the record's words kept in a resident kernel's instance from call to call (4.31, `SIR_CLOCK_HOME=1`).
- REQ-TC-1031: shadow words stored before the code that may read them, not after every call (4.31,
  `SIR_CLOCK_LAZY_SHADOWS=1`).
- REQ-TC-1032: the fallback loop and the `init` functions take kept words back first (4.31).
- REQ-TC-1033: words kept only when no other code than the loop and the `init` functions touches them (4.31).
- REQ-TC-1034: a kept instance's lane y words and part address not stored on every call (4.31).
- REQ-TC-1035: the call guard, the record and the swing times by default (4.31, a proposal).
- REQ-TC-943: every setting of the pipeline and its default in one table; efforts, never times (4.25).
- REQ-TC-944: clocked loops bound to kernels by default, the measured configuration, the gain decision on (4.25, on
  by default since 4.34).
- REQ-TC-945: no clocked loop in a WCET-safe or size-optimised function, whatever the settings say (4.25).
- REQ-TC-946: the compiler option `-fwcet-safe` (and `-fno-wcet-safe`): today's code (4.25).
- REQ-TC-947: `-fwcet-safe` through sharc-build and sharc-faust (4.25).
- REQ-TC-948: the module's survey for clocking only when one of its functions may be clocked (4.25).
- REQ-TC-949: a kernel kept only when its cost estimate on the emitted code beats the plain loop (4.25).
- REQ-TC-1000: the gain decision weighs a typical fire (first order in the events), the worst one reported (4.27).
- REQ-TC-1001: the gain decision weighs what a call costs in the kernel and its caller (4.27).
- REQ-TC-1002: the fire rate of the gain decision is an assumption, per loop when given; one fire a call by default (4.27).
- REQ-TC-1003: the gain decision reports the every-sample-fires cost and the plain loop's longest path (4.27).
- REQ-TC-1020: a profile run's build keeps every clocked loop's kernel and names its code (4.30).
- REQ-TC-1021: with a profile, the gain decision weighs the measured fire rate, plain loop and fire (4.30).
- REQ-TC-1022: a stale clocking profile line is ignored with a note (4.30).
- REQ-TC-1023: a kernel at the assumed fire rate is held to a bound on its every-sample-fires cost (4.30).
- REQ-TC-1024: sharc-bench measures a clocking profile in the simulator without changing the code (4.30).
- REQ-TC-1025: one flow from the profile run to the final compile; sharc-build passes the options (4.30).
- REQ-TC-1026: a clocking profile is a text file whose lines add up (4.30).
- REQ-TC-1050: a clocked loop with level tests bound to a second kernel without them (4.33).
- REQ-TC-1051: a loop's modes taken from the cases of its level tests (4.33).
- REQ-TC-1052: dropping a level test proved in the ledger (4.33).
- REQ-TC-1053: the kernel a call runs chosen by the modes at the call's entry (4.33).
- REQ-TC-1054: the two kernels of a loop have their own instances and routines (4.33).
- REQ-TC-1055: the gain decision weighs a loop's two kernels together (4.33).
- REQ-TC-1056: a loop's modes switching on and off checked on the simulator (4.33).
- REQ-TC-1057: a loop whose second kernel cannot be built keeps its first (4.33).
- REQ-TC-1058: the modes of a call tested with one compare where they are integer words (4.33).
- REQ-TC-1080: a default build keeps no instance word of a bound loop out of the program's instance after a call (4.34).
- REQ-TC-1090: sharc-bench measures a program with a clocked loop with the profile of its own input (4.35).
- REQ-TC-1091: sharc-cc and sharc-build read the clocking profile beside a source (4.35).
- REQ-TC-1092: the decision refuses a loop before the kernel search when no kernel can be kept (4.35).
- REQ-TC-1093: a decision before the search gives the listing the search would (4.35).
- REQ-TC-1094: a kernel search runs once a compile (4.35).
- REQ-TC-1095: -fwcet-safe wins over every clocking profile (4.35).
- REQ-TC-1100: a tracked kernel guard may leave its kernel after a fire (4.36, ksyn.md 3.6).
- REQ-TC-1101: the kernel validator checks a leave at every fire of every course (4.36).
- REQ-TC-1102: the quiet kernel leaves on its force word (4.36).
- REQ-TC-1103: the loop resumes from the first sample the quiet kernel left (4.36).
- REQ-TC-1104: the gain decision charges a leaving quiet kernel its hand-off (4.36).
- REQ-TC-1105: the kernel search's cache key ignores the leave clause (4.36).
- REQ-TC-1120: a loop with level tests bound to two kernels by default (4.37).
- REQ-TC-1121: the mode test of a loop with two kernels is a branch of its own (4.37).
- REQ-TC-1122: the two kernels of a loop mark each other where they refill (4.37).

## 6. Gates (S2)

| gate | target |
|---|---|
| bench | trk <= 92 / <= 100 comp c/s (adsp-2146x / adsp-2156x), hashes 5e6318e4 short, 33cb0aaf long |
| held tone | below today's compiler on the same simulator |
| default | guard on by default only if held-tone trk <= today |

Default (section 4.34, the owner's decision): the pipeline is on by default, the gain decision on the emitted code
(4.27) weighs each kernel, and without a clocking profile the unprofiled bound (4.30, `SIR_CLOCK_UNPROFILED=2`)
refuses a kernel whose every-sample-fires cost is above twice the plain loop, so an unprofiled build loses at most
about 2x on an unknown input (none is kept unprofiled today; trk stays plain). A profiled build
(`-fclock-profile-use`) gets the measured decision and keeps trk's kernel where it wins. Kept words and lazy
shadows are off by default (4.34). A loop with level tests gets a second kernel for the calls that start with no mode
on (`SIR_CLOCK_MODES=1` by default since 4.37). Firmware and factory builds give `-fwcet-safe`: their listings are
today's.
(Before 4.34 the pipeline was off by default and the flip waited on measured wins; the history is in 4.25.)

## 7. Status (2026-12-17)

`sir::clock` is in the pipeline after the first `canon_loops` of the function stage, on by default (sections 4.25
and 4.34): every setting and its default is in `sir::clock::settings`, a kernel is kept only when the gain decision
keeps it (unprofiled: under the bound of 4.30), `SIR_CLOCK=0` gives the build without the pass, and a function
compiled with `-fwcet-safe` or `-Os` is never clocked. sharc-bench profiles by default and writes the profile beside
each module, which sharc-cc and sharc-build then read, and a loop the decision cannot keep is refused before the
kernel search (4.35). The entries below from before 2026-12-15 describe the pass
when each stage was off by default, and those before 4.34 the master switch off.

- Faust trk: lifted (188 stored words: 100 held, 5 counters, 48 shadows, 35 tick), 105 assumptions, 31 rows. Hot
  block: 80 mul, 71 add/sub, 7 max, 6 abs, 11 float compares, 90 loads; fast block: 39 stores. This is the
  operation count design F derived by hand from the C (80 mul, 71 add/sub, 7 max, 6 abs, 11 tests).
- Bit-identical: 5e6318e4 (256 samples) on adsp-2146x and adsp-2156x, 33cb0aaf (32768 samples).
- The cold path runs on few samples of the bench (its instructions execute once or twice in 256 samples).
- Through today's backend alone the clocked trk is **slower** (658 / 671 comp c/s against 189.6 / 203.3): the 31
  rows are integer logic on mode words (about 120 `cmp`/`and`/`or`), and the hot block is neither paired nor
  packed (587 instructions per sample). The pass therefore stays off; the gates of section 6 are decided by the
  kernel producer, not by this pass.
- rotary, tape_echo, shimmer: decline (the body does not lift: ring accesses under conditions), unchanged.

Mode-table guard (2026-12-13, clock2): on, with `SIR_CLOCK=1`, when a prover is registered (sharc-cc does).
trk: every row becomes a proved difference test (section 2.4), no integer operation in the hot block; compile time
of trk.sir 0.7 s with the ledger (section 3.1; 1.5 s when the four row obligations are proved in update mode). Hot block with every compare: 95 mul, 91 add/sub, 17 max, 10 min, 6 abs,
1 compare. Through today's backend (comp c/s, adsp-2146x / adsp-2156x, one run each; hashes 5e6318e4, 33cb0aaf,
008d70a0 in every row):

| variant | bench (256) | held tone (4096) |
|---|---:|---:|
| today's compiler | 189.6 / 203.3 | 505.2 / 486.1 |
| exact rows (`SIR_CLOCK_TABLE=0`) | 658.1 / 671.1 | 845.9 / 824.9 |
| table, one compare per row (`SIR_CLOCK_ROWS=1`) | 544.0 / 604.5 | 768.8 / 801.9 |
| table, every compare (default with `SIR_CLOCK=1`) | 386.4 / 467.8 | 835.1 / 882.0 |
| the same, guard always firing (`SIR_CLOCK_FIRE=1`) | 698.1 / 750.8 | |

Every clocked variant is still slower than today's code on this backend (about 220 unpaired float operations per
sample), so the pass stays off and the gates of section 6 are open: they are decided by the kernel producer. Rows
with every compare help the bench (a crossing fires at the edge) and not the held tone, where the level tests
hold on every sample (section 4, frozen selects).

Lane classes (2026-12-13, clock3, clock4): sections 4.3 and 4.4 (tests as units, the fold); analysis only, the
generated code is unchanged.

Next, in order: flip guards as designed in section 4 (rows with every compare, frozen integers, deadlines), the
kernel description producer with lanes, lazy counters.
