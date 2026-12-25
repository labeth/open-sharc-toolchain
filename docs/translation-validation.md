# Translation validation

## In plain words

An optimising compiler rewrites a program many times before it emits code. Every rewrite is
supposed to keep the program's meaning, and a rewrite that doesn't is a miscompile: the
program you get does something other than the program you wrote. Tests catch some of
these, but only for the inputs they happen to try. Two real examples from this compiler:

- a DO loop whose body ended in an if/else ran **once instead of 8 times**, because the
  loop's end was placed before the label one branch jumped to (open question 23);
- loop promotion wrote a 40-bit float back to memory after a loop that **never stored it**,
  changing bits the program never touched (open question 22).

Translation validation checks each rewrite as it happens. After every optimisation pass, a
checker takes the function before the pass and the function after it, and asks a
mathematical solver: *is there any input for which these two compute something
different?* There are four possible answers:

- **no** — the pass was correct for this function, for every input (`PROVEN`), or for
  every input on which no loop runs more than *k* times (`PROVEN-UP-TO-K`, when the loops
  could only be checked by unrolling them *k* times). A call is taken to come back, so a
  rewrite that is wrong only when a called function ends the program is not found;
- **yes, here is one** — the solver gives concrete inputs; we run both versions in the
  reference interpreter on those inputs, and if they really differ, compilation stops with
  a `COUNTEREXAMPLE` and a small test case for the compiler developers;
- **perhaps** (`UNCONFIRMED`) — the solver gives inputs, but the interpreter shows no difference
  on them. The checker is less exact than the interpreter in some places, so this can be a false
  alarm; it can also be a real fault that the interpreter does not show, such as a read moved
  past a call that writes the word. The compiler always prints a warning with the function and
  the pass, and writes the test case. Every such case needs a person to look at it;
- **don't know** (`UNKNOWN`) — the question was too hard within the time limit, or it
  involves something the checker does not model exactly (see below).

It does not prove the optimiser correct in general, only each compilation it watches. But
it catches a wrong rewrite in the function where it happens, at compile time, before
anything runs.

Use it with `sharc-cc-tv` (the `sharc-cc` driver with the checker built in):

```text
sharc-cc-tv -fvalidate -O2 -S x.c        # or SHARC_CC_VALIDATE=1 / SHARC_CC_TV=1
SIR_TV_REPORT=report.txt  ...            # per-pass summary appended at the end
SIR_TV_VERBOSE=1          ...            # one line per checked pass
SIR_TV_K=4  SIR_TV_TIMEOUT_MS=30000      # loop bound and per-query time limit
SIR_TV_STRICT=unconfirmed                # UNCONFIRMED fails the compilation too
SIR_TV_STRICT=1                          # UNCONFIRMED and UNKNOWN fail it
SIR_TV_OUT=dir                           # where counterexample test cases go
```

Plain `sharc-cc` does not depend on the checker or on any solver.

## What is checked

| Level   | Steps                                                                                       | Method |
|---------|---------------------------------------------------------------------------------------------|--------|
| `sir`   | every pass of `sir::opt::optimize` per function (fold_constants, simplify, mem2reg, dce, fold_branches, remove_unreachable, remove_dead_params, load_cse, div_pow2, div_const (see below), hoist_loop_constants, canon_loops, if_convert, unroll_small_loops, full_unroll, split_slots, combine_offsets, ring_idioms (with -fcircbuf), wrapped_rings (by default, ADR-TC-RING-DEFAULT), remove_dead_cycles, licm, version_loops, promote_loop_memory, rem_counters, strength_reduce), `inline_calls` per changed function (also across files in a `--whole-program` build: the callees' copies are in the module), and module-level IR passes registered after `sir` optimisation (e.g. the e-graph pass) | SMT equivalence, bounded loops, replay in `sir::Interp` |
| MIR     | `peep::fill_delay_slots`, `peep::finish_loops`                                              | product simulation over the `mirsim` control semantics, all trip counts |

Not yet checked: the MIR steps that change data computation (`simd::vectorize`,
`sched::pipeline`, register allocation, `peep::run`, `pack`): their before/after needs a
data semantics of machine instructions (mirsim's), which the MIR check abstracts away.

Register allocation has its own checker instead (`regalloc::check_assignment`, below "The
register allocation checker"). It proves, for every input, that the allocated code reads the
values the code given to the allocator reads: the copy coalescing, the spill, split and
rematerialisation rewriting and the register assignment together.

### `div_const`: exhaustive testing instead of SMT

`sir::opt::div_const` (division and remainder by a constant that is not a power of two
become a magic-number multiply, Granlund and Montgomery 1994) runs under `-fvalidate` like
every pass, but its queries are as a rule `unknown`: proving `x / d` equal to the high word
of a 64-bit product, shifted and corrected, takes the bit-blasting solvers past the 30 s
budget for every 32-bit `d` tried (9 of 10 functions of a division corpus unknown, none
refuted). It is covered by testing instead, which for a 32-bit dividend can be complete:

- `sir` tests/div_const.rs `project_divisors_every_dividend`: every divisor the project's C
  uses (tests/data/divisors.txt, collected from the project's application C at -O2; rerun
  the collection when those sources change), each for all 2^32
  dividends, the emitted sequence modelled step for step on the host;
- the same model for every 256th dividend of 26 more divisors, signed and unsigned, and for
  every dividend of one divisor of each kind (ignored test `every_dividend`);
- the interpreter tests that tie the IR the pass emits to that model (edge and pseudo-random
  dividends against `sir::arith`'s division for about 80 divisors);
- the construction itself is a published, proven one; the sampled divisors only guard the
  implementation of it.

## Technical detail

Crates: `sir-smt` (terms, `sir` semantics, solvers), `sir-tv` (function equivalence),
`sharc-cc-tv` (driver hook, MIR check). Hook points are `sharc_cc::hooks` observers
(`sir::opt::optimize_observed`), so the compiler's own files only carry the event calls.

### Encoding of `sir` (sir-smt `sem`)

Every value is one bit-vector: `i1` 1 bit; 32-bit scalars and pointers 32; `i64/u64/f64`
64; `f40` 40 (the register pattern); `acc` 80 (MR2:MR1:MR0); `circ` 96 (len, base, ptr);
`v2*` 64 (two lanes). Each pure instruction is encoded case by case after
`sir::interp::eval_pure` and `sir::arith`:

- integer add/sub (wrapping, signed saturation, unsigned saturation for `u32/uq32`),
  multiply, signed/unsigned division and remainder with the run-time conventions for
  zero divisors (`x/0` all ones, `x%0 = x`; signed via magnitudes), neg/abs with optional
  saturation, min/max, `clip`, bit operations, shifts for every amount (`lshift`/`ashift`
  semantics: |n| >= 32 gives 0 or the sign fill; `shr` by the wrapping negated amount),
  rotate, `clz`;
- fractional q31/uq32 multiply through the 80-bit product (SSF doubles it), rounding at
  bit 32 ties-to-even, saturation; accumulator MAC (plus/minus, rounding), `acc.rnd`,
  `acc.sat`, `acc.get`; 64-bit arithmetic; circular-buffer `circ.add` (PGR 6-22);
  vectors lane by lane; compares (signedness from the type);
- floats at the bit level where it is cheap and exact: compare (unordered with NaN, `ne`
  true), negate, absolute value, min, max, copysign, f32 `clip` (denormal flush, NaN gives
  all ones, signed zeros as in `arith`), `f32 -> f40`; integer/fractional conversions;
- rounding float arithmetic (add, sub, mul, div incl. `div.fast`, sqrt) and float
  conversions are **uninterpreted functions** named by operation, type and flags: two
  applications to equal operands give equal results. When every operand is a constant,
  `eval_pure` computes the exact result instead.

Every encoding is checked against the interpreter on random and edge operands (through a
term evaluator, and through both solvers on a sample).

### Memory, calls and the observable result (sir-tv `encode`)

- DM and PM are word memories (arrays from 32-bit addresses to 32-bit words). Globals and
  functions are at the addresses the interpreter assigns, so models replay directly. The
  initial memory is arbitrary except readonly globals, which hold their initializers.
- Stack slots whose address never leaves the function (used only as load/store address,
  pointer-arithmetic base, select operand, compare or difference, or block argument that
  stays into the same slot) live in a separate local memory, zero on allocation (an
  indeterminate value in C, chosen as zero on both sides; `mem2reg` uses zero). Other
  (escaping) slots live in DM in a frame below a symbolic frame pointer `fp`, one free
  variable per query with the declared range [stack bottom + 4096, stack top] of the
  interpreter's stack region (`Ctx::ranged_var`: every solver leg asserts the range, and
  the term simplifications use it to tell frame addresses from globals). The layout is
  shared by both sides: the validated function's slots get canonical offsets keyed by
  (value number, size) over the slots of both functions, so a pass that removes other
  slots (`mem2reg`) does not move the ones that stay; slots of expanded callees are
  allocated below them. Choosing the source's layout this way is sound because C allows
  any layout of distinct objects, and `fp` is free, so no fixed address is assumed. The
  local slots of the entry block get canonical local-memory addresses keyed the same way
  (other local allocations, e.g. in callees, are placed below them), so a slot that stays
  has one address before and after `mem2reg` removed others.
- Reads skip stores whose address provably differs (term layer, `Ctx::distinct`): an
  address is decomposed into `base + off + r` with `r` in `[0, span]` (`Ctx::addr_form`):
  sums peel the operands whose value range their shape bounds (`x & m`, `x urem n`,
  `x >> s`, zero extensions, `ite`s of bounded terms, bounded terms plus, times or
  shifted by constants without wrap; `Ctx::range`). Two addresses of the same base differ
  when their arcs `[off, off + span]` do not meet modulo 2^32; so a struct field
  `dsp + 4101` is read past the store into a delay line `dsp + 5 + (iota & 4095)`. This is
  a plain bit-vector fact (no C object rule) and holds on both sides; sir-smt
  `tests/addr_intervals.rs` checks it on random terms and proves every range rule with
  both solvers.
- The frame window `[fp - W, fp)` has a size `W` fixed before the encoding (twice the
  canonical frame plus, when calls are expanded, every stack slot of the module; a larger
  frame gives UNKNOWN). The frame is fresh at the call: no argument and no initial memory
  word points into the window (`Ctx::exclude_window`: one fact per argument and per word
  read from the initial memories, asserted with every query, which also lets the term
  layer skip frame-slot stores for reads through such pointers) (a caller cannot hold a pointer into a frame that does not exist yet;
  integers that only happen to equal a frame address are still covered by other values of
  `fp`). It is dead after the return: its words are not compared, and neither is a
  returned value or result word whose source value points into it (a dangling pointer is
  indeterminate, C11 6.2.4p2). A target value pointing into the frame where the source
  has another value is a difference.
- Calls (direct and indirect), volatile loads/stores and intrinsics are uninterpreted
  functions of their operands, both memories and a "world" token, returning a new value,
  new memories and a new world. So calls keep their order, number and arguments, and a
  callee may change any memory except the local slots (frame condition).
- `unreachable` is undefined behaviour of the source: inputs reaching it are excluded.
  A reachable `open` block (one without an end) is a fault of the pass: the check gives no
  verdict on it and the compiler refuses the function (REQ-TC-1612).
- The result compared: return value, every DM word outside the dead frame, every PM word
  (all three except where the source value is a dangling frame pointer), and the world (the
  sequence of calls, volatile accesses and intrinsics).
- Replay runs the interpreter with its stack top at the model's `fp` (then the default top
  and the middle of the stack region, when the model's inputs point into the stack words
  the interpreter used, which no caller can do) and compares as above: the stack words the
  runs used and source values pointing into them are not compared. An external function
  (no body in the interpreter, e.g. `_sinf`) runs on both sides as the same function of its
  arguments that reads and writes no memory (a hash of its name and arguments; floats finite,
  magnitude in [0.5, 1)), one of the callees the uninterpreted calls stand for, so the runs
  go on past the call and the source's promise checks see the whole run. When these runs show no
  difference, two more have such a stand-in for every function called, the module's own too, which
  also changes each word that the runs are compared on. It leaves out constants, words about which
  the module or the function states a promise, and all words when the call is a `call.nomem`. This
  shows a load that was moved past a call. Two runs that both
  stop before their end (a callee without a stand-in, fuel, stack depth) give `UNCONFIRMED`: a
  correct pass may change the memory in the middle of a run (REQ-TC-550; mirror_taps'
  promote_loop_memory was a false counterexample that way).

Source assumptions (applied to the function before the pass only, since the pass may rely
on them but the result may not break them): an access through a pointer derived from a
global or slot stays inside that object (C11 6.5.6p8; externs are taken as 64 words, the
interpreter's layout), and every DM/PM access address is below 2^30 (no address wrap,
open question 14).

### Control flow and loops

Each function is unrolled into an acyclic graph: natural loops (from the dominator tree;
irreducible control flow gives `UNKNOWN`) run at most k times around their back edges per
entry, nested loops inside every copy of their parent; one more trip sets the "bound
exceeded" flag. States are merged at every node (if-then-else over the incoming edge
conditions), so the encoding grows with the unrolled graph, not with the number of paths.
The function after the pass gets a larger bound when needed (it may loop more, e.g. after
versioning), and if it can still exceed its bound where the source does not, the verdict
is `UNKNOWN`. A query that times out at k is retried at k/2 and then 1 (a weaker
`PROVEN-UP-TO`).

The unbounded proof runs first (`sir_tv::induct`, within `SIR_TV_INDUCT_MS`, default eight
query timeouts per function); the bounded check above finds counterexamples and is the
fallback. Both functions need the same number of loop headers and every stack slot in the
entry block. The headers correspond by block number when the sets agree, else in reverse
postorder; the blocks between them may differ (if-conversion, merged blocks). The loop
headers and the entry are cut points, and both functions run acyclic segments between
them. A side's state at a header is its memories, the header's block parameters and every
value of a dominating block; pure values are recomputed from their operands, the rest
(parameters, loads, call results) are free variables. The relation at a header is a set of
candidates:

- equalities of a value before and a value after (same value number, or header
  parameters by position); both sides share one variable;
- home words (`sir_tv::rel::Home`): a memory word before the pass that the function after
  it keeps in a register (scalar promotion; `mem2reg` of a local slot). The before side's
  memory is seeded as the after side's memory with every home word overwritten by its
  register; at every cut point reached each home must hold its register and every other
  word of the two memories must be equal (the register-memory invariant of Crellvm);
- facts on the before side's state (`sir_tv::rel::Fact`): the condition under which the
  function entry reaches the header (the run-time test of a versioned loop), a pointer
  advancing with a counter (`p - p0 = (i - i0) * k`), and a value staying on one side of
  its first-entry value. First-entry values are terms over the arguments and the initial
  memories, which a run never changes (ghost inputs), so the facts can state "this loop
  is the versioned copy whose output pointer misses the promoted words".

Home words come from the pass's witness (`sir::witness`, given by `promote_loop_memory`:
header, address, type) or, for headers the witness does not name, are guessed from the
loop-invariant addresses and local slots the before loop accesses; each is paired with an
after-side header parameter whose first-entry value is the word's first-entry contents.
Facts are guessed from the parameters' constant steps per trip. Nothing a pass says is
trusted: for each cut point, assuming the relation, both segments must branch alike,
re-establish the relation at every cut point they reach, and return equal results; a
failing candidate is dropped (Houdini) and the check repeats, any other failure (or the
budget) leaves the verdict to the bounded check. A relation that survives is inductive and
holds at the entry, so the verdict is `PROVEN` for every input and trip count; a wrong
witness only costs the unbounded proof (sir-tv `tests/induct_rel.rs` feeds a false one).
Passes that change the number of loops (unrolling, inlining) stay `PROVEN-UP-TO-K`, and so
do relations the candidates cannot express (a strength-reduced pointer `p = base + 4*i` is
not an equality between the two sides' values; a `circ` value is not yet a fact).

### Solvers (ADR-TC-017)

`sir_smt::solver::check` runs two independent legs and reports unsat (a proof) only when
both say unsat:

1. our own bit-blaster (`sir_smt::blast`: Tseitin CNF with hash-consed gates; memories and
   uninterpreted functions by lazy Ackermann reduction: solve, add the congruence
   constraints the model violates, repeat) with `z3 -dimacs` as a plain SAT solver;
2. `cvc5` on the SMT-LIB2 text.

z3's own SMT front end is not trusted: the Fedora 4.15.8 build mis-folds bit-vector
negation of constants of 32 or more bits with the top bit set (`(bvneg #xffffffc0)` is not
64 for it), so it answers some satisfiable queries unsat; its `bit-blast` tactic uses the
same simplifier. The query is kept as the regression test `known_bad_z3_query`, which must
answer sat on every leg. Every satisfying model is replayed in the interpreter before it
is called a counterexample; a model the interpreter does not confirm (possible through the
uninterpreted floats and calls) is `UNCONFIRMED`. With `-ffast-math`, `div.fast` and
`add.fast`/`sub.fast` are their own uninterpreted functions: a pass that keeps them is
proven, a pass that reassociated them would need the fast-math relaxation, which no `sir`
pass does (only the backend's SIMD reduction splitting, not checked here).

### The MIR check (sharc-cc-tv `mir`)

`fill_delay_slots` and `finish_loops` move instructions into delay slots (also past
unrelated instructions, e.g. into the return's delay slot), insert NOPs and place
hardware-loop end labels, but never change what a data instruction computes. The check
abstracts every data instruction into uninterpreted functions keyed by its assembly text:
each resource it writes gets `f(text, resource)` of everything it reads (`MI::defs_uses`
plus implicit resources: status flags for computations and conditional instructions, the
mode registers for computations and memory accesses, B/L of an updated index register,
memory; every written resource is also an input, since writes may be partial). NOP is the
identity. So independent instructions give the same values in either order and dependent
ones do not. Memory is a chain of stores with their addresses (base value plus offset); a
load skips stores that certainly hit other words: same base value with offsets two or more
apart (SIMD accesses touch two words), a global symbol against a frame access (I6/I7-relative:
the stack region holds no globals), or a frame linkage word (`DM(-1, I6)` return address,
`DM(0, I6)` caller's frame pointer, which hold no C object) against any other base. Stores to
different words are ordered canonically. Calls, assembly, `RFRAME`, `BIT`, SIMD switches,
status pushes, the shared `-Os` save/restore helpers and any instruction kind not modelled
are barriers (they read and write everything); `JUMP __sharc_restore_r<n>` returns.

Branch conditions are uninterpreted predicates of the status value (`NE` is not `EQ`, etc.),
DO trip counts uninterpreted values of the count register's value. Each product step runs
both programs until their program counter leaves the straight line (a taken branch
arrives, a loop goes back) or they return, under one shared choice of conditions and trip
counts (1..k exactly, or "more than k", which later counts down from k, so every trip count
is covered). Whenever the two abstract states are equal they are renamed to one canonical
state, which keeps the explored space finite; at the returns the states must be equal
(registers, memory, status, mode). The result is a proof for all inputs (`PROVEN`), or a
counterexample listing the choices (branch outcomes, trip counts) and the value that
differs. Control semantics are mirsim's (`mirsim::Sim::run`): two delay slots after a
delayed branch; the loop closes at the end address when no branch is taken or pending; a
branch out of a loop body does not pop the loop stack (6 deep). Before `finish_loops`, the
`LoopEnd` pseudo is the loop end. A return address a call pushes counts as equal on both
sides (returning after the call sequence is the fact checked, not the code address).

The answer to a condition is kept on a path as long as a side holds the status value or could
make it again: every value it was computed from is in a register or is a loaded constant (a
program may load the constant again for each question). When only one side has returned and
the other comes back to a state it was in, with every condition already answered, that side
never returns: a counterexample, although no state at a return differs. An endless loop that
makes a new value in every round reaches the budget instead (`UNKNOWN`).
`tests/mir_same_question.rs` checks both on the branches of the runtime's
`__sharc_fdiv_special`, with 96 seeded faults judged by the machine-IR simulator.

A pass may move the exit of a loop out of line, so that one side jumps where the other goes straight
on, and the two no longer stop at the same places. Two things keep them together:

- When the first run gives no answer, a second one ends every step at the labels that both programs
  have, however a side gets there, and at every way back. Where the steps end changes only how soon
  the states are equal, not whether an answer is right.
- The side ahead leaves its loop decisions (how many rounds, whether more follow) in a queue for that
  loop, and the side behind takes them from there instead of deciding anew. When the two do not ask
  the same questions in the same order, the sides have lost each other, and a difference at the
  return is `UNCONFIRMED`: the choices need not belong to one run.

The check does not follow the tests that compare pointers: a rewrite that is right only behind such
a test is refuted. An `UNCONFIRMED` difference fails the corpus.

`tests/mir_loop_exits.rs` checks this on a loop whose exit is moved: the layout is proven. Of 32
faults seeded in it that the machine-IR simulator shows (wrong exits, swapped conditions, lost
instructions), 29 are refuted. The other three keep the function from returning and reach the limit
of the check (`UNKNOWN`).

`tests/mir_reorder.rs` checks that swaps of independent instructions pass and swaps of
dependent ones are rejected.

This check takes a volatile access for a plain one, so it does not see two of them to different words
change places. That is the subject of the check in "Volatile accesses" below, which every compilation
runs.

### The register allocation checker (sharc-cc `regalloc::check_assignment`, `racheck.rs`)

Linear scan works from live intervals. A wrong interval, a missed call clobber, a wrong move
of a pointer between DAGs, a reload from the wrong slot or a store left out gives a register
that does not hold the value the code reads: a silent miscompile. The checker uses none of
the allocator's liveness, intervals or spill decisions. It compares the code the allocator was
given (before coalescing) with the final round's code (virtual registers, spill, split and
rematerialisation code in place) and the assignment chosen, in the manner of Rideau and Leroy
("Validating register allocation and spilling", CC 2010).

The allocator hands over an alignment, which the checker does not trust: for each final
instruction, the original instruction it is, or none if it was inserted. The checker accepts
only if

- the kept instructions are the original ones in their order, equal up to the renaming of
  virtual registers (opcode, immediates, addressing, labels and physical registers alike);
- every original instruction left out is an immediate load (a rematerialised constant) or a
  copy between virtual registers (coalesced);
- every inserted instruction is spill code: a load or store of a spill slot (a slot the
  original code never names, so nothing else reads or writes it), an immediate load, a
  register move, or an accumulator (MR0-MR2) or PX transfer. None changes the flags or other
  memory.

Left-out and inserted instructions change no control flow, so the two programs have the
control-flow graph of their merge. A forward must-analysis over that graph (`regalloc::cfg`,
DO loops included; intersection where paths meet) tracks for each location (a physical
register, the PEy complement of a data or accumulator register, a spill-slot word) what it
holds: the current value of an original virtual register, of an original physical register,
a constant, a word of a value (the parts of a spilled accumulator or 40-bit value), and its
PEy half.

- A kept definition gives the original register a new value: no location holds the old one,
  and the final register holds the new one. A kept copy also passes on what its source held.
- A left-out constant load makes every location holding that constant hold the register; a
  left-out copy makes every location of the source hold the destination too.
- Inserted code moves what locations hold: a reload gives the register what the slot word
  held, a store the reverse, an immediate load the constant. A 32-bit store keeps no 40-bit
  value whole.
- A call keeps the callee-saved registers (32 bits) and the spill slots and gives both
  programs the same new values in the registers it may write (`regalloc::clobbered_by`); no
  PEy half survives it.
- SIMD mode is taken along the control flow (`simd::simd_states`). There a data register write
  also writes the PEy complement and a slot access moves the next word too. The PEy half of a
  value is checked where it becomes visible: a `FromS` read-back and a store in SIMD mode.

Every read of an original register by a kept instruction must find its value in the location
the final instruction reads (a conditional definition counts as a read, `MI::defs_uses`).
This holds as far as `MI::defs_uses` lists every register an instruction reads and writes, and
frame slots of distinct stack slots do not overlap (frame.rs). It runs on every allocation in
debug builds (all the debug test suites), and with `SHARC_CC_CHECK_RA=1` in release builds
(the gates and the soak). For functions with 40-bit values it runs in every build: their
spill code goes through PX, which their own moves use too, and a mistake there gives a wrong
value without any other sign (v0.3.0 and v0.3.1 had one, `regalloc/pxsafe.rs`). A failure stops the compilation (`register allocation check of
@f: %vN read from R4, which does not hold it: ...`), except for a trial allocation of the
SIMD or pipelining decisions that puts stack accesses into a SIMD region: those are always
discarded (`simd::regions_clean`). The failure is recorded on the function, and choosing such
an allocation anyway is an error. The check adds about a third to compile time.

Test switches re-introduce allocation bugs that the checker must reject, while the same code
passes without them:

- `crates/sharc-cc/tests/remat.rs` `checker_catches_injected_allocation_bugs`:
  `regalloc_ignore_calls` (values live across a call in caller-saved registers),
  `spill_hoist_no_reload` (a value hoisted out of a loop without its reload);
- `crates/sharc-cc/tests/ra_check.rs`, the rewriting: `spill_reload_wrong_slot`,
  `spill_no_store`, `spill_store_before_def`, `remat_wrong_constant`, `split_no_store` (a
  value split around a loop without its store) and `coalesce_interfering` (copies merged
  although their values interfere). In release builds without `SHARC_CC_CHECK_RA`, each
  program built with its bug also runs in the simulator and gives a wrong result. All six are
  consistent with the assignment (each reload defines the register that is read), so the
  earlier checker of the assignment alone could not see them: they would have been silent
  miscompiles.

`SHARC_CC_RACHECK_TRACE=1` prints the analysis state at every step (debugging).

### Volatile accesses (`sir::volorder`, sharc-cc `volorder.rs`)

Every compilation checks this, not only one that asks for validation (REQ-TC-1622). The front end marks
each access to a volatile object. Before the passes on the IR each access gets a number. What is
compared are the pairs "b can be the next one after a", along all paths, with the start and the
return of the function as ends:

| compared | with |
|---|---|
| the IR before the passes | the IR after them, once before and once after inlining |
| the IR that code is selected from | the machine code after the last pass, delay slots and hardware loops included |
| the same IR, with the plain stores between two accesses | the machine code after register allocation, without the stores to its own frame |

A pair that the first side does not have is an access that is missing, added or in another place,
and the compilation ends with an error. The machine code may lack a pair, since a pass may prove a
path impossible. A loop without an access counts as an event of its own, so an access that was
taken out of its loop is found. Changes of system registers by the program, `idle` and assembly
statements are events too, but have no number: two of one kind are taken for one another.

In the machine code the number is a part of the instruction itself, `MI::Vol`. A pass that does not
know this part leaves the instruction where it is: the passes that move, pair or drop instructions
name the kinds they handle and stop at every other one.

These are the places that look into an instruction with the mark. None of them takes it apart, moves
it, or puts something beside it:

| place | what it does there |
|---|---|
| `bundle::finalize`, `bundle::check` | the only ones that name the mark: they leave the instruction as it is |
| slot sharing and layout (`frame.rs`), `pairspill.rs`, windows (`window.rs`) | write another base and offset for the same word |
| `slotfill/rebase.rs` | asks for an encoding of the instruction with a new offset; with the mark there is none, so the other instruction does not pass it |
| `sharc-cc-tv` | leaves the mark out ("The MIR check" above) |

What the check does not see:

- the front end (its marks are tested by `crates/cfront/tests/volatile.rs`);
- inlining and call specialisation, which copy whole bodies;
- the order of a volatile access and a call, or of a volatile and a plain access;
- the address and the value of an access: these are the subject of the checks above.

### Limits

- **A call is taken to come back.** A rewrite that is wrong only when the called function ends the
  program is not found.
- **Not every machine step is decided.** The MIR check gives up after 20 000 product states. In the
  corpus run of 24 December 2026 that left 1 120 checks of a function after a step without an
  answer. This is a gap in what is checked, not a fault found.
- **The corpus is small.** It is the 16 files of the benchmarks and the run-time library. It holds
  no program of the size of a complete application.
- **Memory accesses and calls.** `gate_event_guards` once moved a load past a call that writes the
  word (docs/known-problems.md). After that we read every pass, on the IR and on the machine code,
  for one that can move or remove an access across a call, and found no other. That is a reading,
  not a proof.

### The two historical bugs as tests

`sharc_cc::hooks::inject` re-introduces each bug on demand (thread-local, test-only):

- `promote_f40_store` (`crates/sharc-cc-tv/tests/inject.rs`,
  `crates/sir-tv/tests/inject_promote_f40.rs`): validation reports `COUNTEREXAMPLE` after
  `promote_loop_memory`: with trip count 0 the second word of the f40 changes (e.g.
  `0x203` written back as `0x3`), arguments and initial memory printed.
- `finish_loops_trailing_label` (`crates/sharc-cc-tv/tests/inject.rs`): `COUNTEREXAMPLE`
  after `finish_loops` on the CRC-32 table loop: with the inner trip count above 1 the
  source re-enters the body while the result leaves the loop (and its loop stack grows on
  every outer iteration).

### Undecided functions of the run-time library

In `rt.c` the MIR check gives up (`UNKNOWN`: too many states, branches or values) on one or
more machine steps of these functions: `memcpy`, `memmove`, `memset`, `memcmp`, `strcpy`,
`strcmp`, `strlen`; the integer divisions and remainders (`__sharc_udiv`, `__sharc_urem`,
`__sharc_sdiv`, `__sharc_srem`, and `_udivmod64` of the 64-bit ones); `__sharc_fsqrt`; and the
conversions of `unsigned long long` to `float` and `__f40`. This is no fault found and no
proof either. What checks them is the simulator, for both processors, with rt.c compiled at
`-Os` (as in the library) and at `-O2`:

- `crates/sharc-cc/tests/rt_memory_sim.rs`: the memory and string functions, 3544 calls at
  each level on each processor (every start and length up to 7 words, overlapping where the
  function allows it) against a model on an array;
- `crates/sharc-cc/tests/rt_sim.rs`: 22 arithmetic helpers, 40 random argument lists each at
  each level on each processor, against the interpreter; 488 integers of 64 bits converted to
  `__f40`, signed and unsigned, likewise; and as the library has them, for
  each processor, 3196 divisions and 5015 square roots, special operands included.

Tests of chosen values prove nothing about the others.

### Cost

See `crates/sharc-cc-tv/README.md` for the corpus results and times. Most passes are
decided without a solver call: identical terms after hash-consing (the before and after
functions often encode to the same terms) need no query.
