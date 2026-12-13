# sharc-wcet: static WCET bounds for ADSP-2146x code

`sharc-wcet IMAGE.elf --entry SYM [--annot FILE]...` proves an upper bound on the core cycles
of one call of `SYM` (first instruction to the instruction its return lands on), or prints
`UNBOUNDED` with the reasons. `--graph FILE` checks a preset (see "Preset check").
Exit status: 0 bounded/fits, 2 unbounded/does not fit, 1 error.

Sources: SHARC Processor Programming Reference rev 2.4 (PGR), ADSP-214xx Hardware Reference
rev 1.1 (HWR), ADSP-21467/21469 data sheet. No SMT solver is used: the value analysis is
interval-based and every derived fact is checked by the simulator comparison.

## Method

1. **Flow graph and values** (`explore.rs`, `state.rs`): nodes are instruction addresses in a
   sequencer context (pending delayed branch and its slots, active hardware loops), so delay
   slots (PGR 4-20..4-24) and loop ends (4-44..4-78) get exact successors. Calls (`CJUMP`,
   `CALL`, and an ABI indirect call: a delayed jump whose second slot pushes PC) are analysed
   in the caller's abstract state with the caller-specific parts (callee-saved registers, the
   caller's frames) replaced by placeholders that are mapped back at the return (a weaker
   entry state, so still sound; memoised per entry state); returns are `RTS`/`RTI` or a
   jump through the return-address slot `DM(-1, I6)`. The value analysis tracks R0-R15 as
   integers, I/M/L/B, LCNTR, stack words (relative to the root frame), saved MODE1 SIMD bits,
   and which comparison the ALU flags describe, refining both sides of conditional branches.
   A plain single-word DM load from exactly one word of a read-only data section (`rodata.rs`:
   allocated, not writable, not code or PM, 32-bit, loaded where it runs and overlapping no
   other section, such as `.rodata` with sharc-cc's constant pools `F.cpool`) gives that
   word's initial value, as the immediate it replaced would; (LW) and PM loads do not.
2. **Loop bounds**: DO UNTIL LCE loops from the LCNTR interval at the DO (a count that may be
   0 means 2^32 and is UNBOUNDED); branch loops from an induction variable (`induction.rs`:
   one unconditional `r = r + d` per iteration, an exit test on `r` against an invariant);
   then by abstract unrolling (`explore.rs` `unroll`: the loop's iterations are computed one
   at a time from the entry state without joining them; when the back edges become
   infeasible in iteration k, k bounds every run); otherwise an annotation. A loop without
   any of these is reported UNBOUNDED, never guessed. Compiler-emitted bounds
   (`#pragma loop_count`, section `.wcet.loops`: header, max, min per entry) are read too.
3. **Timing** (`timing.rs`, `pipe.rs`, `ddr2.rs`): per instruction 1 cycle plus
   - DAG register load stalls 2/1 (PGR 4-111, table 4-53; indirect branches 4-114),
     conditional post-modify control hazard 2/1 (4-117), CJUMP then I6/I7 as a source 2/1
     (4-119), multiplier operand stall 1 (4-111), fixed operand after float multiply 1
     (4-118), conditional branch after compute 1, +1 multiplier flags (4-115/4-116), NOT LCE
     branch before an LCE change 2 (4-116);
   - branches: 3 lost cycles, delayed 1 (4-20, tables 4-5..4-8); JUMP (LA) 1; return to a
     loop's last instruction 1; DO set-up 1 for counter loops of 1, 2, 4 instructions; short
     loops below their minimum count up to 3 (table 4-16); arithmetic loop exit 2 (4-58);
   - MODE1/MODE2 writes and PUSH/POP STS 1 each;
   - memory: IOP worst case of table 7-2 (conditional/aborted, + held-off), DM and PM to one
     block 1 (4-110), DM access to the block code is fetched from 1 (4-83, 7-20 rule 1;
     `--no-fetch-conflict` drops it; a two-word SIMD or long-word access is one transfer on
     the 64-bit data bus, 7-39 figure 7-16, so it conflicts once), external DDR2 per `ddr2.rs`;
   - PM data access from internal code: 1 per conflict with the fetch of n+2 unless a cache
     hit is proven (4-80..4-82). Candidates for n+2: the sequential address and the actual
     flow. Hits come from persistence: within a loop in which at most two distinct
     instructions of one cache set can be loaded (16 sets x 2 entries, LRU), each misses at
     most once per loop entry. Everything else misses. `--always-miss` disables hits.
   - External code: every fetch through the cache, misses at the DDR2 fetch worst case.
4. **Bound** (`wcet.rs`): natural loops (dominators), innermost first, each loop costs
   `(B-1) * iteration + exit + first misses`, then the longest path of the acyclic rest.
   Irreducible flow is reported.

The pipeline state at a point is the union over all paths of what the last two instructions
did; callee entry and return carry it across calls, the root entry assumes the worst.

## DDR2 model (HWR chapter 4, A-42..A-53)

Per access (DDR2 clocks): a row miss tRAS + tRP (+1 for 8 banks) + tRCD, then tWTR + CL + AL
+ 7 for a read, + 8 for a fetch, 1 for a posted write; times the CCLK/DDR2 clock ratio.

Open rows: the only external access of an innermost loop without calls, a load or store
stepping by a constant stride through an I register nothing else in the loop writes, is a
sequential stream. Its accesses cost a row hit; its loop pays one row opening per entry and
per row boundary crossed (rows of at least 256 16-bit columns, the smallest DDR2CTL0 setting).
What else can close the row is charged separately: each refresh (`min(external accesses,
ceil(T / RDIV) + 1)` times tRFC + tRP + one row opening), and each external-port DMA word in
the preset check (`ddr2dma = W`: one access ahead of the core plus two row openings per word).
Interrupt handlers must not access DDR2.

Streams in different banks: two or more such streams in one loop, one stride, whose index
registers are an exactly known distance apart at every entry of the loop (the value analysis:
the same base, exact offsets), that distance between one and (banks - 1) pages modulo a bank
cycle, never share a bank under page interleaving (DDR2CTL0 DDR2ADDRMODE 0; banks and page
size from DDR2CTL0): each is charged as a lone stream, and every refresh that can fall into a
run also reopens the other streams' rows.

Read optimisation (`ddr2opt = M`, the image sets DDR2OPT with DDR2MODIFY M before the
analysed code; HWR 4-99..4-101, 4-150..4-152, the simulator's rule): every read is charged one
DDR2 clock more (a read the controller did not predict), and back-to-back reads earn one clock
each: an innermost loop that is one cycle of plain instructions from internal code, each
reading DDR2 once, unconditionally, through one I register stepping by M, with no stall of its
own and its instruction-cache candidates persistent. Per entry its first pass, each row
crossing and each refresh that can fall into the run are charged as full reads. What breaks a
run elsewhere is charged where it is counted: each interrupt arrival of the preset check and
each external-port DMA word one row-hit read more (`Ddr2::isr_break`, `Ddr2::dma_word_cost`;
callers that charge interrupts themselves must add `isr_break`). Without the annotation the
optimisation is assumed off: an image that sets it must say so. Checked against the
simulator's external port by `tests/ddr2_streams.rs` (adsp2146x).

Circular buffers (PGR 6-22, 6-23): with L non-zero and CBUFEN set a post-modify wraps the
index back by L, a jump in the middle of a stream. Streams qualify only from internal code. A
stream through `I[i]` keeps its credit only with `L[i]` known 0 or CBUFEN known clear, or
`L[i]` a positive range `lo..=hi` with `|stride| <= lo`, `I[i]` inside `[B[i], B[i] + lo)` at
every entry of the loop and `L[i]`, `B[i]` not written in it. Each wrap that can fall into an
entry's accesses (from the offset of I in the ring, the stride and the accesses per entry)
costs two row openings, two full reads in a back-to-back run (the access after the jump, and
the row boundary its straight segment may cross); a lone ring whose entries all have CBUFEN
set and a positive ring spanning at most as many pages as there are banks pays at most one
opening per page plus `span - 1` bank reopenings per refresh that can fall into the run;
streams in different banks require a single-path body of unconditional accesses and get no
credit if one of them may wrap. The cheaper of the back-to-back and row-hit charges is taken.
Otherwise (L unknown, `|stride| > L`, I not provably in the ring) the accesses are charged as
ordinary external accesses.

Two-word accesses (a SIMD pair, or a long word; HWR 4-122..4-124): the controller reads N and
N + 1 for one core request, the explicit word first, the implicit one right after. Outside a
stream both words are charged as full accesses. A lone stream (the rule above) may consist of
two-word accesses when it steps forward (stride >= 1) and no circular wrap can fall into it:
each word costs a row hit, and its span (one word longer per access) counts the rows crossed,
so a pair straddling a row boundary pays that opening. When the pairs are at even offsets in
their bank (an even stride from an exactly known even address at every entry of the loop),
N + 1 is the second half of N's BL = 4 burst of the x16 part (HWR table 4-23, the simulator's
in-burst rule): the second word costs one DDR2 clock, and each refresh that can fall into a run
adds a row-hit read (the pair it splits). Two-word accesses get no back-to-back or
different-bank credit.

Defaults: a reference board (DDR2CTL0 0x18018, DDR2RRC 0x60C, the rest reset values, ratio 2);
`--ddr2 any`: every field at its maximum, ratio 4. Checked against the simulator's external
port by `tests/ddr2_streams.rs`.

## Assumptions (printed with every result)

- Interrupts excluded from a function's bound; the preset check adds them.
- ABI state at entry (docs/abi.md): L = 0, constant M registers, SISD, cache enabled and
  not frozen (an analysed write of MODE2 or FLUSH CACHE disables cache hits in its loops);
  callees preserve the callee-saved registers.
- No DMA block conflicts (PGR 7-20 rule 3), bounded per period by the preset check.
- Stores through unknown pointers do not change the stack unless a stack address escaped;
  a store at an unknown place in a frame (a local array) does not change the frame linkage
  and the saved registers (no writes outside local objects).
- Annotated facts (`mem`, `arg`, `loop`, `total`, `calls`, `ring`, regions) hold.
- Read-only data sections keep their initial words (no store, DMA or loader writes them;
  printed with the sections when a load used one).
- Pointers are normal-word addresses (only `(LW)` or a long-word space constant loads the
  neighbour register), and a pointer derived from a data symbol stays in that section's
  memory block. A circular buffer `[B, B + L)` lies in the object or section B points into
  and its index starts in it with `|M| <= L`, so a post-modify (which wraps within the
  buffer, PGR 6-22) keeps I in that object even when L is not known; an unknown or absolute
  B, or an I outside B's object, makes the address unknown.

## Guards

A versioned loop (sharc-cc's ring rewrite, loop-bound and alias versioning, unswitching) runs a
fast copy when its entry tests hold and the original loop, the fallback, otherwise. The compiler
describes each guard in the non-allocated word section `.wcet.guards` (4 words per record, like
`.wcet.loops`; design: research compiler-ideas/wcet/DESIGN.md 3.2):

| word | record kind 0 (fallback) | record kind 1 (test block) |
|---|---|---|
| 0 | ABS32 address of the fallback's first instruction | ABS32 start of a test block |
| 1 | 0 | ABS32 end (exclusive) of that test block |
| 2 | guard id \| 0 << 24 | guard id \| 1 << 24 |
| 3 | guard kind | guard kind |

Guard ids count from 1 per function in code order; records group by (the function containing
the record's address, id); a guard has one fallback record, at least one test block and one
kind: 1 ring, 2 disjoint (address ranges that must not overlap), 3 range (loop bound or
zero-trip), 4 unswitch. A malformed section makes the image an error.

Edges from a node in one of the guard's test blocks into its fallback (directly or through a
branch's delay slots) are dropped while the flow graph is built when the guard is discharged:

- **assumed**: an annotation `guard SYM#K` (the K-th guard of the function at SYM) or `guard
  SYM#*` (all of them) says the fallback never runs; it is printed with the assumptions;
- **distinct objects** (disjoint guards only): the comparison deciding the branch into the
  fallback (the branch's own flags, or those of the last conditional branch on the way) compares
  a pointer into one object with a pointer into another, or their distance with a number.
  Objects are annotated objects (`obj`) and data sections; distinct ones do not overlap and a
  pointer's range stays in its object (assumptions above). The analysed call's own frames count
  as one more object: a stack pointer whose value at the comparison lies at or below the root
  function's frame pointer at entry (words that were free stack at entry, so no annotated
  object, which exists at entry, lies there) is distinct from every annotated object and from
  every data section outside `__stack_start`..`__stack_end` (none when the stack range is
  unknown); two stack pointers are never distinct, nor are their distances tracked. Origins
  (number, pointer into an object, distance of two objects' pointers, unknown) are tracked from
  each test block's start through additions, subtractions and moves; anything else is unknown.
  A test block at a function's first instruction (a loop versioned right at a callee's entry)
  starts its origins with the call's entry state.

Tests the value analysis decides need no guard: `State::refine` drops infeasible edges anyway.
The report lists every guard met (`versioning guards:`) as dropped (and why) or kept.
sharc-cc emits the section for the loops it versions (sir `guard` marks, sharc-cc `wcet.rs`):
`version_loop_bounds`/promotion versioning and loop interchange (kind disjoint), `-fcircbuf` ring
versioning (ring), the modulo scheduler's trip-count and alias tests (disjoint, or range with
the trip-count test alone) and SIMD pairing's pointer checks (disjoint: `dst - src == 1` sends a
copy to the original loop). A fallback is recorded only when nothing but its guard's failed tests
enters it; a test block is the run of code (from the last label, plain jump or return) that
jumps or falls into the fallback. `SHARC_CC_WCET_GUARDS=0` leaves the section out.
`tests/guards.rs` uses hand-written sections, `tests/compiled_guards.rs` compiled ones.

## Ring facts

A ring kernel's versioned loop (sharc-cc's wrapped-ring version and the pipeliner's ring checks)
tests that the position lies in the ring (`p < len`, `ptr - base < len`) and that the ring's
last word does not wrap the address space. The caller's invariant decides those tests, but the
analysis cannot see it, so the fallbacks are charged. The annotation

```text
ring _rv_allpass_ring buf=0 len=1 pos=2 lens=32..4096
```

states it for every call of the function: argument `buf` points to the first of `len` words
that are an object of their own (no other object or pointer the call uses reaches them: a ring
allocated by itself), `pos <u len`, `LO <= len <= HI` (arguments 0..2, the registers R4, R8, R12; `1 <= LO <= HI <
2^30`, default `1..2^30 - 1`). It is an assumption, printed with the result; the code that
keeps the ring position (the program's ring structures) must keep it. At the function's entry
the length's and the position's ranges narrow their registers, an unknown buffer pointer becomes
that object (distinct from annotated objects, sections and the call's frames, so the
pipeliner's alias checks against the other pointers are discharged as distinct objects; one
object for all such rings, never distinct from another), and the analysis follows exact
linear forms of the three arguments (`sum c_k arg_k + k` modulo 2^32, coefficients up to 2)
through register moves, fixed-point additions, subtractions and passes, constant loads and DAG
updates of registers whose L is known 0; a load, a circular update, any other compute, a call
(the callee starts with its own fact) or a join of different forms forgets the register. A
conditional branch on a COMP/COMPU of two registers (SISD) is infeasible on one side when the
fact decides it: two numbers whose every value under the fact lies in `[0, 2^31)` by the sign
of their difference over the corners of the fact's region (`0 <= pos <= len - 1`, `LO <= len <=
HI`), or (COMPU) two addresses `buf + e` whose offsets lie in `[0, len - 1]` (words of the
ring, which do not wrap). Anything else is left to the interval analysis. A fact the entry
values contradict (an empty range) is not used. `tests/ring_facts.rs`: the diffuser's bound
without and with the fact, both covering the simulator; a seeded call with `pos >= len` runs the
fallback and exceeds the fact's bound (a wrong fact is unsound, so it must be checked where it
is stated); comparisons the fact must not decide (`pos + 1` against `len`, a reloaded
position), and an unknown ring pointer (read from memory) taken as its own object.

## Annotations

See `src/annot.rs` for the grammar. `annot/libsharc-rt.wcet` holds the run-time library's
loop bounds (with their justification). Example:

```text
entry _gain_proc gain
  arg 0 = obj block3        # state pointer (R4)
  arg 1 = obj block3        # input buffer table
  arg 2 = obj block3        # output buffer table
  arg 3 = 32                # block length (first stack argument)
  unknown block2|block3     # pointers read from memory point into blocks 2-3
end
loop __sharc_fdiv#1 = 10    # the first loop of __sharc_fdiv
icall _run_node+0x11a = extern
icall _nam_proc.* = _wn_run  # every indirect call of a function (direct calls keep their target)
guard _dl_write_block#*      # its versioning guards hold (pos <= mask, mask = 2^k - 1: dl_init)
ring _rv_allpass_ring buf=0 len=1 pos=2 lens=32..4096   # see "Ring facts"
```

Flow facts bound a loop over many entries instead of per entry:

```text
total _metro_proc#2 = 4               # body runs <= 4 times in all per call of _metro_proc
total _dk_pan#1 = 256 in _drums_proc  # summed over every call of _dk_pan in one _drums_proc
```

Such a loop is charged one pass (its exit path) per entry, and the function (or the named
root, when it is the analysed entry) adds N times the loop's worst iteration once. With h
header executions over e entries, h - e passes take an iteration and h - e <= N, so this is
an upper bound. A fact naming another root is ignored. Each fact needs its own argument,
and the program's own tests should check every one.

A call-count fact bounds how often a function runs per call of the root:

```text
calls _render = 40 in _drums_proc     # _render runs <= 40 times in one _drums_proc
```

Each call of `_render` then costs nothing where it is made, and the root adds 40 times
`_render`'s worst bound (over every state it is called in) once. The call sites' own
instructions stay charged. A callee's own flow facts still apply inside it. ROOT must be
the analysed entry, and SYM must not be ROOT.

## Soundness check

`tests/bench_kernels.rs` (sharc-cc's benchmark kernels), `tests/asm_kernels.rs` (one
timing rule each), `tests/ddr2_streams.rs` (the DDR2 rules on the simulator's external port)
and `tests/guards.rs` (versioning guards) run the code in the `sharc` simulator, measure every call and assert
bound >= measured; the ratios are printed with `--nocapture`. A measured value above a
bound is a bug in the analysis or the simulator and fails the test.

## Not modelled / limits

VISA (short-word) code; PUSH/POP of the loop and PC stacks; branches in delay slots;
indirect jumps other than returns and annotated calls; recursion; AMI external memory
(treated as DDR2); SIMD PEy values (R values are those of PEx, conditions in SIMD are not
refined).
