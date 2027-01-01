# sharc-as: assembly language

`sharc-as in.s -o out.o [-I dir] [-D name[=value]]`. Output: ELF32 relocatable object
(`docs/object-format.md`). Any error: diagnostics `file:line: error: ...`, no object.

## Instructions

The instruction syntax is the one printed in the SHARC Processor Programming Reference
(rev 2.4, chapters 9-11), one instruction per statement, terminated by `;`. Statements may span
lines; several may share a line. Mnemonics, register names and keywords are case-insensitive;
symbols are case-sensitive. `F0`-`F15` name `R0`-`R15`.

- Multifunction parts are separated by `,` (`R0 = R1 * R4 (SSFR), R8 = R8 + R12, DM(I0, M0) = R3;`).
- Branches: `JUMP label`, `CALL label (DB)` (absolute, type 8a), `JUMP (PC, expr)` (PC-relative;
  a label as `expr` means "that label"), `JUMP (M8, I12)`; modifiers `(DB)`, `(LA)`, `(CI)`,
  combinable as `(DB, LA)`. `ELSE compute` after conditional branches/returns.
- Loops: `LCNTR = 16, DO label UNTIL LCE;`, `DO label UNTIL EQ;` (end address is PC-relative,
  PGR 10-18), `DO (PC, n) UNTIL ...`.
- Memory: `DM(Ia, Mb)` post-modify, `DM(Mb, Ia)` pre-modify, `DM(Ia, imm)`, `DM(imm, Ia)`,
  `DM(addr)`, `PM(...)` likewise, `(LW)` suffix.
- Encoding: the parser builds the typed instruction (`sharc-isa`) and takes the first ISA form
  whose encoding decodes back to the same instruction. Every form round-trips through the
  decoder (tests: all forms, plus the PGR chapter 9 examples verbatim).
- PC-relative operands to labels of the same section are resolved by the assembler; other
  symbolic operands become relocations (see the object format).
- SIMD notation (PGR 9-10, 9-33): `IF PEx COND ...` and `IF (PEx AND PEy COND) ...` are accepted
  as the same instruction as `IF COND ...`; the PEy operation is implied by the hardware in SIMD
  mode, so `IF PEy ...` is rejected with an explanation.
- VISA: in a section with view `visa` (`.section .vtext, "ax", visa`; placed by the default map
  like `.text`) instructions are encoded in the shortest legal form (16, 32 or 48 bits, PGR
  10-1, including type 2c short computes). Labels are short-word addresses. The assembler
  relaxes: sizes and label offsets are iterated until stable, so PC-relative branches inside the
  section use the short forms when in range. Operands that stay symbolic (other sections,
  externals) take the form with the widest field, relocated at link time (no linker
  relaxation). `--visa-long` (or `Options::visa_long`) forces 48-bit forms.
- Not yet: default multiplier modifiers (the modifier must be written, e.g. `(SSI)`).
- Targets: `-mcpu=adsp-2146x` (default), `-mcpu=adsp-21489` or `-mcpu=adsp-2156x` (also `adsp-21562` ...
  `adsp-21569`; `Options::cpu`). The SHARC+ instruction set is a superset (SHARC+ Core
  Programming Reference rev 1.5, "PRM", tables 1-5..1-7): every 2146x program assembles to the
  same words for both targets, except that `LIRPTL` does not exist on SHARC+ (code 0x7D is
  `MODE1STK`). SHARC+ adds: move modifiers `(BW)`, `(BWSE)`, `(SW)`, `(SWSE)` (byte-space
  addresses only) and `(EX)`, alone or with `(LW)` (`R3 = DM(I0, M4) (SWSE, EX)`; types 3b,
  3d, 4b, 4d, 14d), `Id = B2W(Is)`, `Bd = W2B(Bs)` (7d), `I3 = MODIFY(I2, 4) (SW)` / `(NW)`
  (19a), `SYNC` (26a), and the 64-bit float computes with odd:even register pairs
  (`F5:4 = F1:0 + F3:2`, `R0 = FIX F3:2 BY R1`, `F1:0 = CVT F2`, `F7:6 = F3:2 * F5:4`; PRM
  table 3-13), in any form with a compute field. The object's ELF `e_flags` records the
  target (sharc-obj `EF_SHARC_PLUS`); `sharc-ld` refuses to link objects of different targets
  and `sharc-objdump` disassembles for the target of the object. Not yet (docs/open-questions.md,
  SHARC+): 64-bit multifunction computes, MODIFY `(SW)`/`(NW)` with an M register, L1 cache
  maintenance (20a), SHARC+ hazard rules. SHARC+ loops: `DO .. UNTIL LCE (F)` (bit 23 of
  types 12a/13a, the F1-active mode, PRM 15-23; the end offset then has 23 bits) and the
  SHARC+ loop rules P1-P5 and F below; a SHARC+ DO must end at a label of its own section.

## Instruction restrictions

Register and operand combinations that the PGR rules out. These checks look at single
instructions (`crates/sharc-as/src/restrict.rs`). They always run, `--no-loop-check` included,
and `sharc-loopcheck`/`sharc-build` apply them again to linked images.

| | rule | PGR |
|---|---|---|
| R1 | Same-DAG transfer. A DAG register (I, M, L or B) is the data of a memory access through an index register of its own DAG. **Error** for a store (`DM(-2, I6) = I0`) and for a load into the index register that the access post-modifies (`I0 = DM(I0, M1)`). **Warning** for other loads (`I6 = DM(0, I6)`); `--strict-dag` (`Options::strict_dag`) makes these an error too. | 9-13, 9-56, 6-15 |
| R2 | A 32-bit data or address field holds -2^31 .. 2^32-1; a larger constant is an error, never truncated | 2-11 |
| R3 | CALL takes no (LA) or (CI); JUMP does not combine (LA) and (CI) | 9-32, 9-35 |
| R4 | The two instructions after a delayed branch (`(DB)`, CJUMP) contain no JUMP/CALL/RTS/RTI/CJUMP (except one under the complementary condition, `IF EQ ... (DB); IF NE ...`), no PC-stack push or pop, no write to PCSTK/PCSTKP. IDLE there: warning (the PGR says the core stays idle; the FINAL_INIT kernel idiom relies on it) | 4-23..4-25 |
| R5 | Type 20 does not combine a push with a pop | 9-70 |
| R6 | ELSE needs an IF condition (otherwise the ELSE part never runs) | 9-37, 9-40, 9-45 |
| R7 | MRF, MRB, MR0F..MR2B are not universal registers (they would otherwise become external symbols) | 10-30 |
| R8 | PC, FADDR, DADDR are read-only (error); EMUCLK, EMUCLK2 outside emulation space (warning) | 2-3, A-31 |
| R9 | BITEXT/BITDEP immediate length at most 32 | 11-91 |
| R10 | JUMP (LA) leaves exactly one loop level (more: error; no enclosing loop or a target inside its own loop: warning) | 4-71, 9-32, 9-36 |
| R11 | no PM data access directly after a cache enable/disable (`BIT ... MODE2` with CADIS: error; EXTCADIS or a whole MODE2 write: warning) | 4-89 |
| R12 | a FLAGS bit operation does not change a pin's output select (FLGxO) and its value (FLGx) together | 4-90, A-13 |

On R1 the PGR does not distinguish loads from stores ("the Ureg may not be from the same DAG
... as Ia/Mb or Ic/Md"). A scan of production SHARC code built with the vendor's tools found
the two directions treated differently:
- 0 same-DAG stores, against 172 stores of DAG registers through the other DAG;
- 145 same-DAG loads, all pre-modify, for example the classic C epilogue `I6 = DM(0, I6)`.

So stores are errors, and loads are warnings until there is hardware evidence. sharc-cc
avoids both forms by default; `-fdag-same-loads` permits pre-modify loads. Absolute addresses
(type 14) involve no DAG and are not affected.

### PGR restrictions: inventory

A pass over the PGR for "not allowed", "illegal", "asm error", "may not", "must not" and the
like (instruction types 1-25, chapters 2-4, 6, 9-12), with one probe each (2026-11-28).
Status:
- **enc**: there is no encoding, so the assembler errors.
- **R/L/H**: a named rule.
- **not**: not enforced yet.
- **n/a**: applies at run time or to another family.

| restriction | PGR | status |
|---|---|---|
| 32-bit immediate/address overflow | 2-11 | R2 |
| swap is single Rn <-> Sn | 2-7, 9-22 | enc (parser) |
| PC, FADDR, DADDR read-only; EMUCLK user read-only | 2-3, A-31 | R8 |
| PX is not a compute operand | A-26 | enc |
| multifunction operand register sets (R0-3/R4-7, R8-11/R12-15) | 3-35 | enc (`cpat::mf_ranges_ok`) |
| multifunction multiply only (SSF)/(SSFR); no MRB | 3-36, 11-92 | enc |
| dual add/subtract uses the same Rx, Ry | 11-92 | enc |
| saturate/round modifier classes; MR result register = input register | 3-20, 11-51 | enc |
| shift immediates only in type 6 / type 2; bit6:len6 and data8 ranges | 12-9, 3-22 | enc |
| BITEXT/BITDEP length > 32 | 11-91 | R9 |
| MR registers are not universal registers | 10-30 | R7 |
| delay-slot contents (branches, PC stack, PCSTK/PCSTKP, IDLE) | 4-23..4-25 | R4 |
| last three instructions of a loop, CURLCNTR at e-4, IDLE in loops, stack changes in loops, VISA loop tails, shared loop ends, outer-loop distance, JUMP (LA) out of a loop | 4-54..4-74 | L1-L8 |
| JUMP (LA) leaving more than one loop level, or used with no loop | 4-71, 9-32 | R10 |
| PM data access right after a cache enable/disable | 4-89 | R11 |
| FLAGS output select and value in one instruction | 4-90, A-13 | R12 |
| type 10 in VISA space | 4-109 | enc |
| system-register effect latencies | A-31..A-35, 4-52, 4-109 | H1-H14 |
| same-DAG register transfer | 9-13, 9-56, 6-15 | R1 |
| indirect branches through DAG2 only; M in the same DAG as I | 6-7, 6-23 | enc |
| no complementary registers in dual data moves | 6-14 | enc |
| type 1: DM via DAG1, PM via DAG2, post-modify, data registers, no LW | 9-7 | enc |
| type 3/15/16 addressing forms and DAG selection | 9-12, 9-56, 9-60 | enc |
| type 4 data6 range; types 8/9/12/13/25 address ranges | 9-17, 9-32, 9-36 | enc |
| type 7/19 registers in one DAG; type 19 immediate is 32 bits | 9-28, 9-69 | enc, R2 |
| CALL with (LA)/(CI); (LA, CI) | 9-32, 9-35 | R3 |
| ELSE without IF (types 9, 10, 11) | 9-37, 9-40, 9-45 | R6 |
| type 10: no (DB)/(LA)/(CI), JUMP only | 9-40 | enc |
| RTI only (DB); no (LA)/(CI) on returns | 9-45 | enc |
| DO count is data16; termination LCE only for counter loops | 9-48 | enc (parser) |
| BIT on system registers only; no condition on forms without COND | 9-66, 10-20..10-29 | enc |
| type 20 push combined with pop | 9-70 | R5 |
| CJUMP needs (DB) | 9-73 | enc (parser) |
| pre-modify must not change memory space; circular buffer limits; LW alignment; broadcast/SIMD modes | 6-8..6-27 | n/a (run time) |
| ADSP-2136x-only rules (stack save, type 1 both external) | 4-78, 6-14 | n/a |

All the inventory's restrictions that an assembler can check are now enforced.

Some diagnostics are misleading:
- a multifunction register-set violation, mismatched dual add/subtract operands and
  `R0 = PX + R1` report "operator '+' is not allowed on relocatable values";
- an out-of-range shift immediate reports "unexpected ... after expression".

## Hardware-loop restrictions

Every `DO end UNTIL ...` body (instructions after the DO up to the one at `end`) is checked;
violations are errors (`--no-loop-check` turns this off), doubtful cases warnings. Rules
(`crates/sharc-as/src/loops.rs`, shared with the compiler's verifier and `sharc-loopcheck`):

| | rule | PGR |
|---|---|---|
| L1 | a JUMP that leaves the body must be `JUMP (LA)`; RTS/RTI (without LR) inside a body; indirect jumps: warning | 4-74 |
| L2 | no JUMP (incl. LA), CJUMP, CALL (DB), RTS/RTI among the last three instructions; CALL there only with RTS (LR) in the callee (warning), never in a 1-instruction loop | 4-55, 4-74 |
| L3 | nested loops do not share an end address and nest properly | 4-70 |
| L4 | arithmetic outer loop ends >= 2 instructions after the inner end; no JUMP (LA) to its last instruction | 4-70, 4-71 |
| L5 | IDLE/EMUIDLE: not in counter loops of 1-3, not 4th of 4, not at e-4; not in the last three of arithmetic loops | 4-56 |
| L6 | counter loops: no CURLCNTR load from memory at e-4; no IF NOT LCE right after a CURLCNTR write | 4-56 |
| L7 | VISA: the last four instructions of a loop are 48-bit (the assembler does this itself) | 4-54 |
| L8 | warning: PC/loop stack, LADDR, CURLCNTR changed inside a body | 4-56, 4-75 |

SHARC+ (`-mcpu=adsp-2156x`) keeps L1-L8 and adds (SHARC+ Core Programming Reference, PRM):

| | rule | PRM |
|---|---|---|
| P1 | VISA: the last eleven instructions of a loop are 48-bit (replaces L7; the assembler does this itself) | 4-42 |
| P2 | RINSEQI: no delayed branch (JUMP/CALL (DB), RTS/RTI (DB), CJUMP) among the last five instructions of an arithmetic loop; the end of a counter loop two instructions before the end of its arithmetic outer loop is not a branch | 4-70 |
| P3 | warning (error in compiler output): a CALL among the last five instructions; its RTS is treated as RTS (LR) (replaces L2's warning) | 4-41 |
| P4 | warning (error in compiler output): `IF NOT LCE` among the last eleven instructions of a counter loop | 4-40 |
| P5 | VISA: no two branches in one 48-bit window | 4-13 |
| F | `(F)` (F1-active): a counter loop whose last eleven instructions (all, for shorter bodies) hold no JUMP, CALL, CJUMP, RTS, RTI, IDLE/EMUIDLE, DO, inner loop end, `IF NOT LCE` or loop-resource change, and that no branch of the body enters | 4-31..4-37 |

P3 and P4 are warnings in hand-written code. A file that starts with `.strict_loop_tails`
(no operands) is compiler output: there they are errors. sharc-cc writes the directive at the
top of its SHARC+ assembly and keeps calls (of its division and square-root fix-up stubs) out
of the last five instructions of every loop body, padding with NOPs where needed
(`peep::finish_loops`); its own loop check rejects the rest before assembly.

Rule F is also how the assembler chooses: on SHARC+ it sets `(F)` on every counter loop that
satisfies it, so the loop leaves without the eleven-cycle flush of the default E2-active mode
(PRM 4-35, table 4-41); `--no-f1-loops` (sharc-cc `-mno-f1-loops`) leaves every loop
E2-active. An explicit `(F)` that breaks rule F is an error. sharc-ld ends each SHARC+ code
output section with twelve 48-bit NOPs: after every branch there must be twelve valid
instructions in the same memory (PRM 4-13).

Counter loops are `UNTIL LCE` loops (type 12, or type 13 with LCE). A loop whose end is not
after its DO (the FINAL_INIT boot sequence) is not checked (warning). `sharc-loopcheck FILE...`
applies the same rules to objects and executables; `sharc-build` checks the linked image.

## System-register effect latency

A write to some system registers does not affect the next instruction(s) (PGR A-31..A-35,
tables A-10/A-11; the stall the hardware adds after a MODE1/MODE2 write does not make the next
instruction see the new mode, A-34). sharc-as, `sharc-loopcheck` and `sharc-build` report an
instruction inside the window whose behaviour depends on the change
(`crates/sharc-as/src/hazards.rs`, shared with the compiler's verifier and mirsim). The window
follows program order: `(DB)` delay slots, and the wrap from a loop's last instruction to its
first. Window = 1 instruction, 2 for code executing from external memory where table A-11 says
so (`.exttext*`, or addresses >= 0x200000).

| | changed register (source) | dependent instruction in the window | level | PGR |
|---|---|---|---|---|
| H1 | MODE1 ALUSAT | fixed-point ALU op (incl. multifunction ALU half, short compute) | error | A-31, A-33 |
| H2 | MODE1 TRUNC, RND32 | floating-point ALU/multiplier op; TRUNC also any multiplier op | error | A-33 |
| H3 | MODE1 SRCU | multiplier op or MR move | error | A-33 |
| H4 | MODE1 PEYEN | any compute or data move; a register move unless neither register has a SIMD complement (4-39 note 2) | error; warning for a compute alone after `BIT CLR` (only PEy runs once more) | A-33 |
| H5 | MODE1 BDCST1 / BDCST9 | load indexed with I1 / I9 | error | A-33 |
| H6 | MODE1 BR0 / BR8, CBUFEN | I0 / I8 post-modify access; any post-modify access or MODIFY | error | A-33, A-34 example |
| H7 | MODE1 SSE | memory load | error | A-33 |
| H8 | MODE1 SRRFL/SRRFH, SRD1L/H, SRD2L/H | an instruction naming R/S 0-7 / 8-15, I/M/L/B 0-3, 4-7, 8-11, 12-15 | error | A-15, 6-28 |
| H9 | ASTATx/y (load, move, BIT op, POP STS) | conditional compute/move on an ASTAT condition; a conditional branch stalls instead | error / warning | A-33, A-34 |
| H10 | FLAGS | FLAGn_IN condition | error | A-35 |
| H11 | CURLCNTR | `IF NOT LCE` non-branch within 1, branch within 2 instructions | error | 4-52 |
| H12 | PCSTKP | PC stack use (PCSTK/PCSTKP, push/pop PC, CALL, RTS/RTI) | error | A-32 |
| H13 | IMASKP | read of IMASKP | error | A-33 |
| H14 | SYSCTL (`DM(0x30024) = ...`) | memory access | warning | 4-109 |

Levels: H1-H8 are errors when the changed bits are known (`BIT SET/CLR/TGL/XOR MODE1`);
a whole-register write (`MODE1 = ...`, a load, `POP STS`) only warns, since which bits change
is not known. `PUSH STS` clears the MODE1 bits set in MMASK (PGR 4-40; reset MMASK = PEYEN) and
is a MODE1 change for H1-H8: an error when MMASK was loaded with an immediate earlier in the
section (address order), a warning otherwise. Not checked (no static dependence on an
instruction): IRPTEN, NESTM, IMASK/IRPTL/LIRPTL (interrupt recognition), MMASK, MODE2 cache and
timer bits, FLUSH CACHE. Zero latency (table A-10/A-11): PCSTK, LADDR, CURLCNTR (except H11),
LCNTR, USTAT1-4. DAG register load-then-use (4-111..4-114) is interlocked by the hardware and
not reported.

## Comments and preprocessing

`//` and `/* */` comments. A C-like preprocessor runs first: `#include "f"` (also
`.include "f"`), `#define` (object- and function-like, with `#param` stringising and `a ## b`
token pasting, C11 6.10.3.2-3), `#undef`, `#if/#ifdef/#ifndef/#elif/
#else/#endif` with `defined()`, `#error`. Predefined: `__ASSEMBLER__`, `__SHARC__`,
`__ADSP2146X__`, `__ADSP21469__` (on SHARC+ also `__SHARC_PLUS__`). The ADSP-2137x replaces the last two with
`__ADSP2137X__`, and the ADSP-21489 replaces them with `__ADSP2148X__`, `__ADSP21489__`.
Include search: the including file's directory, then `-I`.

## Expressions

C integer operators (`+ - * / % << >> & | ^ ~ ! == != < > <= >= && ||`, parentheses),
numbers `123`, `0x1F`, `0b101`, `'c'`; `.` = current location. A decimal floating-point
literal (`0.5`, `-2.5`, `1e-3`) as a whole 32-bit immediate gives its IEEE single bits
(`F11 = 0.5;` = `R11 = 0x3F000000;`). A relocatable value is
`label + const`, `extern + const`, or `label - label` (same section, a constant).

## Labels and symbols

`name:` defines a label at the current word offset (several per line allowed). Labels starting
with `.L` are local and omitted from the symbol table unless a relocation needs them.
Undefined symbols are external where the instruction or data word can take a relocation; a
name without a value in a shift amount, a bit number or a `.size` is an error.
`.global/.globl`, `.weak`, `.local`, `.extern`, `.type sym, @function|@object`,
`.size sym, expr`, `.equ NAME, expr`, `.set NAME, expr`. A global `.equ` becomes an absolute symbol.

`.set NAME, expr` may redefine `NAME`. It changes the statements after it, not those before
it; a use before the first `.set` has the last value, and so has the global symbol. The CCES
2.9.0 Assembler and Preprocessor Manual (rev 2.3, page 2-75) has only `.SET symbol1, symbol2`,
by which `symbol1` becomes an alias of `symbol2`; that works here too.
The manual has no `.EQU` and no second `.SET` of a name: both are additions of this assembler.

`.` in the `expr` of `.equ`, `.set` and `.size` is the place of the directive, wherever the name
is used. The manual describes no `.` in expressions (pages 2-37 to 2-40); it speaks of the
"current location counter" only for `.ALIGN` (page 2-51). A distance in a VISA section
(`.equ len, . - start`) counts the parcels as assembled. The counts of `.space` and `.rept` and
the operand of `.align` are needed before the instructions have their sizes: a distance there
that the sizes change is an error.

## Sections

`.section NAME [, "flags"] [, view]`, `.section/pm NAME` (48-bit code), `.section/dm NAME`
(32-bit data), `.text`, `.data`, `.bss`, `.rodata`, `.previous`.

`.abi_exempt RULE, "reason"` ... `.abi_exempt_end` exempts the instructions between them
from one rule of the ABI check (sharc-loopcheck, sharc-build; sharc-binutils
`abicheck.rs`). The rules are `mconst` (writes to M5-M7, M13-M15), `frame` (I6/I7
outside the frame discipline) and `linkage` (the linkage words `DM(0|-1, I6)`); `all`
covers all three. The reason is required. Each range is recorded as three words (start,
end, rule) in the non-allocated section `.abi_exempt`, so the waiver travels with the code.
Start-up code (crt0) and interrupt entry stubs are the expected users.

Default kind by name: `.text*`, `.exttext*`, `.ivt*`, `.init*`: 48-bit code (PM); `.pmdata*`: 32-bit PM data;
`.bss*`, `.sbss*`, `.extbss*`: 32-bit NOBITS; `.rodata*`: 32-bit read-only; others: 32-bit data.
Flags: `a` alloc, `w` write, `x` exec, `b` nobits; a flags string without `a` makes a
non-allocated section (tool data kept in the executable, not loaded: e.g.
`.section .wcet.loops, "", nw32`). Views: `pm48`/`code`, `ep40`/`pm40` (40-bit
data in 48-bit words), `nw32`/`dm32`/`pm32`, `sw16`/`dm16`/`pm16`, `lw64`/`dm64`/`pm64`
(the `pm` forms set the PM qualifier). Addresses and sizes are in words of the section's view.

## Data

| directive | effect |
|---|---|
| `.word e, ...` | one word of the section's width per operand (48-bit raw in code sections) |
| `.long`, `.int` / `.short`, `.half` / `.dword`, `.quad` / `.pmword` | same, but the section must be 32 / 16 / 64 / 48-bit |
| `.word32 e` | in a 48/40-bit section: 32-bit value in bits 47..16 (`R_SHARC_DATA48_HI32`) |
| `.float f, ...` | IEEE single; in 40/48-bit sections in bits 47..16 |
| `.string "s"`, `.asciz` / `.ascii` | one word per character (+ terminating 0 / without) |
| `.space n`, `.zero n`, `.skip n`, `.fill n, v` | n words of 0 / v |
| `.align n`, `.balign n`, `.p2align k` | align to n (power of two) / 2^k words; the padding is 0, in a VISA section 16-bit NOPs (0x0001) |

Relocatable data: 32-bit `R_SHARC_DATA32`, 16-bit `R_SHARC_DATA16`, 64-bit `R_SHARC_DATA64_LO`.

`.double_size N;` / `.long_double_size N;` (N = 32, 40, 64) record the format of C `double` /
`long double` the object's interface depends on in `e_flags` (docs/object-format.md); the
linker refuses objects that record different ones.

## Line information

`.file N "path"` declares file number N; `.loc N LINE [COLUMN]` sets the source position of
the following instructions (until the next `.loc`); further `.loc` operands (`is_stmt` ...)
are ignored. `sharc-as -g` records the assembly source line of every instruction that has no
`.loc`. Either produces a DWARF 4 `.debug_line` section (`docs/object-format.md`).

## Macros

`.macro name a, b` ... `.endm`, parameters referenced as `\a` (of several
parameters that match, the longest name); invoked as `name x, y` (no `;`
needed). `.rept n` ... `.endr`.

Expansion is bounded (REQ-TC-920, proposed), because nesting multiplies it: `.macro` calls and
`.rept` repetitions together may produce 262144 statements, 16 MiB of statement text and no
statement over 64 KiB; `#define` expansion may produce 16 MiB plus 16 characters per source
character, counting every level; one `.equ` expression may evaluate 65536 `.equ` definitions
(values are memoised, so only recursive definitions come near it). Beyond a bound the source
is rejected with one error.
