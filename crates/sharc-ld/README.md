# sharc-ld

Linker for the open SHARC toolchain. `sharc-ld [-T mem] [-o out.elf] [-Map out.map] [-e sym] in.o...`

- Memory description in our own syntax (`src/memory.rs` rustdoc). Built-in default:
  `mem/adsp21469.mem` (internal blocks 0-3 from the ADSP-21469 data sheet Table 3, DDR2 bank 0).
- Views: each section's width selects its address view (pm48 / ep40 / nw32 / sw16 / lw64).
  Placement works in 16-bit physical units, so 48-bit code and 16/32/64-bit data in the same
  block never overlap (48-bit address = B + (n - B) * 2/3 for normal address n, block base B).
- Placement: `place` statements in order; same-named input sections merged; alignment in words
  of the section's view; region overflow is an error. Orphans (allocated sections no `place`
  or `overlay` matches, e.g. `__attribute__((section("mycode")))`) go to the regions of the
  memory file's `orphan code REGION` / `orphan data REGION` statements by their exec flag;
  without such a statement they are an error naming the sections.
- Symbols: globals, weak, locals; undefined/duplicate are errors; linker symbols from the memory
  file (`symbol X = start|end REGION | VALUE`, `end` = one past the last word) and
  `__start_X`/`__stop_X` per output section.
- Relocations: all `sharc-obj` types, absolute and PC-relative (P = address of the
  instruction, PGR 4-17), with range checks.
- Map file (`-Map`; REQ-TC-370..372): memories; regions with their use and free units;
  `## Blocks`: per memory its size, the 16-bit units its sections and overlay load images
  cover, the free units (also as whole 48-bit and 32-bit words) and every free range with its
  addresses and region (or "outside regions"); output sections with their input pieces;
  symbols by address; `## Section symbols`: per output section its symbols with their size
  in words (`=` declared with `.size`, `~` up to the next symbol or the section end). The text
  depends only on the inputs (names, contents, order), the memory file and the options;
  sharc-build names the objects it builds without its temporary directory. Lines of the older
  parts keep their columns (tools may parse them); new columns are only appended.

Default layout (21469): `.ivt` at 0x8C000 (IVT, 256 instructions, HWR 24-27); `.text*` from
0x8C100 in block 0; `.data* .rodata* .bss*` in block 1 from 0xB2000; `.pmdata*` in block 2;
`.data3* .bss3*` in block 3 low half; stack region in block 3 high half
(`__stack_start` = 0xE4000, `__stack_end` = 0xE8000); `.ext* .extbss*` in DDR2 0x200000.
Entry symbol `_start`.

A program with native 40-bit objects (sections `.data40 .bss40` and `.pmdata40 .pmbss40`,
width 40) gets a block for them that is 40 bits wide: the memory file's statements may start
with `[dm40]`, `[!dm40]`, `[pm40]`, `[!pm40]`, and the default files put such data in block 3
(the stack then on top of block 1) and block 2. The linker refuses a block that holds 40-bit
data and other data or the stack, defines `__sharc_imdw` (the SYSCTL bits of those blocks) and
needs `__sharc_imdw_init` (libsharc-rt `imdw.s`). A program without such sections is laid out as
above (docs/abi.md, "Native 40-bit objects").

External memory is 16 bits wide: a 32-bit word is two 16-bit locations, an ISA instruction
three (ISA address L = locations 3L.., HWR 4-44 / table 4-9), a VISA parcel one. Default DDR2
layout: `.ext*` data 0x200000-0x2FFFFF, `.exttext*` ISA code at ISA 0x200000-0x2FFFFF (data
words 0x300000-0x47FFFF), `.ext2*` data from 0x480000.

Overlays: `overlay RUN LOAD PATTERN...` in the memory file. Each matching section runs at the
start of region RUN (all at the same address; internal memory; 48/16-bit overlays in whole
pairs) and is stored packed into 32-bit words (boot payload packing) in region LOAD; the ELF
records the load address as `p_paddr` (`Section::lma`) and sharc-ldr stores the image there.
Symbols per overlay `.X`: `__load_start_X`, `__load_stop_X` (normal words), `__run_nw_start_X`
(normal-word alias of the run area) and `__start_X`/`__stop_X` (run addresses): the program
copies `__load_stop_X - __load_start_X` words to `__run_nw_start_X` (and flushes the cache for
code). Tested in the simulator e2e.

Not yet:
`--gc-sections`, DWARF pass-through.
