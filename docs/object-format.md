# Object format (ELF32 for SHARC, ours)

Produced by `sharc-as` and `sharc-ld`, read by `sharc-ld`, `sharc-ldr`, `sharc-objdump`,
`sharc-nm`. Implementation: `crates/sharc-obj`. The layout is plain System V gABI ELF32; the
SHARC rules below only give meaning to fields the gABI leaves to the processor.

## Header

| field | value |
|---|---|
| `EI_CLASS` / `EI_DATA` | `ELFCLASS32` / `ELFDATA2LSB` |
| `e_type` | `ET_REL` (assembler output) or `ET_EXEC` (linker output) |
| `e_machine` | `0x9053` (`EM_SHARC_OPEN`). Private value in the informal 0x9000+ range used for unregistered machines. Deliberately *not* the registered SHARC number, so our files are never confused with vendor objects. |
| `e_flags` | bits 7..0: processor family, 1 = ADSP-2146x. Bits 9..8: the format of C `double` the object's interface depends on, bits 11..10: that of `long double` (0 = none: links with any; 1 = 32-bit, 2 = 40-bit, 3 = IEEE binary64). Other bits 0. |
| `e_entry` | instruction address of the entry point (executables) |

The floating-format fields come from the compiler (docs/abi.md, "Floating data model"): the
`sharc-cc` driver sets them in the objects it assembles, and the assembler directives
`.double_size N;` and `.long_double_size N;` (N = 32, 40 or 64; a second one with another N is
an error) set them in any object; a listing has them when a format other than the 32-bit one is
used. `sharc-ld` refuses inputs whose nonzero fields differ and gives the executable the
common nonzero value.

## Words, addresses, views

The ADSP-2146x has no byte addressing. The same internal RAM is seen through four address
views (data sheet Table 3, "Internal Memory Space"): long word (64 bits), extended precision /
instruction (48 bits), normal word (32 bits), short word (16 bits).

- Every allocatable section holds words of one width. `sh_entsize` is that width in bytes:
  2 (short), 4 (normal), 6 (48-bit instructions, or 40-bit data with `SHF_SHARC_W40`), 8 (long).
- Each word is stored little-endian in `sh_entsize` bytes (a 48-bit instruction
  `0x0123456789AB` is stored `AB 89 67 45 23 01`).
- `sh_addr`, `st_value`, `e_entry`, `p_vaddr` and `p_paddr` are **word addresses in the
  section's own view** (instruction address for 48-bit code, normal-word address for 32-bit
  data, ...). `sh_size` stays in bytes (= words x `sh_entsize`), so generic ELF tools still walk
  the file. `sh_addralign` is in words.
- In `ET_REL` files `st_value` is a word offset into the symbol's section; in `ET_EXEC` an
  absolute word address. `st_size` is in words.

## Section flags

| flag | value | meaning |
|---|---|---|
| `SHF_ALLOC`, `SHF_WRITE`, `SHF_EXECINSTR` | gABI | as usual |
| `SHF_SHARC_PM` | `0x10000000` | declared in the PM space (`.section` qualifier); a placement hint, PM and DM share the internal blocks on the 2146x |
| `SHF_SHARC_W40` | `0x20000000` | 48-bit storage holds 40-bit extended-precision data, not instructions |

`SHT_PROGBITS` sections have contents; `SHT_NOBITS` sections are zero-filled at boot (the
loader emits ZERO blocks for them).

## Relocations

Only `SHT_RELA` (explicit addend, `Elf32_Rela`). `r_offset` is a byte offset into the target
section, a multiple of `sh_entsize` (word index x `sh_entsize`). `r_info` = symbol << 8 | type.

Each type is a bit field in one storage word. `S` = symbol word address, `A` = addend,
`P` = address of the storage word (for instructions: the address of the instruction itself, the
base of "(pc,10) is 10 relative addresses after this instruction", PGR 4-17). Instruction fields are in the
48-bit opcode frame.

| code | name | field | value | check | source |
|---|---|---|---|---|---|
| 0 | `R_SHARC_NONE` | - | - | - | |
| 1 | `R_SHARC_DATA32` | whole 32-bit word | S+A | signed or unsigned 32 | `.word sym` |
| 2 | `R_SHARC_DATA16` | whole 16-bit word | S+A | signed or unsigned 16 | short-word data |
| 3 | `R_SHARC_DATA64_LO` | bits 31..0 of a long word | S+A | 32 | long-word data |
| 4 | `R_SHARC_ADDR24` | opcode 23..0 | S+A | unsigned 24 | type 8a direct JUMP/CALL, PGR 10-13 |
| 5 | `R_SHARC_PCREL24` | opcode 23..0 | S+A-P | signed 24 | types 8a, 12a, 13a RELADDR, PGR 10-13, 10-18 |
| 6 | `R_SHARC_ADDR32` | opcode 31..0 | S+A | signed or unsigned 32 | types 14a-17a, 19a `<data32>`/`<addr32>` |
| 7 | `R_SHARC_PCREL6` | opcode 32..27 | S+A-P | signed 6 | types 9a, 10a RELADDR, PGR 10-14 |
| 8 | `R_SHARC_DATA16_I39` | opcode 39..24 | S+A | signed or unsigned 16 | type 12a loop count, PGR 10-18 |
| 9 | `R_SHARC_DATA48_HI32` | bits 47..16 of a 48-bit word | S+A | 32 | 40-bit data words (value in the upper 32 bits of the 40-bit field) |

| 10 | `R_SHARC_BYTE32` | four bytes (little-endian) at a byte offset of a byte section | S+A | 32 | DWARF addresses (`DW_LNE_set_address`) |

VISA code (section width 16, `SHF_EXECINSTR`: short-word addresses, instructions of 1-3 parcels,
PGR 10-1): the field is in the MSB-aligned 48-bit frame of the instruction whose first parcel is
at `r_offset`; `P` and code `S` are short-word addresses.

| code | name | parcels | field | value |
|---|---|---|---|---|
| 16 | `R_SHARC_V_ADDR24` | 3 | 23..0 | S+A |
| 17 | `R_SHARC_V_PCREL24` | 3 | 23..0 | S+A-P |
| 18 | `R_SHARC_V_ADDR32` | 3 | 31..0 | S+A |
| 19 | `R_SHARC_V_PCREL6` | 3 | 32..27 | S+A-P |
| 20 | `R_SHARC_V_PCREL6_32` | 2 | 32..27 | S+A-P (type 9b) |
| 21 | `R_SHARC_V_DATA16_32` | 2 | 31..16 | S+A (types 16b, 17b) |
| 22 | `R_SHARC_V_COUNT16` | 3 | 39..24 | S+A (type 12a) |

## Executables

`sharc-ld` writes `ET_EXEC` with one `PT_LOAD` per non-empty allocatable section
(`p_vaddr` = `p_paddr` = word address, `p_filesz`/`p_memsz` in bytes, `p_align` = word size in
bytes), the section headers (kept, so `sharc-ldr` can pick the width of every block), and the
symbol table.

Overlays: `p_paddr` of an overlay's `PT_LOAD` is its load image address (normal words); the
image is the section's words packed into 32-bit words like boot payload (48-bit pairs into
three words, 16-bit pairs into one, 64-bit as low/high). `p_vaddr`/`sh_addr` stay the run
address.

## Non-allocated sections

Sections without `SHF_ALLOC` are kept by the linker (same-named inputs concatenated in input
order, absolute relocations applied with their final values) and are never loaded by
sharc-ldr. Byte sections carry DWARF; word sections carry tool data, e.g. `.wcet.loops`
(32-bit words; entries `[loop header address (R_SHARC_DATA32 against a code symbol + offset),
max count, optional min]`, produced by sharc-cc for `#pragma loop_count`, read by sharc-wcet)
and `.wcet.guards` (4 words per record: fallback entry or test-block start and end addresses,
guard id and record kind, guard kind; produced by sharc-cc for the loops it versions, read by
sharc-wcet, whose README "Guards" defines it), and `.sharc.lw` (one word an entry: the address of
an object that code of the input addresses with long-word moves of PX, produced by sharc-cc for
40-bit floats; sharc-ld refuses the link when an entry lies in a memory the description calls
`external`, docs/abi.md "Alignment and the long-word move").
PC-relative and VISA relocation types are not allowed there.

## Debug information

Non-allocated byte sections (`sh_entsize` = 1, `Width::W8`) carry DWARF. Implemented:
`.debug_line`, DWARF version 4, 32-bit format, 4-byte addresses, one sequence per code
section. Line-program addresses are instruction word addresses and
`minimum_instruction_length` = 1 (one 48-bit instruction per address unit). In objects the
`DW_LNE_set_address` operands are relocated by `R_SHARC_BYTE32` against the code section's
section symbol; the linker concatenates `.debug_*` sections of the same name and applies them.
Function names and sizes come from the ELF symbol table (`.type`/`.size`); there is no
`.debug_info` yet. `sharc_obj::debug::DebugInfo` reads executables: `line(pc)`, `symbol(pc)`,
`address_of(file, line)`, `lookup_symbol`, `symbols()`, `sections()`.
