# sharc-obj

ELF32 object format for the open SHARC toolchain (spec: `docs/object-format.md`).

Modelled: ELF32 LE header with private `e_machine` 0x9053; word-addressed sections of width
16/32/40/48/64 (`sh_entsize` = word bytes); PROGBITS/NOBITS; symbol table (locals first);
`SHT_RELA` relocations with the SHARC field types in `src/reloc.rs` (field positions from PGR
chapter 10); executables with one `PT_LOAD` per allocatable section.

Not yet: DWARF sections, VISA relocation types, section groups, `SHT_REL`.

Sources: System V gABI (ELF32), SHARC PGR rev 2.4 ch. 4 and 10, ADSP-21469 data sheet table 3.
