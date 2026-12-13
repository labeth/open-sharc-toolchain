# sharc-as

Assembler for the ADSP-2146x SHARC: PGR instruction syntax, ELF32 objects. Language reference:
`docs/assembler.md`.

Modelled: all ISA (48-bit) instruction forms of PGR ch. 10 (types 1-25), via `sharc-isa`;
compute patterns generated from the `sharc-isa` disassembly text, so the assembler accepts
what the disassembler prints; C-like preprocessor; sections with 16/32/40/48/64-bit views;
data directives; macros; relocations for every symbolic operand kind.

Tests: every ISA form (random words steered per form: decode -> text -> assemble -> decode ->
same text); one example of each PGR chapter 9 instruction type (`tests/data/pgr_examples.s`,
our own); manual encodings (loader manual listing 5-3); per directive; relocations per operand kind; diagnostics.

Not yet: VISA instructions, `IF PEx/PEy` SIMD condition syntax, default multiplier modifiers,
DWARF line info, listings.

Sources: SHARC PGR rev 2.4 ch. 9-12; loader manual listing 5-3 (encodings).
