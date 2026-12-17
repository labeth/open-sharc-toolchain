# sharc-binutils

`sharc-objdump [-h] [-t] [-r] [-d] [-s] [-x]` (section headers, symbols, relocations,
disassembly with labels/branch targets/relocation notes, contents) and `sharc-nm [-n]`
(nm-style type letters: T/t code, D/d data, R/r read-only, B/b NOBITS, A absolute, U undefined,
W/w weak) for our ELF32 SHARC objects and executables.

Disassembly: `sharc-isa` (PGR syntax), ISA (48-bit) code; the text re-assembles with
`sharc-as` to the same words (test). Not yet: VISA code, DWARF line display.

`sharc-size [-T mem] EXE`: memory use per block and region (KiB, from 16-bit units, data sheet
table 3), section list with view/address/words/memory, overlays counted once at run address
plus their load images.

`sharc-addr2line -e EXE [-f] ADDR...`: file:line (and symbol) from `.debug_line`.

`sharc-build -o OUT.ldr [-T mem] [-I dir] [-D n=v] [-g] [--ext-init FILE] [-e entry]
[--nostdlib] [--keep DIR] inputs...`: one command from `.s`/`.c`/`.o` to a verified SPI-slave
boot stream (+ OUT.elf, OUT.map, size report). `.c` goes through the `sharc-cc` binary
(`$SHARC_CC`, next to sharc-build, or PATH), which also links crt0 and libsharc-rt.
Clocking profiles (docs/design/clocking.md 4.35): profile with `sharc-bench` on a
representative input (it writes `X.c.clockprof` beside each source with a clocked loop),
then build: `sharc-cc` compiles `X.c` with `X.c.clockprof`, and a Faust program `NAME.dsp`
is compiled with `NAME.dsp.clockprof` when it exists. `-fclock-profile-use=FILE` (one
profile for every compile), `-fno-clock-profile` (none) and `-fclock-profile-generate` go
to every compile. Firmware and factory builds use `-fwcet-safe`, which wins over every
profile: no loop is clocked.
