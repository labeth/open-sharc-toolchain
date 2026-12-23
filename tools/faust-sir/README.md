# faust-sir: a Faust backend that emits sir

`faust -lang sir` compiles a Faust program to a sharc-cc [sir](../../crates/sir) module, without going through C
(ADR-TC-FAUST-SIR, research note `faust-backend/DESIGN.md` step C). The module has the functions of Faust's
`-lang c -single` output, with the same names and calling convention (`initNAME`, `computeNAME`,
`buildUserInterfaceNAME`, ...), so a C harness written for the C output links with it.

Licence: the backend sources (`src/`), the patch and the build files are GPL-3.0-or-later, as the toolchain's
tools are (IMPL-RULES 6; the Faust compiler they are built into is LGPL-2.1-or-later, which allows this). They are
a tool: nothing from them enters libsharc-rt, the built-in headers or text pasted into generated output.
A generated `.sir` file contains only the translated Faust program, under the licences of the Faust library code
in it (`sharc-faust` applies the same licence gate to both paths).

## Build

    tools/faust-sir/build.sh [OUT]          # default OUT: target/faust-sir

- (with `source.sh`, shared with `build-wasm.sh`) clones Faust at tag 2.79.3 (public, read-only, `https://github.com/grame-cncm/faust.git`) and refuses any
  commit other than `384f648988c05640a42637cb89e7191e9ad7d6eb`;
- applies `patches/*.patch` and copies `src/` in as `compiler/generator/sir`;
- fetches faustlibraries at the commit the Faust tree records;
- builds only the `faust` executable with the C, FIR and SIR backends (`cmake/backends.cmake`,
  `cmake/targets.cmake`; cmake and g++, no LLVM, no root), `make -j$JOBS` (default 2).

Results: `OUT/bin/faust` and `OUT/bin/faust-sir` (the same with `-I OUT/share/faust`, the pinned libraries).
`DEV=1` links `src/` instead of copying it; after editing it, `make -C OUT/build -j2 faust` rebuilds.

For a web page `build-wasm.sh` builds the same source with Emscripten, with the SIR, C and WebAssembly
backends (docs/wasm.md).

## Use

    faust-sir -lang sir -single -cn NAME x.dsp -o x.sir
    sharc-cc -c -O2 -ffast-math x.sir -o x.o

The first comment lines describe the module: `; faust-sir class NAME words N inputs I outputs O` (the DSP struct
is N words; a harness allocates it as `float dsp[N]` or a struct of that size) and one
`; faust-sir declare("key", "value")` line per metadata item. `sharc-faust --sir` and
`sharc-faust difftest --via sir` use this path.

Supported: the scalar mode with binary32 (`-single`), table sub-containers (rdtable/rwtable), waveforms, the
user interface and metadata. Refused with a message: `-vec`, `-omp`, `-sch`, `-double`, `-quad`, fixed point,
`-mem`, `-os`, `-ec`, `-inpl`, `-it` and soundfiles.

## Semantics

The backend uses Faust's scalar `InstructionsCompiler` unchanged, so it sees the FIR the C backend prints, and it
translates it operation for operation as C would evaluate it: binary32 arithmetic in Faust's order, C's
int/float conversions, `?:` as branches, the libm functions by their C names (sharc-cc gives them the meaning
`<math.h>` gives them in C, so `-ffast-math` means the same for both paths). The output is therefore bit-exact
with the C path; `sharc-faust difftest --via sir` checks it.

## Lanes

`compute` gets a `lanes` fact (crates/sir `Lanes`) for each group of independent channels of
identical structure, the `par(i, N, f(i))` of a stereo strip or a filter bank. Faust's FIR has
flattened `par`, so the backend finds the groups in the sample loop (`src/sir_lanes.hh`), with no
change to Faust:

1. Each statement of the loop body writes a unit (a field, a local, an output buffer) and reads
   others (values, indices, conditions). The roots are the output buffers, or, when that finds
   fewer lane words, the fields the outputs read through locals (the bands summed into one output).
2. A unit that only one root reads (through any chain) is that root's own; a unit several roots
   read (`IOTA`, a common LFO, the bank's input) belongs to no lane. A root's own units never read
   another root's own units, so the channels are independent by construction.
3. Two roots are lanes of one group when their own statements, in program order, print the same
   FIR after renaming their own names (units, the constants and inputs only they read, loop
   counters) by first occurrence, with float literals left out (a bank's bands differ in their
   coefficients), and their renamed fields have the same types.
4. Each lane's fields (its state, delay lines included, and its own constants) are laid out as one
   block, the k-th field of every block the same quantity; the other fields keep Faust's order
   before them. The fact names the blocks' offsets and, when each lane has exactly one input or
   output channel of its own, the channels (`in [..]`, `out [..]`).
5. Lanes are paired (lanes 0 and 1, 2 and 3, ..; an odd last lane keeps its block): the two lanes of
   a pair are interleaved word by word, word i of the first at P + 2i, of the second at P + 2i + 1,
   arrays included (a run-time index is doubled), when every field is made of one-word values. The
   fact says `stride [2 2 ..]`; no `ring` or `ronly` fact is stated for interleaved fields. One SIMD
   access then moves the same word of both lanes, and sharc-cc runs the pair in PEx and PEy
   (`crates/sharc-cc/src/slpblock.rs`). `FAUST_SIR_PAIR=0` keeps the blocks.
6. When the roots above find fewer lane words, the roots' own fields one level deeper are tried, the
   roots of one channel joined first (a unit two or three groups of roots read joins them), so
   bands that reach the output only through a selection combining them (the pitch tracker) are
   found too.
7. For pairs whose lanes contain branches (selects, conditionals), the second lane's statements move
   right after the first's where no other statement's order against them changes, so both lanes'
   straight-line code shares basic blocks (`FAUST_SIR_INTERLEAVE=0` keeps the order).

The `ring` and `ronly` facts may lie inside a lane. `--check-facts` (sharc-bench, sir's
`Interp::enable_fact_checks`) confirms at run time that no value computed from one lane reaches
another lane of its group, through data, addresses, memory, calls or branches
(`crates/sir/src/lanecheck.rs`); sir-tv does not rely on the fact (it is a hint: passes may keep,
change or drop it). `FAUST_SIR_LANES=0` keeps Faust's field order and states no lanes.

## Mirrored delay lines

A ring field (every access in compute masked by its power-of-two size, not interleaved) whose
loads come in groups of indices that differ only by constants (`SirAccessScan::guards`: the FIR
index taken apart into terms and a constant, inner masks dropped; together at least
`kMinSaved` = 3 taps more than groups, as a mirror store costs about what three taps save) gets
guard words after its line, as many as the widest group spans, at most `FAUST_SIR_RING_GUARD` (default 8; `0` none),
and one scratch word (`SirLayout::fGuard`, `words`). compute repeats each store into the line at
word `LEN + min(i, GUARD)` (`SirInstVisitor::mirror`: the guard word below GUARD, else the
scratch word); the other methods copy the first GUARD words to the guard once before each return
(`remirror`), as only compute reads them. The `ring` fact carries the guard (crates/sir
`RegionKind::Ring`), the header reports `; faust-sir mirrored lines N extra words W`.

## Value ranges

Faust keeps flags and counters in `int` state words (the armed flag of a crossing detector,
`iRec11[0] = c ? 1 : iRec11[1] * (1 - x)`). `src/sir_ranges.hh` bounds them: an interval
abstract interpretation over every method's FIR (a local's range is the union of all values
assigned to it, a field's of all values stored into it, iterated from "nothing stored" to a fixed
point; a range still growing after 8 rounds becomes the full range; 32-bit wrapping arithmetic).
Fields the user interface writes or whose address is taken are not bounded. Each integer field
with a range narrower than 32 bits gets a `range %0 OFF WORDS LO HI` fact on compute (crates/sir
`RegionKind::Range`): every load and store of those words during the call reads or writes a
value in LO..=HI, which `--check-facts` confirms. The header reports
`; faust-sir ranges fields N`; `FAUST_SIR_RANGES=0` states none. sir uses them for flag products
(`crates/sir/src/boolrange.rs`, REQ-TC-412).

## Files

| file | what |
|---|---|
| `src/sir_code_container.{hh,cpp}` | the class: struct layout, functions, sub-containers, metadata |
| `src/sir_instructions.{hh,cpp}` | FIR visitor emitting sir text |
| `src/sir_event.{hh,cpp}` | event regions: the sample-and-hold rewrite of the sample loop |
| `src/sir_lanes.{hh,cpp}` | lane groups: independent identical channels, their block layout and `lanes` facts |
| `src/sir_ranges.{hh,cpp}` | value ranges of the integer fields and their `range` facts |
| `patches/0001-lang-sir-hooks.patch` | registers the backend: `build/misc/llvm.cmake`, `compiler/libcode.cpp`, `compiler/global.cpp` |
| `patches/0002-flush-output-file.patch` | the output file is whole when a library call returns |
| `patches/0003-wasm-json-verbatim.patch` | the WebAssembly factory's JSON keeps quotes and backslashes |
| `patches/0004-argument-order.patch` | the same output whatever C++ compiler built Faust (docs/wasm.md) |
| `cmake/backends.cmake`, `cmake/targets.cmake` | build configuration |
| `source.sh` | fetch, check and patch the source, for both builds |
| `build.sh`, `build-wasm.sh` | build the command line, build the WebAssembly module |
| `faust.mjs` | the WebAssembly module's calls for a page |

## Rebasing on a new Faust release

1. Set `FAUST_VERSION` and `FAUST_COMMIT` in `source.sh` to the new tag and the commit it points to
   (`git ls-remote https://github.com/grame-cncm/faust.git refs/tags/X.Y.Z^{}`).
2. Run `build.sh`. If a patch does not apply, apply it with `git apply --3way` in `OUT/faust-X.Y.Z`, fix the
   conflict (0001 only adds lines next to the C and Template backends' own), and save it with `git diff`.
   Then run `build-wasm.sh` with this Faust, built by GCC: a new call whose arguments both make trees or
   code shows as a difference in `test.mjs`, and no module is delivered. To find the source file, link the
   objects of a GCC build and a clang build in halves; then add the call to 0004.
   The calls that take the results of two others were searched for in all sources the SIR, C and WebAssembly outputs
   use, except the C++ interface for building programs in code (`box_signal_api.cpp`), which nothing here calls.
3. Fix compile errors in `src/` from FIR API changes (`compiler/generator/instructions.hh`,
   `code_container.hh`).
   `src/sir_lanes.cpp` compares statements by their `-lang fir` print (`fir_instructions.hh`): a
   change there can only change which channels are found; sharc-bench `tests/faust_lanes.rs`
   (regenerated with the new Faust) shows it.
4. Gate: `sharc-faust difftest --via sir` over the corpus must stay bit-exact against the C path at -O2,
   -Os and fast math, and the C path against x86, as before the upgrade. Update `ADR-TC-FAUST-SIR` and
   `docs/faust.md` with the new version.
