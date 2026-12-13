# Architecture

An open toolchain for Analog Devices SHARC processors, starting with the ADSP-2146x
(ADSP-21469). No open-source compiler, assembler or linker exists for SHARC; the vendor's
toolchain is proprietary. Written only from public documentation (see `CONTRIBUTING.md`).

## Long-term choice: own compiler infrastructure in Rust (decision ADR-TC-001)

The ADSP-2146x has no byte addressing: the smallest addressable unit is a 16-bit short word
and the natural unit a 32-bit word (`CHAR_BIT` = 32 in C terms). Compared options:

| option | for | against |
|---|---|---|
| LLVM backend (C via clang, Rust via rustc) | ecosystem, optimisers | LLVM, clang and Rust assume 8-bit bytes throughout (non-8-bit-byte support is not upstream); out-of-tree backend maintenance; hardware loop stacks, circular DAG buffers, dual-PE SIMD, 40-bit float and multifunction packing fit poorly |
| GCC backend | `BITS_PER_UNIT` ≠ 8 historically existed | that support has rotted since the c4x removal; GPL; heavy to maintain |
| **own compiler in Rust** | designed around SHARC: word-addressed memory, PM/DM dual buses, SIMD PEx/PEy, zero-overhead loops, circular buffers, multifunction compute+dual-move; the same IR can run on a PC (test sounds before deploying); one language for the whole project | we write the optimiser ourselves |

Chosen: own infrastructure:

1. `sharc-isa`: the instruction set as data (decode + encode tables, register model, syntax),
   shared with the simulator `open-sharc-sim`.
2. `sharc-as`: assembler (ADI-compatible syntax subset, so manual examples assemble), producing
   ELF32 relocatable objects with SHARC memory spaces (PM 48-bit code, DM/PM data, short/normal/
   long word sections).
3. `sharc-ld`: linker with a memory-map description (internal blocks, external DDR2), overlays.
   With `-Map` it writes a deterministic map file (memories, regions, per-block used and free 16-bit units
   with free ranges, sections, symbols, section symbols with sizes; format in crates/sharc-ld/README.md,
   REQ-TC-370..372).
4. `sharc-ldr`: boot-stream builder per the ADI loader format (SPI slave 32-bit packing, block
   tags, boot kernel, final init), and the matching parser/verifier.
5. `sharc-objdump`, `sharc-nm`.
6. `sir`: a typed SSA IR with DSP primitives (fixed/float arithmetic, saturation, fractional
   multiply-accumulate, circular buffers, vectors of 2 for SIMD), an interpreter (bit-exact SHARC
   arithmetic semantics), and later a native JIT/AOT for PC testing.
7. `sharc-cc`: backend `sir` → SHARC: instruction selection, register allocation over the dual
   register files, hardware-loop formation, software pipelining (modulo scheduling), multifunction
   and dual-move packing, SIMD selection.
8. Frontends: **C (C11 with CHAR_BIT 32, like the vendor compiler's model)** first, so existing DSP
   C code ports; then a dataflow DSP language for sound blocks (block diagrams → `sir`); a Rust
   subset frontend can follow.
9. `libsharc-rt`: crt0, interrupt dispatch, memcpy & friends, float/fixed helpers, a DSP math
   library (FIR/IIR/FFT, also driving the 2146x accelerators).

Verification: every tool is tested against the simulator (`open-sharc-sim` crate `sharc`):
assemble → link → run in the simulator → compare with the `sir` interpreter.
