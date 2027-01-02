# Mixer firmware status

**All results are from simulators. Nothing here has run on a real X32, WING or any other board.** Both the open toolchain and CCES built the X32 firmware with the same change to how it clears memory.

The cycle and size comparisons with CCES below were measured by the authors of the mixer
firmware (reported in commit b64a576, 31 December 2026). Passes changed since then and the
comparisons were not repeated.

## What works

- The compiler, assembler, linker and SPI boot tools target ADSP-21371 and ADSP-21489. The [simulator](https://github.com/labeth/open-sharc-sim) distinguishes their memory maps, clocks and SDRAM controllers.
- The [C runtime](../crates/libsharc-rt/README.md) provides startup, allocation, memory, string and math functions. Independent [audio kernels](dsp-audio.md) cover selected ADI library operations, including filters, vector math and windows.
- The experimental [C++17 frontend](../tools/sharc-cxx/README.md) builds freestanding code for every processor of `sharc-cc`, with LLVM 18 to 23. Its tests compare each value of the simulator with a native build.
- X32 DSP1 used fewer cycles than CCES in all four scenes: 20,933 / 26,561 / 28,917 / 57,590 versus 22,520 / 28,144 / 30,509 / 59,259 at the same clocks and SDRAM settings. The image used 4,831 program words versus 5,085. Gate and compressor processing beat CCES on both targets.
- X32 DSP2 used fewer cycles than CCES at peak and on average in all 22 scenes. The full rack peaked at 27,983 cycles per block versus 29,510. The image used 11,987 program words versus 12,037. All 40 output files matched the reference run, with no glitches. These DSP2 figures are from the first version of `sharc-cxx`, which replaced known loops by assembly. That part is gone. Nine effects were then measured one by one in the simulator, with `-fstrict-aliasing` and no wait states for external memory: the longest block of eight takes 2 to 28 % more cycles than with that version, that of the ninth 46 % fewer. The output is the same.
- All four [WING bypass images](../tools/wing/README.md) booted in simulation, passed the audio transfer checks and stopped transmitting on overrun. Mixer and effects callbacks also run in separate test programs.
- The test suite has separate host comparisons, using glibc for decimal formatting, x86-64 for reference audio kernels and GCC for bit-field promotion rules.

## What is missing

- Production firmware validation, including WING processing beyond bypass, board boot and live audio checks.
- Full C and C++ library coverage and drop-in compatibility with ADI libraries. The simulator also lacks cycle-accurate SDRAM timing.
