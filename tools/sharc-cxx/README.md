# sharc-cxx

C++ for the SHARC processors of `sharc-cc`: ADSP-2146x, ADSP-2137x, ADSP-21489 and ADSP-2156x.
Clang reads the C++, LLVM optimizes it, `sharc-lower` writes it as C, and `sharc-cc` compiles that C.

It is for firmware: classes, templates, virtual functions, lambdas, `new` and `delete`, and a small
part of the standard library. There are no exceptions and no run-time type information.

**All results come from the simulator. No program of this compiler has run on a processor yet.**

## Install

You need Rust, Python 3.10, a C++20 compiler, `make` and LLVM 18 to 23 with Clang.

Ubuntu 24.04 and other Debian systems:

```sh
sudo apt install llvm-18-dev libclang-18-dev libclang-cpp18-dev clang-18
```

Newer versions are at <https://apt.llvm.org>. macOS: `brew install llvm`.

Then, with [open-sharc-sim](https://github.com/labeth/open-sharc-sim) beside this repository for the
tests:

```sh
cargo build --release -p sharc-cc
make -C tools/sharc-cxx LLVM_CONFIG=llvm-config-18
```

On a Mac with Homebrew it is `LLVM_CONFIG="$(brew --prefix llvm)/bin/llvm-config"`. `make` says what is
missing or too old. The driver remembers which Clang it was built for; nothing has to be on `PATH`.

## Use

```cpp
// gain.cpp
template <int n> struct Gain {
    float amount;
    void run(float *x) const { for (int i = 0; i < n; ++i) x[i] *= amount; }
};
int main() {
    float block[4] = {1, 2, 3, 4};
    Gain<4>{2.5f}.run(block);
    return int(block[3]);
}
```

```sh
tools/sharc-cxx/sharc-cxx -mcpu=adsp-21489 -O2 gain.cpp -o gain.elf
printf 'c 100000\nregs\nq\n' | ../open-sharc-sim/target/release/sharc-dbg -mcpu=adsp-21489 gain.elf
```

`R0` is then 10. C, assembly and object files may stand beside the C++ files.

| option | |
|---|---|
| `-mcpu=` | `adsp-2146x` (default), `adsp-2137x`, `adsp-21489` or `adsp-2156x` |
| `-c -emit-llvm` | one object per C++ file, for make. Only `sharc-cxx` can link it |
| `-c`, `-S` | one SHARC object, or one assembly file, of all the C++ files together |
| `-fwhole-program` | nothing but `main()` is called from C, assembly or an interrupt: smaller and faster |
| `--emit-c`, `--emit-llvm` | print what the C++ became |

`-I -D -U -include -isystem -std= -W -M -fstrict-aliasing` go to Clang, all others to `sharc-cc`.

Two `-c` objects may use the same templates and inline functions; each then has its own copy. An
inline variable, or a static variable in an inline function, must be one object for the program:
there the linker reports a duplicate symbol. Use `-c -emit-llvm`, or compile all files at once.

## What differs from a PC

- **Everything counts words of 32 bits.** `sizeof(char)`, `sizeof(short)`, `sizeof(float)` and
  `sizeof(double)` are 1, `sizeof(long long)` is 2, an empty class has size 1. `alignas(8)` means 8 words.
  A `char` holds 32 bits, a `double` is single precision. An `unsigned char` therefore does not fit
  into an `int`, and becomes `unsigned` in arithmetic.
- **Layout is that of C.** A class without virtual functions looks like the same `struct` in C,
  bit-fields included.
- **An `int *` may look at a `float`.** Other compilers assume that it does not. `-fstrict-aliasing` lets this
  one assume it too, which makes code with delay lines in objects faster. Such a program copies with `memcpy`
  or looks through a `char *`.
- **Static objects** whose constructor is not a constant run it at the start of `main()`. If `main()` is
  in C, call `sharc_run_constructors()` of `<sharc_cxx.h>` from a C++ function first. Destructors of static
  objects never run.
- **Memory.** `new` calls `malloc` and ends the program if there is none left; `new (std::nothrow)`
  gives null. Your own `operator new` replaces it.
- **Places and interrupts**: `float pm table[64]` lies in program memory. `#pragma section("name")`,
  `#pragma interrupt_complete`, `#pragma optimize_for_speed`, `optimize_for_space` and `optimize_as_cmd_line`
  hold for the next function, `__attribute__((section("name")))` works as in C.
- **`asm`** takes registers in (`"r"`) and gives one register out (`"=r"` or `"+r"`), with the templates of
  `sharc-cc`. `sharc_cycles()` of `<sharc_cxx.h>` reads the cycle counter.

The headers are `<algorithm> <array> <cassert> <cfloat> <climits> <cmath> <complex> <cstddef> <cstdint>
<cstdio> <cstdlib> <cstring> <initializer_list> <iterator> <limits> <new> <type_traits> <utility>`, each with
its most used parts, and their C forms. There are no containers and no streams.

## What it refuses

A construct without a translation ends with a message, never with a wrong program: exceptions,
`dynamic_cast` and `typeid`, virtual base classes, pointers to member functions, `thread_local`, atomics,
functions with `...` defined in C++ (calls work), arrays of variable length, `new` of an over-aligned type,
`wchar_t` and prefixed strings, `asm` outside a function or with other operands, a `sizeof` whose operand
needs parentheses, arithmetic on a pointer that was copied into an integer as plain memory (cast it
with `uintptr_t`).

The code of LLVM 18 is larger than that of 23: by 13 % for the largest firmware measured.

There is no debug information for C++ lines, and no compatibility with objects of other C++ compilers.

**macOS is untested.** The tool ran on Linux only; nobody has built it or run its tests on a Mac.

## Tests

```sh
python3 tools/sharc-cxx/tests/check.py            # all, about twenty minutes on one core
python3 tools/sharc-cxx/tests/check.py -k 21489 -v
```

`tests/cases` run on this computer and on the simulator, for every processor, at `-O0`, `-O2` and `-Os`, and
must give the same values: 4,709 of them. The ADSP-2137x has too little memory for `-O0`. The other
tests cover C callers, interrupts, sections, the command line and each refusal above.

All tests pass with LLVM 18 and 23, which CI repeats. With LLVM 19 to 22 only those of the ADSP-2146x ran.

## How it works

`source.py` rewrites the preprocessed text: a `char` becomes another type of 32 bits, and a size is
divided by four, because Clang computes with bytes of 8 bits. `layout.cpp`, a Clang plugin, makes `bool`,
`short` and `double` one word and marks each cast between pointer and integer, so that LLVM cannot mix its byte
offsets with the program's word addresses. `sharc-lower` turns the optimized LLVM IR into C: `prepare.cpp`
changes the module, `values.cpp`, `instructions.cpp`, `loops.cpp` and `functions.cpp` write it. `sharc-cc`
chooses every instruction; a loop that counts up with `<` gets the loop hardware, as in C. `compat.h` holds what differs
between the versions of LLVM. `make LLVM_CONFIG=... OUT=directory` and `SHARC_CXX_TOOLS=directory` keep two
versions side by side.
