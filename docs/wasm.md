# The toolchain in a web page

Faust, the compiler, the assembler, the linker and the WCET analyser run in a browser, a worker or
Node as two WebAssembly modules, without a server (ADR-TC-WASM). The object, the linked image and
the WCET report are the bytes the native tools write for the same input and options.

## Build

    rustup target add wasm32-unknown-unknown
    tools/sharc-wasm/build.sh [OUT]         # default OUT: target/sharc-wasm
    tools/faust-sir/build-wasm.sh [OUT]     # default OUT: target/faust-wasm; needs emcc (4.0.23)

The first writes `sharc.wasm` and `sharc.mjs`. The second writes to `OUT/dist` the Faust compiler
(`libfaust-wasm.wasm`, `.mjs`), its libraries (`libfaust-wasm.data`), our entry points (`faust.mjs`),
Faust's licence (`COPYING.txt`) and the exact source of the build (`SOURCE.txt`). A site that ships
the Faust module ships all of `dist` (docs/third-party.md).

## Use

```js
const faust = await Faust.load();
const f = faust.translate({ source, name: 'gain', lang: 'sir' });       // or 'c': {text, json}
const p = faust.webAssembly({ source, name: 'gain' });                  // {bytes, json}: a preview

const tc = await Toolchain.load(fetch('sharc.wasm'));
const m = tc.faust({ dsp: 'gain.dsp', name: 'gain', via: 'sir', raw: f.text });
const options = ['-O2', '-ffast-math', '-fwcet-safe'];
const o = tc.compile({ path: 'gain.sir', text: m.source, options });    // {object}
const x = tc.link({ objects: [{ name: 'gain.o', bytes: o.object }] });  // {elf, map}
const w = tc.wcet({ elf: x.elf, entry: '_computegain' });               // {cycles, text}
```

Every result has `ok` and `diagnostics` (`severity`, `file`, `line`, `col`, `message`; a line or
column that is not known is 0). The calls block: run them in a worker. Faust itself names a line
only for some errors, and never a column.

- `files` of `Faust.translate` and `Faust.webAssembly` lie beside the source for that call.
- `Faust.patchLibraries` changes the bundled libraries for later calls.
- `files` of `Toolchain.compile` are the headers `#include` finds, before the built-in ones.
- A Rust program uses the same calls through the crate `sharc-embed`; a crate that is itself built
  for `wasm32-unknown-unknown` can also depend on `sharc-cc` and the other crates directly, with
  `default-features = false`: the e-graph pass imports JavaScript functions. Such a crate passes
  `-fwcet-safe` itself; only `sharc-embed` checks for it.

## Limits

- **`-fwcet-safe` or `-Os` is required.** Without them the compiler may bind a loop to a clocked
  kernel, and the search for one needs a SAT solver in C++ that is not part of the module. Such a
  compile is refused; it never gives other code than the native compiler.
- One thread. The output does not depend on the number of threads, the time does.
- Options that name files, outputs or profiles, or that start a prover, are refused.
- A panic of the compiler ends the instance, not the page: the call returns the panic's text as a
  diagnostic and the next call starts a new instance.
- The first link of an instance compiles the run-time library, which takes seconds; later links use it.

## The order of Faust's fields

Faust numbers its variables while it generates the code of a call's arguments, and C++ leaves the
order in which arguments are evaluated to the compiler: GCC takes the last first, clang (which
Emscripten is) the first. Both outputs were correct, but the fields and with them the object's bytes
differed. `tools/faust-sir/patches/0004-argument-order.patch` gives the order in Faust's code, so
a Faust of this repository writes the same output whatever compiler built it. A Faust from elsewhere
may give other objects than the page. A new Faust version can bring a new such call, so
`build-wasm.sh` compares the module with a native Faust built by GCC (`tools/faust-sir/test.mjs`:
the bench programs and all of Faust's examples, errors too) and delivers it only if they agree.

## Test

    node --test tools/sharc-wasm/test.mjs

builds each program of `crates/sharc-bench/faust` in WebAssembly and with the native tools and
compares the objects, the images and the reports; the head of the file names its environment.
