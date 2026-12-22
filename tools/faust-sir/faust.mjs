// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-FAUST-SIR
// Faust 2.79.3 in a web page, worker or Node (docs/wasm.md): the module of build-wasm.sh with
// its libraries, and the three outputs a sound needs from one source. No server.
//
//   const faust = await Faust.load();                       // {locateFile} as for Emscripten
//   faust.translate({source, name: 'gain', lang: 'sir'})    // or 'c': {text, json}
//   faust.webAssembly({source, name: 'gain', poly: false})  // {bytes, json} for the preview
//
//   faust.patchLibraries((file, text) => text);             // change the bundled .lib files
//
// `files` ({name: text}) of a call lie beside its source, for `import("mine.lib")`, in that call
// only. Every result has `ok` and `diagnostics: [{severity, line, col, file, message}]`; the other
// members are there only when `ok`. `faust.module` is Emscripten's module with Faust's own
// bindings (`new faust.module.libFaustWasm()`), what @grame/faustwasm's LibFaust wraps.

import FaustModule from './libfaust-wasm.mjs';

/** The bundled libraries, and the directory of a call's own files. */
const LIBRARIES = '/usr/share/faust';
const BESIDE = '/beside';
/** A file name without a directory: a source may come from anybody. */
const PLAIN = /^\w[\w.-]*$/;

// TRLC-LINKS: REQ-TC-1575
/** Where the .wasm and .data files lie unless a caller's `locateFile` says otherwise: here. */
function beside(file) {
  const url = new URL(file, import.meta.url);
  const node = typeof process !== 'undefined' && !!process.versions?.node;
  return node ? decodeURIComponent(url.pathname) : url.href;
}

// TRLC-LINKS: REQ-TC-1575
/** Faust's message as diagnostics: `FILE:LINE : ERROR : text`, or a text without a place. */
export function diagnostics(text) {
  const all = text.trim();
  const m = /^([^\n:]*):(-?\d+) : (ERROR|WARNING) : ([\s\S]*)$/.exec(all);
  const [file, line, kind, message] = m
    ? [m[1], Math.max(0, +m[2]), m[3], m[4]]
    : ['', 0, 'ERROR', all.replace(/^ERROR : /, '')];
  return [{ severity: kind.toLowerCase(), line, col: 0, file, message }];
}

export class Faust {
  #lib;

  // TRLC-LINKS: REQ-TC-1575
  constructor(module) {
    this.module = module;
    this.#lib = new module.libFaustWasm();
  }

  // TRLC-LINKS: REQ-TC-1575
  static async load(options = {}) {
    return new Faust(await FaustModule({ locateFile: beside, ...options }));
  }

  // TRLC-LINKS: REQ-TC-1575
  get version() {
    return this.#lib.version();
  }

  // TRLC-LINKS: REQ-TC-1575
  /** Replaces each bundled library by `patch(file, text)`, for every later call. */
  patchLibraries(patch) {
    const { FS } = this.module;
    for (const file of FS.readdir(LIBRARIES).filter((f) => f.endsWith('.lib'))) {
      const path = `${LIBRARIES}/${file}`;
      FS.writeFile(path, patch(file, FS.readFile(path, { encoding: 'utf8' })));
    }
  }

  // TRLC-LINKS: REQ-TC-1575
  /** `f(options)` with `files` in a directory that Faust searches first, which is then removed. */
  #beside(files, f) {
    const { FS } = this.module;
    const bad = Object.keys(files).find((n) => !PLAIN.test(n));
    if (bad !== undefined) return { ok: false, diagnostics: diagnostics(`${bad}: not a plain file name`) };
    FS.mkdir(BESIDE);
    try {
      Object.entries(files).forEach(([n, text]) => FS.writeFile(`${BESIDE}/${n}`, text));
      return this.#run(() => f(['-I', BESIDE]));
    } finally {
      this.#remove(BESIDE);
    }
  }

  // TRLC-LINKS: REQ-TC-1575
  /** Removes a directory of plain files. */
  #remove(dir) {
    const { FS } = this.module;
    const files = FS.readdir(dir).filter((n) => n !== '.' && n !== '..');
    files.forEach((n) => FS.unlink(`${dir}/${n}`));
    FS.rmdir(dir);
  }

  // TRLC-LINKS: REQ-TC-1575
  /** Runs `f`; an error of the compiler (a C++ exception, which ends as a JavaScript one) as a result. */
  #run(f) {
    const m = this.module;
    // the exception does not unwind the module's stack
    const stack = m._emscripten_stack_get_current();
    try {
      return { ok: true, diagnostics: [], ...f() };
    } catch (e) {
      m.__emscripten_stack_restore(stack);
      let text = '';
      try {
        text = this.#lib.getErrorAfterException();
        this.#lib.cleanupAfterException();
      } catch { /* not an error Faust reported */ }
      return { ok: false, diagnostics: diagnostics(text || `internal error in Faust: ${e?.message ?? e}`) };
    }
  }

  // TRLC-LINKS: REQ-TC-1575
  /**
   * Faust's `-lang sir` or `-lang c` output of `source` with `-single -cn name`, and the JSON
   * description of its interface. `file` is the name messages and metadata show.
   */
  translate({ source, name, file = `${name}.dsp`, lang = 'sir', args = [], files = {} }) {
    const { FS } = this.module;
    const out = '/tmp/faust-out';
    const json = `/${file}.json`;
    return this.#beside(files, (search) => {
      const line = ['-lang', lang, '-single', '-cn', name, ...search, ...args, '-json', '-o', out].join(' ');
      if (!this.#lib.generateAuxFiles(file, source, line)) throw new Error('no output');
      const text = FS.readFile(out, { encoding: 'utf8' });
      const description = FS.readFile(json, { encoding: 'utf8' });
      FS.unlink(out);
      FS.unlink(json);
      return { text, json: description };
    });
  }

  // TRLC-LINKS: REQ-TC-1575
  /** The WebAssembly module of `source` for the browser; `poly`: memory shared by the voices. */
  webAssembly({ source, name, poly = false, args = [], files = {} }) {
    return this.#beside(files, (search) => {
      const f = this.#lib.createDSPFactory(`${name}.dsp`, source, ['-ftz', '2', ...search, ...args].join(' '), !poly);
      try {
        const bytes = Uint8Array.from({ length: f.data.size() }, (_, k) => f.data.get(k));
        return { bytes, json: f.json };
      } finally {
        f.data.delete();
        this.#lib.deleteDSPFactory(f.cfactory);
      }
    });
  }
}
