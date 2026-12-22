// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-EMBED
// The toolchain in a web page or worker (docs/wasm.md): the JavaScript side of
// crates/sharc-embed/src/exports.rs. No server, no files.
//
//   const tc = await Toolchain.load(fetch('sharc.wasm'));     // or bytes, or a Module
//   const m = tc.faust({dsp: 'gain.dsp', name: 'gain', via: 'sir', raw});
//   const o = tc.compile({path: 'gain.sir', text: m.source, options: ['-O2', '-ffast-math', '-fwcet-safe']});
//   const x = tc.link({objects: [{name: 'gain.o', bytes: o.object}], options: []});
//   const w = tc.wcet({elf: x.elf, entry: '_computegain', annotations: ''});
//
// Every result has `ok` and `diagnostics: [{severity, line, col, file, message}]`; the other
// members are there only when `ok`.

const enc = new TextEncoder();
const dec = new TextDecoder();
// TRLC-LINKS: REQ-TC-1574
const bytes = (x) => (typeof x === 'string' ? enc.encode(x) : x);

// TRLC-LINKS: REQ-TC-1574
/** A request message (exports.rs): the count, then each field's length and bytes. */
function encode(fields) {
  const size = fields.reduce((n, f) => n + 4 + f.length, 4);
  const message = new Uint8Array(size);
  const view = new DataView(message.buffer);
  view.setUint32(0, fields.length, true);
  let at = 4;
  for (const f of fields) {
    view.setUint32(at, f.length, true);
    message.set(f, at + 4);
    at += 4 + f.length;
  }
  return message;
}

// TRLC-LINKS: REQ-TC-1574
/** The fields of an answer message. */
function decode(message) {
  const view = new DataView(message.buffer, message.byteOffset, message.byteLength);
  let at = 4;
  return Array.from({ length: view.getUint32(0, true) }, () => {
    const start = at + 4;
    at = start + view.getUint32(at, true);
    return message.slice(start, at);
  });
}

// TRLC-LINKS: REQ-TC-1574
/** A copy of the answer block at `at`: its size, then its bytes. */
function block(memory, at) {
  const size = new DataView(memory.buffer).getUint32(at, true);
  return new Uint8Array(memory.buffer).slice(at + 4, at + 4 + size);
}

// TRLC-LINKS: REQ-TC-1572
/** The diagnostic of a line `severity TAB line TAB col TAB file TAB message`. */
function diagnostic(text) {
  const [severity, line, col, file, message] = text.split('\t');
  return { severity, line: +line, col: +col, file, message };
}

// TRLC-LINKS: REQ-TC-1576
/** Why instance `x` trapped: a panic's text, or the engine's error (its stack ran out). */
function trapped(x, error) {
  try {
    return dec.decode(block(x.memory, x.sharc_panic() >>> 0)) || String(error);
  } catch {
    return String(error);
  }
}

export class Toolchain {
  #module;
  #x = null;

  // TRLC-LINKS: REQ-TC-1574
  constructor(module) {
    this.#module = module;
  }

  // TRLC-LINKS: REQ-TC-1574
  static async load(source) {
    let s = await source;
    if (s instanceof WebAssembly.Module) return new Toolchain(s);
    if (typeof Response !== 'undefined' && s instanceof Response) {
      if (!s.ok) throw new Error(`the compiler did not load: HTTP ${s.status}`);
      s = await s.arrayBuffer();
    }
    return new Toolchain(await WebAssembly.compile(s));
  }

  // TRLC-LINKS: REQ-TC-1574
  /** Linear memory in use, in bytes (it only grows; `reset()` gives it back). */
  get memory() {
    return this.#x ? this.#x.memory.buffer.byteLength : 0;
  }

  // TRLC-LINKS: REQ-TC-1576
  /** Drops the instance; the next call starts a new one. */
  reset() {
    this.#x = null;
  }

  // TRLC-LINKS: REQ-TC-1574
  /** The answer message to a request message. */
  #answer(request) {
    const x = (this.#x ??= new WebAssembly.Instance(this.#module, {}).exports);
    const at = x.sharc_alloc(request.length) >>> 0;
    new Uint8Array(x.memory.buffer).set(request, at);
    try {
      const answer = x.sharc_call(at, request.length) >>> 0;
      const message = block(x.memory, answer);
      x.sharc_free(answer, message.length + 4);
      return message;
    } catch (e) {
      this.reset(); // the instance does not answer any more
      throw new Error(`internal error in the compiler: ${trapped(x, e)}`);
    }
  }

  // TRLC-LINKS: REQ-TC-1574
  #call(...fields) {
    try {
      const [ok, said, ...out] = decode(this.#answer(encode(fields.map(bytes))));
      const lines = dec.decode(said).split('\n').filter(Boolean);
      return { ok: dec.decode(ok) === '1', diagnostics: lines.map(diagnostic), out };
    } catch ({ message }) {
      return { ok: false, diagnostics: [{ severity: 'error', line: 0, col: 0, file: '', message }], out: [] };
    }
  }

  // TRLC-LINKS: REQ-TC-055, REQ-TC-1574
  /** The module and header of what Faust printed (`via`: 'sir' or 'c'), after the licence gate. */
  faust({ dsp, name, via = 'sir', raw }) {
    const { ok, diagnostics, out } = this.#call('faust', dsp, name, via, raw);
    if (!ok) return { ok, diagnostics };
    const [header, source, ext] = out.map((b) => dec.decode(b));
    return { ok, diagnostics, header, source, ext };
  }

  // TRLC-LINKS: REQ-TC-1574
  /** `sharc-cc -c`: `files` is {path: text} for `#include`. */
  compile({ path, text, options = [], files = {} }) {
    const r = this.#call('compile', path, text, options.join('\n'), ...Object.entries(files).flat());
    return r.ok ? { ok: true, diagnostics: r.diagnostics, object: r.out[0] } : { ok: false, diagnostics: r.diagnostics };
  }

  // TRLC-LINKS: REQ-TC-1574
  /** `sharc-cc -o x.elf` of objects [{name, bytes}]; `files` may hold the `-T` description. */
  link({ objects, options = [], files = {} }) {
    const objs = objects.flatMap((o) => [o.name, o.bytes]);
    const r = this.#call('link', options.join('\n'), String(objects.length), ...objs, ...Object.entries(files).flat());
    if (!r.ok) return { ok: false, diagnostics: r.diagnostics };
    return { ok: true, diagnostics: r.diagnostics, elf: r.out[0], map: dec.decode(r.out[1]) };
  }

  // TRLC-LINKS: REQ-TC-1574
  /** `sharc-wcet`: `cycles` is null when there is no bound; `text` is the report. */
  wcet({ elf, entry, annotations = '' }) {
    const r = this.#call('wcet', elf, entry, annotations);
    if (!r.ok) return { ok: false, diagnostics: r.diagnostics };
    const c = dec.decode(r.out[0]);
    return { ok: true, diagnostics: r.diagnostics, cycles: c === '' ? null : +c, text: dec.decode(r.out[1]) };
  }
}
