// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-FAUST-SIR
// The Faust in WebAssembly against the native one, as build-wasm.sh runs it on every build:
//
//   FAUST_EXAMPLES=OUT/faust-2.79.3/examples node --test tools/faust-sir/test.mjs
//
// Environment: FAUST_WASM (the module's directory), FAUST_SIR (the native faust-sir, built by
// GCC), FAUST_EXAMPLES (Faust's own examples; without it only crates/sharc-bench/faust is
// compared). Emscripten is clang, which evaluates a call's arguments in the other order than GCC,
// so a place in Faust whose output depends on that order shows as a difference here
// (patches/0004-argument-order.patch).
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { copyFileSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, dirname, join, relative, resolve } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';

const ROOT = fileURLToPath(new URL('../..', import.meta.url));
const {
  FAUST_WASM = join(ROOT, 'target/faust-wasm/dist'),
  FAUST_SIR = join(ROOT, 'target/faust-sir/bin/faust-sir'),
  FAUST_EXAMPLES = '',
} = process.env;
const { Faust, diagnostics } = await import(pathToFileURL(resolve(FAUST_WASM, 'faust.mjs')));
const faust = await Faust.load();
const work = mkdtempSync(join(tmpdir(), 'faust-sir-'));
after(() => rmSync(work, { recursive: true }));

// TRLC-LINKS: REQ-TC-1579
/** The lines of a Faust output that do not quote the command line, which names the page's paths. */
const translation = (text) => text.split('\n').filter((l) => !l.includes('-single')).join('\n');

/**
 * A program nested too deep for Faust's stack (a fixed 16 MB natively, the engine's own in a page)
 * is refused by both, but where the limit is differs with the compiler: 2dKirchhoffThinPlate.dsp of
 * the examples passes a clang build and ends a GCC build with a segmentation fault.
 */
const TOO_DEEP = 'too deep for the stack';

// TRLC-LINKS: REQ-TC-1579
/** What the native Faust makes of a program whose files are in `dir`: its text, or its error. */
function natively({ name, file, lang, args = [] }, dir) {
  const out = join(work, 'faust.out');
  const line = ['-lang', lang, '-single', '-cn', name, ...args, file, '-o', out];
  const r = spawnSync(resolve(FAUST_SIR), line, { cwd: dir, encoding: 'utf8' });
  assert.equal(r.error, undefined, `${FAUST_SIR} runs`);
  if (r.signal === 'SIGSEGV') return TOO_DEEP;
  return r.status === 0 ? translation(readFileSync(out, 'utf8')) : diagnostics(r.stderr);
}

// TRLC-LINKS: REQ-TC-1579
/** What the page's Faust makes of a program: its text, or its error. */
function inThePage(program) {
  const r = faust.translate(program);
  if (r.ok) return translation(r.text);
  return /call stack size exceeded/.test(r.diagnostics[0].message) ? TOO_DEEP : r.diagnostics;
}

// TRLC-LINKS: REQ-TC-1579
/** Fails unless the page's Faust gives the native one's text, or its error; what both gave. */
function compareFaust(program, dir) {
  const page = inThePage(program);
  assert.deepEqual(page, natively(program, dir), `-lang ${program.lang}`);
  return page;
}

// TRLC-LINKS: REQ-TC-1579
/** The .dsp files of a directory and the directories in it. */
const programs = (dir) => readdirSync(dir, { recursive: true })
  .filter((f) => f.endsWith('.dsp')).sort().map((f) => join(dir, f));

// TRLC-LINKS: REQ-TC-1579
/** The Faust files beside a program, which it may import, by name; both Fausts get these alone. */
function besides(path, dir) {
  const names = readdirSync(dirname(path)).filter((f) => /^[\w.-]+\.(dsp|lib)$/.test(f));
  names.forEach((f) => copyFileSync(join(dirname(path), f), join(dir, f)));
  return Object.fromEntries(names.map((f) => [f, readFileSync(join(dir, f), 'utf8')]));
}

// TRLC-LINKS: REQ-TC-1579
function sameFaustAsNative(path) {
  const dir = mkdtempSync(join(work, 'program-'));
  const files = besides(path, dir);
  const file = basename(path);
  const program = { source: readFileSync(path, 'utf8'), name: 'mydsp', file, files };
  for (const lang of ['sir', 'c']) compareFaust({ ...program, lang }, dir);
}
for (const root of [join(ROOT, 'crates/sharc-bench/faust'), ...(FAUST_EXAMPLES ? [FAUST_EXAMPLES] : [])]) {
  for (const path of programs(root)) {
    test(`sameFaustAsNative ${relative(root, path)}`, () => sameFaustAsNative(path));
  }
}

// TRLC-LINKS: REQ-TC-1579
function sameFaustOptions() {
  const [source, file] = ['process = @(20);', 'late.dsp'];
  const dir = mkdtempSync(join(work, 'program-'));
  writeFileSync(join(dir, file), source);
  const program = { source, name: 'late', file, lang: 'c' };
  const copied = compareFaust({ ...program, args: ['-mcd', '32'] }, dir);
  assert.notEqual(copied, compareFaust({ ...program, args: ['-mcd', '4'] }, dir), 'the option is used');
}
test(sameFaustOptions);
