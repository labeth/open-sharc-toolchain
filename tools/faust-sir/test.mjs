// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-FAUST-SIR
// The Faust in WebAssembly against the native one, as build-wasm.sh runs it on every build:
//
//   FAUST_PROGRAMS=OUT/faust-2.79.3/examples node --test tools/faust-sir/test.mjs
//
// Environment: FAUST_WASM (the module's directory), FAUST_SIR (the native faust-sir, built by
// GCC), FAUST_PROGRAMS (directories with programs to compare beside crates/sharc-bench/faust, with
// ':' between them; a sound library belongs here, whose programs import from a directory lib beside
// theirs). Emscripten is clang, which evaluates a call's arguments in the other order than GCC,
// so a place in Faust whose output depends on that order shows as a difference here
// (patches/0004-argument-order.patch).
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { copyFileSync, existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, dirname, join, relative, resolve } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';

const ROOT = fileURLToPath(new URL('../..', import.meta.url));
const {
  FAUST_WASM = join(ROOT, 'target/faust-wasm/dist'),
  FAUST_SIR = join(ROOT, 'target/faust-sir/bin/faust-sir'),
  FAUST_PROGRAMS = '',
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
/**
 * The Faust files a program may import, by name: those beside it and those of a directory lib beside
 * its own. Both Fausts get these alone.
 */
function besides(path, dir) {
  const places = [join(dirname(path), '../lib'), dirname(path)].filter((d) => existsSync(d));
  const files = places.flatMap((d) => readdirSync(d)
    .filter((f) => /^[\w.-]+\.(dsp|lib)$/.test(f)).map((f) => [f, join(d, f)]));
  files.forEach(([f, from]) => copyFileSync(from, join(dir, f)));
  return Object.fromEntries(files.map(([f, from]) => [f, readFileSync(from, 'utf8')]));
}

// TRLC-LINKS: REQ-TC-1579
function sameFaustAsNative(path) {
  const dir = mkdtempSync(join(work, 'program-'));
  const files = besides(path, dir);
  const file = basename(path);
  const program = { source: readFileSync(path, 'utf8'), name: 'mydsp', file, files };
  for (const lang of ['sir', 'c']) compareFaust({ ...program, lang }, dir);
}
for (const root of [join(ROOT, 'crates/sharc-bench/faust'), ...FAUST_PROGRAMS.split(':').filter(Boolean)]) {
  const found = programs(root);
  assert.notEqual(found.length, 0, `no program in ${root}`);
  for (const path of found) {
    test(`sameFaustAsNative ${relative(root, path)}`, () => sameFaustAsNative(path));
  }
}

// Two feedback loops whose values depend on each other, one of them the time of a delay before the
// other: the smallest program found whose C differed while mapselfRec (transform/treeTransform.cpp)
// left the order of its two calls open. None of Faust's examples shows that one.
const TWO_LOOPS = `n = hslider("n", 9, 0, 99, 1);
move = step ~ (_, _) with {
  step(t, g) = select2(g <= 0.0, t, n), max(0.0, min(1.0, g + select2(abs(t - n) > 0.5, 0.01, -0.01)));
};
read(x) = move, x : \\(t, g, v).((v @ int(max(0, min(99, t)))) * g);
loop = (\\(a, b, x, y).(x + 0.4 * b, y - 0.3 * a) : @(50), @(70)) ~ (_, _);
process = read, read <: loop, (+ : abs : + ~ *(0.9));`;

// TRLC-LINKS: REQ-TC-1579
/** `compareFaust` of a program that is not in a file. */
function compareSource(program) {
  const dir = mkdtempSync(join(work, 'program-'));
  const file = `${program.name}.dsp`;
  writeFileSync(join(dir, file), program.source);
  return compareFaust({ ...program, file }, dir);
}

// TRLC-LINKS: REQ-TC-1579
function sameFaustLoops() {
  for (const lang of ['sir', 'c']) compareSource({ source: TWO_LOOPS, name: 'loops', lang });
}
test(sameFaustLoops);

// TRLC-LINKS: REQ-TC-1579
function sameFaustOptions() {
  const program = { source: 'process = @(20);', name: 'late', lang: 'c' };
  const copied = compareSource({ ...program, args: ['-mcd', '32'] });
  assert.notEqual(copied, compareSource({ ...program, args: ['-mcd', '4'] }), 'the option is used');
}
test(sameFaustOptions);
