// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-EMBED
// Tests of the toolchain and Faust in WebAssembly (docs/wasm.md):
//
//   node --test tools/sharc-wasm/test.mjs
//
// Environment: FAUST_WASM, SHARC_WASM (output directories of the two build scripts), SHARC_BIN
// (the native sharc-cc and sharc-wcet), FAUST_SIR (the native faust-sir), PROGRAMS (.dsp files
// separated by spaces; default every one of crates/sharc-bench/faust). For every program
// Faust's output, the object, the linked image and the WCET report made in WebAssembly must be
// the bytes of the native tools; the measurements are printed as test diagnostics.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { basename, join, resolve } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';

const ROOT = fileURLToPath(new URL('../..', import.meta.url));
const {
  FAUST_WASM = join(ROOT, 'target/faust-wasm/dist'),
  SHARC_WASM = join(ROOT, 'target/sharc-wasm'),
  SHARC_BIN = join(ROOT, 'target/release'),
  FAUST_SIR = join(ROOT, 'target/faust-sir/bin/faust-sir'),
  PROGRAMS = '',
} = process.env;
const OPTIONS = ['-O2', '-ffast-math', '-fwcet-safe'];
const BLOCK = 32;

// TRLC-LINKS: REQ-TC-1574, REQ-TC-1575
const load = (dir, file) => import(pathToFileURL(resolve(dir, file)));
const { Faust } = await load(FAUST_WASM, 'faust.mjs');
const { Toolchain } = await load(SHARC_WASM, 'sharc.mjs');
const faust = await Faust.load();
const sharcModule = await WebAssembly.compile(readFileSync(join(SHARC_WASM, 'sharc.wasm')));
const work = mkdtempSync(join(tmpdir(), 'sharc-wasm-'));
after(() => rmSync(work, { recursive: true }));

const GAIN = 'process = *(hslider("gain", 0.5, 0, 1, 0.01));';

// TRLC-LINKS: REQ-TC-1574, REQ-TC-1575
/** The result `r` of a call that must succeed. */
function done(r) {
  assert.ok(r.ok, JSON.stringify(r.diagnostics));
  return r;
}

// TRLC-LINKS: REQ-TC-1574
/** The output of a native tool run in the work directory. */
function native(tool, args) {
  const r = spawnSync(resolve(SHARC_BIN, tool), args, { cwd: work, encoding: 'utf8' });
  assert.equal(r.status, 0, `${tool} ${args.join(' ')}: ${r.error ?? r.stderr}`);
  return r.stdout;
}

// TRLC-LINKS: REQ-TC-1574
/** Fails unless `bytes` are those of `file`, which a native tool wrote. */
function sameAsFile(bytes, file) {
  assert.ok(Buffer.from(bytes).equals(readFileSync(join(work, file))), `${file} differs`);
}

// TRLC-LINKS: REQ-TC-1574
/** The values of `f()` and its time in milliseconds. */
function timed(f) {
  const start = performance.now();
  return [f(), Math.round(performance.now() - start)];
}

// TRLC-LINKS: REQ-TC-1574
/** The initialiser of `n` channel pointers into the array `what`. */
const channels = (what, n) => Array.from({ length: n }, (_, k) => `${what} + ${BLOCK * k}`).join(', ');

// TRLC-LINKS: REQ-TC-1574
/** A C program that computes one block of `name`, whose Faust description is `json`. */
function harness(name, json) {
  const { inputs, outputs } = JSON.parse(json);
  const [i, o] = [Math.max(inputs, 1), Math.max(outputs, 1)];
  return `#include "${name}.h"
static float in[${BLOCK * i}], out[${BLOCK * o}];
static float *ins[] = {${channels('in', i)}}, *outs[] = {${channels('out', o)}};
static ${name} __attribute__((section(".ext2"))) dsp;
void block(void) { compute${name}(&dsp, ${BLOCK}, ins, outs); }
int main(void) { init${name}(&dsp, 48000); block(); return 0; }
`;
}

// TRLC-LINKS: REQ-TC-1574
/** Everything the page makes of one Faust program, with its times. */
function inWebAssembly(tc, { name, file, source }) {
  const [f, faustMs] = timed(() => done(faust.translate({ source, name, file })));
  const module = done(tc.faust({ dsp: file, name, via: 'sir', raw: f.text }));
  const [sound, compileMs] = timed(() => done(tc.compile({ path: `${name}.sir`, text: module.source, options: OPTIONS })));
  const program = harness(name, f.json);
  const files = { [`${name}.h`]: module.header };
  const main = done(tc.compile({ path: 'main.c', text: program, files, options: OPTIONS }));
  const objects = [{ name: `${name}.o`, bytes: sound.object }, { name: 'main.o', bytes: main.object }];
  const [{ elf }, linkMs] = timed(() => done(tc.link({ objects })));
  const [bound, wcetMs] = timed(() => done(tc.wcet({ elf, entry: '_block' })));
  const ms = { faust: faustMs, compile: compileMs, link: linkMs, wcet: wcetMs };
  return { module, program, sound: sound.object, main: main.object, elf, bound, ms };
}

// TRLC-LINKS: REQ-TC-1574
/** Builds the same sources with the native tools and compares; the native compile time. */
function compareWithNative(name, made) {
  writeFileSync(join(work, `${name}.sir`), made.module.source);
  writeFileSync(join(work, `${name}.h`), made.module.header);
  writeFileSync(join(work, 'main.c'), made.program);
  const [, ms] = timed(() => native('sharc-cc', ['-c', ...OPTIONS, `${name}.sir`, '-o', `${name}.o`]));
  native('sharc-cc', ['-c', ...OPTIONS, 'main.c', '-o', 'main.o']);
  native('sharc-cc', [`${name}.o`, 'main.o', '-o', 'image.elf']);
  sameAsFile(made.sound, `${name}.o`);
  sameAsFile(made.main, 'main.o');
  sameAsFile(made.elf, 'image.elf');
  assert.equal(made.bound.text, native('sharc-wcet', ['image.elf', '--entry', '_block']));
  return ms;
}

const bench = join(ROOT, 'crates/sharc-bench/faust');
// TRLC-LINKS: REQ-TC-1574
const all = () => readdirSync(bench).filter((f) => f.endsWith('.dsp')).map((f) => join(bench, f));
const programs = PROGRAMS ? PROGRAMS.split(' ') : all();

const usedToolchain = new Toolchain(sharcModule);

// TRLC-LINKS: REQ-TC-1574, REQ-TC-1580
/** One instance makes every program, as a page does: what it made before may not show, nor an error. */
function sameAsNative(path, t) {
  const file = basename(path);
  const name = file.replace(/\.dsp$/, '');
  const wrong = { path: 'wrong.c', text: 'int f(void) { return x; }', options: OPTIONS };
  assert.equal(usedToolchain.compile(wrong).ok, false);
  const made = inWebAssembly(usedToolchain, { name, file, source: readFileSync(path, 'utf8') });
  const nativeMs = compareWithNative(name, made);
  const { sound, bound, ms } = made;
  const { memory } = usedToolchain;
  t.diagnostic(JSON.stringify({ name, object: sound.length, cycles: bound.cycles, ms, nativeMs, memory }));
}
for (const path of programs) test(`sameAsNative ${basename(path)}`, (t) => sameAsNative(path, t));

// TRLC-LINKS: REQ-TC-1579
/** The lines of a Faust output that do not quote the command line, which names the page's paths. */
const translation = (text) => text.split('\n').filter((l) => !l.includes('-single')).join('\n');

// TRLC-LINKS: REQ-TC-1579
/** Compares the output of the page's Faust with the native one's, for one program; the page's text. */
function compareFaust({ source, name, file = `${name}.dsp`, lang, args = [] }) {
  const page = done(faust.translate({ source, name, file, lang, args })).text;
  writeFileSync(join(work, file), source);
  native(FAUST_SIR, ['-lang', lang, '-single', '-cn', name, ...args, file, '-o', 'faust.out']);
  const text = readFileSync(join(work, 'faust.out'), 'utf8');
  assert.equal(translation(page), translation(text), `-lang ${lang} ${args}`);
  return translation(page);
}

// TRLC-LINKS: REQ-TC-1579
function sameFaustAsNative(path) {
  const file = basename(path);
  const program = { source: readFileSync(path, 'utf8'), name: file.replace(/\.dsp$/, ''), file };
  compareFaust({ ...program, lang: 'sir' });
  compareFaust({ ...program, lang: 'c' });
}
for (const path of programs) test(`sameFaustAsNative ${basename(path)}`, () => sameFaustAsNative(path));

// TRLC-LINKS: REQ-TC-1579
function sameFaustOptions() {
  const program = { source: 'process = @(20);', name: 'late', lang: 'c' };
  const copied = compareFaust({ ...program, args: ['-mcd', '32'] });
  assert.notEqual(copied, compareFaust({ ...program, args: ['-mcd', '4'] }), 'the option is used');
}
test(sameFaustOptions);

// TRLC-LINKS: REQ-TC-1580
/** The SIR and the C text one Faust instance makes of a program. */
function outputs(instance, path) {
  const program = { source: readFileSync(path, 'utf8'), name: 'again', file: basename(path) };
  return ['sir', 'c'].map((lang) => done(instance.translate({ ...program, lang })).text);
}

// TRLC-LINKS: REQ-TC-1580
/** What an instance made of a program may not depend on what it translated before, nor on an error. */
async function sameFaustAfterOthers() {
  const used = await Faust.load();
  for (const path of programs) {
    const first = outputs(await Faust.load(), path);
    assert.deepEqual(outputs(used, path), first, `${path} after other programs`);
    assert.equal(used.translate({ source: 'process = +(;', name: 'wrong' }).ok, false);
    assert.deepEqual(outputs(used, path), first, `${path} after itself and an error`);
  }
}
test(sameFaustAfterOthers);

// TRLC-LINKS: REQ-TC-1574
function linkOptionsAndFiles() {
  const tc = new Toolchain(sharcModule);
  const { object } = done(tc.compile({ path: 'a.c', text: 'int main(void) { return 0; }', options: OPTIONS }));
  const objects = [{ name: 'a.o', bytes: object }];
  const bare = tc.link({ objects, options: ['-T', 'none.ld'] });
  assert.match(bare.diagnostics[0].message, /none\.ld: not found/);
  const wrong = tc.link({ objects, options: ['-T', 'my.ld'], files: { 'my.ld': 'no such command' } });
  assert.equal(wrong.ok, false, 'the memory description is read');
  assert.doesNotMatch(wrong.diagnostics[0].message, /not found/);
}
test(linkOptionsAndFiles);

// TRLC-LINKS: REQ-TC-1574
function wcetAnnotations() {
  const tc = new Toolchain(sharcModule);
  const text = 'int n; void wait(void) { while (n) n = n >> 1; } int main(void) { wait(); return 0; }';
  const { object } = done(tc.compile({ path: 'a.c', text, options: OPTIONS }));
  const { elf } = done(tc.link({ objects: [{ name: 'a.o', bytes: object }] }));
  const annotations = 'loop _wait#1 = 40';
  assert.equal(done(tc.wcet({ elf, entry: '_wait' })).cycles, null, 'an open loop has no bound');
  assert.ok(done(tc.wcet({ elf, entry: '_wait', annotations })).cycles > 0);
}
test(wcetAnnotations);

// TRLC-LINKS: REQ-TC-1574
function compilerErrorsHaveAPlace() {
  const tc = new Toolchain(sharcModule);
  const r = tc.compile({ path: 'a.c', text: 'int f(void) {\n  return x;\n}\n', options: OPTIONS });
  const expected = { severity: 'error', line: 2, col: 10, file: 'a.c', message: "'x' undeclared" };
  assert.deepEqual(r, { ok: false, diagnostics: [expected] });
}
test(compilerErrorsHaveAPlace);

// TRLC-LINKS: REQ-TC-1573
function refusesASearch() {
  const tc = new Toolchain(sharcModule);
  for (const options of [[], ['-O2'], ['-O2', '-ffast-math']]) {
    const r = tc.compile({ path: 'a.c', text: 'int x;', options });
    assert.equal(r.ok, false);
    assert.equal(r.object, undefined);
    assert.match(r.diagnostics[0].message, /needs -fwcet-safe or -Os/);
  }
  done(tc.compile({ path: 'a.c', text: 'int x;', options: ['-Os'] }));
}
test(refusesASearch);

// TRLC-LINKS: REQ-TC-1576
function survivesATrap() {
  const tc = new Toolchain(sharcModule);
  const tooLarge = { path: 'a.c', text: 'int a[2000000000] = {1};', options: OPTIONS };
  const r = tc.compile(tooLarge);
  assert.equal(r.ok, false);
  assert.match(r.diagnostics[0].message, /^internal error in the compiler: .*capacity overflow/s);
  done(tc.compile({ path: 'a.c', text: 'int x;', options: OPTIONS }));
}
test(survivesATrap);

// TRLC-LINKS: REQ-TC-1575
async function faustOutputs() {
  const sir = done(faust.translate({ source: GAIN, name: 'gain', lang: 'sir' }));
  assert.match(sir.text, /computegain/);
  assert.equal(JSON.parse(sir.json).ui[0].items[0].label, 'gain');
  const c = done(faust.translate({ source: GAIN, name: 'gain', lang: 'c' }));
  assert.match(c.text, /void computegain\(/);
  assert.match(c.text, /#endif\s*$/, 'the text is whole');
  const { bytes, json } = done(faust.webAssembly({ source: GAIN, name: 'gain' }));
  const exports = WebAssembly.Module.exports(await WebAssembly.compile(bytes));
  assert.ok(exports.some((e) => e.name === 'compute'));
  assert.equal(JSON.parse(json).inputs, 1);
}
test(faustOutputs);

const SYNTH = `import("stdfaust.lib");
freq = nentry("freq", 100, 20, 5000, 1);
gate = button("gate");
process = os.lf_saw(freq) * gate;
effect = *(0.25);`;

// TRLC-LINKS: REQ-TC-1575
/** The controls of a program, or of a group in it, in order. */
const controls = (items) => items.flatMap((i) => (i.items ? controls(i.items) : [i]));

// TRLC-LINKS: REQ-TC-1575
/** The peaks of one block of two voices, of which only the first has its gate on. */
async function twoVoices({ bytes, json }) {
  const memory = new WebAssembly.Memory({ initial: 4 });
  const { exports } = (await WebAssembly.instantiate(bytes, { env: { memory, memoryBase: 0, tableBase: 0 } })).instance;
  const { size, ui } = JSON.parse(json);
  const [outs, buffer, voices] = [0x20000, 0x20100, [0, (size + 15) & ~15]];
  const [freq, gate] = ['freq', 'gate'].map((label) => controls(ui).find((c) => c.label === label).index);
  new Uint32Array(memory.buffer)[outs / 4] = buffer;
  return voices.map((dsp, k) => {
    exports.init(dsp, 48000);
    exports.setParamValue(dsp, freq, 1000);
    exports.setParamValue(dsp, gate, k === 0 ? 1 : 0);
    exports.compute(dsp, 256, 0, outs);
    return Math.max(...new Float32Array(memory.buffer, buffer, 256));
  });
}

// TRLC-LINKS: REQ-TC-1575
async function faustPolyphonic() {
  const voice = done(faust.webAssembly({ source: SYNTH, name: 'synth', poly: true }));
  const imports = WebAssembly.Module.imports(await WebAssembly.compile(voice.bytes));
  assert.ok(imports.some((i) => i.kind === 'memory'), 'the voices share the memory of the page');
  const [on, off] = await twoVoices(voice);
  assert.ok(on > 0.9 && on <= 1, `a voice with its gate on: ${on}`);
  assert.equal(off, 0);
  const effect = done(faust.webAssembly({ source: SYNTH, name: 'fx', args: ['-pn', 'effect'] }));
  assert.equal(JSON.parse(effect.json).inputs, 1);
}
test(faustPolyphonic);

// TRLC-LINKS: REQ-TC-1575
/** The metadata of a program's controls. */
const metadata = (json) => controls(JSON.parse(json).ui).map((c) => c.meta);

// TRLC-LINKS: REQ-TC-1575
function faustJsonKeepsQuotes() {
  const source = String.raw`process = *(nentry("mode[style:menu{'Off':0;'On':1}][tooltip:don't \ stop]", 0, 0, 1, 1));`;
  const preview = metadata(done(faust.webAssembly({ source, name: 'menu' })).json);
  assert.deepEqual(preview[0][0], { style: "menu{'Off':0;'On':1}" });
  assert.deepEqual(preview, metadata(done(faust.translate({ source, name: 'menu' })).json));
}
test(faustJsonKeepsQuotes);

// TRLC-LINKS: REQ-TC-1575
function faustFilesBesideTheSource() {
  const source = 'import("mine.lib");\nprocess = half;';
  const files = { 'mine.lib': 'half = *(0.5);' };
  done(faust.translate({ source, name: 'a', files }));
  done(faust.webAssembly({ source, name: 'a', files }));
  const later = faust.translate({ source, name: 'a' });
  assert.equal(later.ok, false, 'the files are gone after their call');
  const outside = faust.translate({ source: GAIN, name: 'a', files: { '../usr/share/faust/maths.lib': '' } });
  assert.match(outside.diagnostics[0].message, /not a plain file name/);
}
test(faustFilesBesideTheSource);

// TRLC-LINKS: REQ-TC-1575
async function faustPatchedLibraries() {
  const patched = await Faust.load();
  patched.patchLibraries((file, text) => (file === 'platform.lib' ? 'SR = 12345.0;' : text));
  const program = { source: 'import("stdfaust.lib");\nprocess = ma.SR;', name: 'rate', lang: 'c' };
  assert.match(done(patched.translate(program)).text, /12345\.0f/);
  assert.doesNotMatch(done(faust.translate(program)).text, /12345/);
}
test(faustPatchedLibraries);

// TRLC-LINKS: REQ-TC-1575
function faustErrors() {
  const r = faust.translate({ source: 'a = 1;\nprocess = nothing;', name: 'bad' });
  assert.equal(r.ok, false);
  const { severity, file, line } = r.diagnostics[0];
  assert.deepEqual({ severity, file, line }, { severity: 'error', file: 'bad.dsp', line: 2 });
  assert.match(r.diagnostics[0].message, /undefined symbol : nothing/);
  done(faust.translate({ source: GAIN, name: 'gain' }));
}
test(faustErrors);
