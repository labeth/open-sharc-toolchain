#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""The tests of sharc-cxx: `check.py` runs all, `check.py -k 2137x -v` some (unittest's options).

The cases run on this computer and, for every processor and level, on the simulator. Both must
put the same values. HOST_CXX names the compiler of this computer, SHARC_DBG the simulator.
"""
import itertools
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TESTS = Path(__file__).resolve().parent
TOOL = TESTS.parent
ROOT = TOOL.parents[1]
CXX = TOOL / 'sharc-cxx'
DEBUGGER = os.environ.get('SHARC_DBG', ROOT.parent / 'open-sharc-sim/target/release/sharc-dbg')
HOST_CXX = os.environ.get('HOST_CXX', 'c++')
PROCESSORS = ('adsp-2146x', 'adsp-2137x', 'adsp-21489', 'adsp-2156x')
LEVELS = ('-O0', '-O2', '-Os')
# The cases that fit into one image. The ADSP-2137x has room for one case, without -O0, and for
# the largest case only at -Os.
IMAGES = (('floats', 'integers', 'memory'), ('library', 'loops', 'objects', 'text'), ('planes', 'spectrum', 'streams'), ('scatter',))
SMALL = 'adsp-2137x'


def run(*command, **options):
    """The output of a command that must succeed."""
    done = subprocess.run(command, check=False, capture_output=True, text=True, **options)
    if done.returncode:
        raise AssertionError(f'{" ".join(map(str, command))}\n{done.stdout}{done.stderr}')
    return done.stdout


def sources(names):
    """The C++ files of these cases."""
    return [TESTS / 'cases' / f'{name}.cpp' for name in (*names, 'main')]


def native(directory, names):
    """What these cases put on this computer, as (name of the case, value)."""
    record, program = directory / 'native.o', directory / 'native'
    run(HOST_CXX, '-x', 'c', '-c', TESTS / 'cases/record.c', '-o', record)
    run(HOST_CXX, '-std=c++17', '-O1', '-w', '-fno-strict-aliasing', '-ffp-contract=off',
        '-I', TESTS / 'native', *sources(names), record, '-o', program)
    text = subprocess.run([program], check=False, capture_output=True, text=True).stdout
    return [(name, int(value)) for name, value in (line.rsplit(' ', 1) for line in text.splitlines())]


def simulate(processor, program, count=0):
    """Runs a program to its end. Returns its exit status and `count` words of `_results`."""
    commands = 'c 2000000000\nregs\n'
    if count:
        symbols = program.with_suffix('.map').read_text()
        address = re.search(r'(0x\w+) \w \S+ +_results\b', symbols)[1]
        commands += f'x {address} {count}\n'
    log = run(DEBUGGER, f'-mcpu={processor}', program, input=commands + 'q\n')
    status = re.search(r'\bR0 +0x\w+ +fix (-?\d+)', log)
    if 'Idle at' not in log or not status:
        raise AssertionError(log[:300])
    values = [int(x) & 0xffffffff for x in re.findall(r'\(fix (-?\d+),', log)]
    return int(status[1]), values[-count:] if count else []


class Case(unittest.TestCase):
    """A test with a directory of its own."""

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)

    def source(self, text, name='unit.cpp'):
        """A file with this text."""
        path = self.directory / name
        path.write_text(text)
        return path

    def returns(self, status, *args, processor='adsp-2146x'):
        """Builds a program and compares what main() returns."""
        program = self.directory / 'program.elf'
        run(CXX, f'-mcpu={processor}', *args, '-o', program)
        self.assertEqual(simulate(processor, program)[0], status)


class Values(Case):
    """The simulator puts what this computer puts. add_builds() adds one test for each image."""

    def compare(self, processor, names, *args):
        """Links the cases from `args` and compares every value."""
        expected = native(self.directory, names)
        program = self.directory / 'cases.elf'
        record = [TESTS / 'cases/record.c'] if 'memory' in names else []
        run(CXX, f'-mcpu={processor}', f'-DRESULTS={len(expected)}', *args, *record, '-Map', program.with_suffix('.map'), '-o', program)
        status, values = simulate(processor, program, len(expected))
        self.assertEqual(status, 73)
        wrong = [f'{name}: value {n} is {value}, not {right}'
                 for n, ((name, right), value) in enumerate(zip(expected, values, strict=True)) if value != right]
        self.assertFalse(wrong, '\n'.join(wrong[:20]))

    # TRLC-LINKS: REQ-TC-1641
    def test_separate_objects(self):
        """One object per C++ file, linked by a later command."""
        objects = []
        for path in sources(IMAGES[0]):
            objects.append(self.directory / f'{path.stem}.o')
            run(CXX, '-O2', '-DRESULTS=8192', '-c', '-emit-llvm', path, '-o', objects[-1])
        self.compare('adsp-2146x', IMAGES[0], '-O2', *objects)

    # TRLC-LINKS: REQ-TC-1641
    def test_strict_aliasing(self):
        """Programs that keep to the type rule compute the same with it."""
        for processor in PROCESSORS:
            for names in (('loops',), ('objects',)):
                with self.subTest(processor=processor, names=names):
                    self.compare(processor, names, '-Os', '-fstrict-aliasing', *sources(names))

    # TRLC-LINKS: REQ-TC-1641
    def test_whole_program(self):
        """Nothing is called from outside but main()."""
        self.compare('adsp-21489', ('objects',), '-O2', '-fwhole-program', *sources(('objects',)))


def add_build(processor, level, names):
    """One image as a test of Values."""
    def test(self):
        self.compare(processor, names, level, *sources(names))
    name = f'test_{processor}_{level}_{"_".join(names)}'.replace('-', '')
    setattr(Values, name, test)


def add_builds():
    """Every image for every processor and level."""
    large = [processor for processor in PROCESSORS if processor != SMALL]
    for build in itertools.product(large, LEVELS, IMAGES):
        add_build(*build)
    for level, name in itertools.product(('-O2', '-Os'), itertools.chain(*IMAGES)):
        if (level, name) != ('-O2', 'scatter'):  # too large
            add_build(SMALL, level, (name,))


class Boundary(Case):
    """C, assembly and interrupts beside C++."""

    # TRLC-LINKS: REQ-TC-1641
    def test_main_in_c(self):
        """C calls C++, which brings its own allocator."""
        sources = [TESTS / name for name in ('caller.c', 'lifetime.cpp', 'arena.c')]
        for processor in PROCESSORS:
            with self.subTest(processor=processor):
                self.returns(73, *sources, processor=processor)

    # TRLC-LINKS: REQ-TC-1641
    def test_constructors_from_c(self):
        """With main() in C the program says when the static objects are made, in a function of any name."""
        unit = self.source('''#include <sharc_cxx.h>
            extern "C" int seed();
            struct Value { int x; Value(int v) : x(v) {} } value(seed());
            extern "C" void start() { sharc_run_constructors(); }
            extern "C" int get() { return value.x; }''')
        main = self.source('''int get(void); void start(void); int seed(void) { return 40; }
            int main(void) { int before = get(); start(); return get() + (before == 0); }''', 'main.c')
        self.returns(41, unit, main)

    # TRLC-LINKS: REQ-TC-1641
    def test_plain_objects(self):
        """Two plain objects may use the same templates and inline functions."""
        shared = 'template <class T> struct Of { virtual T get() { return 20; } }; inline int one() { return 1; }\n'
        a = self.source(shared + 'int b(); int main() { Of<int> x; return x.get() + b() + one(); }', 'a.cpp')
        b = self.source(shared + 'int b() { Of<int> x; Of<int> *volatile p = &x; return p->get() + one(); }', 'b.cpp')
        objects = [self.directory / 'a.o', self.directory / 'b.o']
        for source, target in zip((a, b), objects, strict=True):
            run(CXX, '-O2', '-c', source, '-o', target)
        program = self.directory / 'program.elf'
        run(ROOT / 'target/release/sharc-cc', *objects, '-o', program)
        self.assertEqual(simulate('adsp-2146x', program)[0], 42)

    # TRLC-LINKS: REQ-TC-1641
    def test_interrupt(self):
        """The pragmas of a handler: its section and its return."""
        unit = self.source('''extern "C" {
            #pragma section("seg_int_code")
            #pragma interrupt_complete
            void handler() { asm("nop;"); __builtin_nop(); }
            }''')
        text = run(CXX, '-Os', '-S', unit, '-o', '/dev/stdout')
        self.assertIn('seg_int_code', text)
        self.assertIn('RTI', text)
        self.assertEqual(text.count('nop;'), 2)

    # TRLC-LINKS: REQ-TC-1641
    def test_sections(self):
        """Objects lie where the source says."""
        unit = self.source('''float pm taps[4] = {1, 2, 3, 4};
            volatile int port __attribute__((section(".data3")));
            __attribute__((noinline)) float sum(const float pm *p) { return p[0] + p[3]; }
            __attribute__((section(".text.fast"), noinline)) int fast() { return port; }
            int main() { int pm = 2; return int(sum(taps)) + fast() + pm*pm; }''')
        self.returns(9, '-O2', unit, '-Map', self.directory / 'map', processor='adsp-2137x')
        layout = (self.directory / 'map').read_text()
        for section, name in (('.data3', '_port'), ('.pmdata', '_taps'), ('.text.fast', '__Z4fastv')):
            self.assertRegex(layout, rf' g {re.escape(section)} +{name}\b')

    # TRLC-LINKS: REQ-TC-1641
    def test_fixed_address(self):
        """A pointer to a register or a block of memory is a constant."""
        unit = self.source('''#include <stdint.h>
            static volatile int *const port = (volatile int *)%s;
            constexpr uintptr_t base = %s;
            int main() {
                port[1] = 30;
                *reinterpret_cast<volatile int *>(base + 2) = 5;
                return port[1] + port[2] + int((uintptr_t)(port + 1) - base);
            }''' % (('0xb9000',) * 2))
        self.returns(36, '-O2', unit, processor='adsp-2137x')
        text = run(CXX, '--emit-c', self.source('int *const p = (int *)0xb8001; int *get() { return p; }'))
        self.assertIn('return 753665u;', text)

    # TRLC-LINKS: REQ-TC-1641
    def test_cycles(self):
        """The cycle counter runs."""
        unit = self.source('''#include <sharc_cxx.h>
            int main() { unsigned t = sharc_cycles(); asm volatile("nop; nop; nop;"); t = sharc_cycles() - t; return t > 2 && t < 20; }''')
        for processor in PROCESSORS:
            with self.subTest(processor=processor):
                self.returns(1, '-O2', unit, processor=processor)


class Driver(Case):
    """The command line."""

    # TRLC-LINKS: REQ-TC-1641
    def test_modes(self):
        """The pragmas for speed and size hold for one definition."""
        unit = self.source('''struct FX { int process(); };
            #pragma optimize_for_space
            extern "C" int reset();
            extern "C" int init() { return 1; }
            #pragma optimize_as_cmd_line
            extern "C" int reset() { return 3; }
            #pragma optimize_for_speed
            int FX::process() { return 4; }''')
        other = self.source('extern "C" int other() { return 5; }', 'other.cpp')
        mode, seen = 'as_cmd_line', {}
        for line in run(CXX, '-Os', '--emit-c', unit, other).splitlines():
            if line.startswith('#pragma optimize_'):
                mode = line.removeprefix('#pragma optimize_')
            elif match := re.search(r'(init|reset|processEv|other)\(.*\)\{$', line):
                seen[match[1]] = mode
        self.assertEqual(seen, {'init': 'for_space', 'reset': 'as_cmd_line',
                                'processEv': 'for_speed', 'other': 'as_cmd_line'})

    # TRLC-LINKS: REQ-TC-1641
    def test_macros(self):
        """Each processor has its own macro, and nothing says i386."""
        names = {'adsp-2146x': '__ADSP21469__', 'adsp-2137x': '__ADSP2137x__',
                 'adsp-21489': '__ADSP21489__', 'adsp-2156x': '__SHARC_PLUS__'}
        for processor, name in names.items():
            others = ' || '.join(f'defined({n})' for n in names.values() if n != name)
            unit = self.source(f'''#if !defined({name}) || {others} || defined(__i386__) || !defined(__SHARC__)
                #error wrong macros
                #endif
                static_assert(__CHAR_BIT__ == 32 && __SIZEOF_POINTER__ == sizeof(void *));''')
            run(CXX, f'-mcpu={processor}', '-c', unit, '-o', self.directory / 'unit.o')

    # TRLC-LINKS: REQ-TC-1641
    def test_types_tell_objects_apart(self):
        """A float is no int, but a char may be part of everything."""
        known = {}
        for other in ('float', 'char'):
            unit = self.source(f'int f({other} *a, int *b) {{ *b = 77; *a = 2; return *b; }}')
            for option in ('-fstrict-aliasing', '-fno-strict-aliasing'):
                known[other, option] = 'return 77u;' in run(CXX, '-Os', option, '--emit-c', unit)
        self.assertEqual([key for key, value in known.items() if value], [('float', '-fstrict-aliasing')])

    # TRLC-LINKS: REQ-TC-1641
    def test_dependencies(self):
        """-MMD writes a rule for the object that the user named."""
        self.source('#pragma once\n', 'part.h')
        unit = self.source('#include "part.h"\n')
        target = self.directory / 'unit.o'
        for mode in ((), ('-emit-llvm',)):
            with self.subTest(mode=mode):
                run(CXX, '-MMD', '-c', *mode, unit, '-o', target)
                rule = (self.directory / 'unit.d').read_text()
                self.assertTrue(rule.startswith(f'{target}:') and 'part.h' in rule, rule)


class Refusals(Case):
    """What has no lowering ends with a message, never with a program."""

    UNSUPPORTED = (
        ('int f(int x) { throw x; }', 'exceptions'),
        ('struct A { virtual ~A(); }; struct B : A {}; B *f(A *a) { return dynamic_cast<B *>(a); }', 'rtti'),
        ('struct A { int x; }; struct B : virtual A { int y; }; int f(B &b) { return b.x; }', 'virtual base'),
        ('struct A { int f(); }; int (A::*p)() = &A::f;', 'member functions'),
        ('thread_local int x; int f() { return x; }', 'thread-local'),
        ('asm("nop;");', 'asm outside a function'),
        ('int f(int n, ...) { return n; }', 'variable arguments'),
        ('wchar_t x;', 'wchar_t'),
        ('int x = L\'a\';', "L'a'"),
        ('int x = \'ab\';', "'ab'"),
        ('const char *x = u8"a";', 'string with a prefix'),
        ('int a[2]; int f(int i) { return sizeof a[i]++; }', 'parentheses'),
        ('struct alignas(8) A { int x; }; A *f() { return new A; }', 'over-aligned'),
        ('struct A { int x; A(); }; A a;', 'sharc_run_constructors'),
        ('_Atomic(int) x; int f() { return ++x; }', 'atomic'),
        ('int g(int *); int f(int n) { int a[n]; return g(a); }', 'not constant'),
        ('int f(int a) { int b, c; asm("x %2" : "=r"(b), "=r"(c) : "r"(a)); return b + c; }', 'asm takes'),
        ('#include <vector>\n', "'vector' file not found"),
        ('int f() { return undeclared; }', 'unit.cpp:1:'),
    )

    def refused(self, *args):
        """The message of a command that must fail."""
        done = subprocess.run([CXX, *args], check=False, capture_output=True, text=True)
        self.assertNotEqual(done.returncode, 0, args)
        self.assertNotIn('Traceback', done.stderr)
        return done.stderr

    # TRLC-LINKS: REQ-TC-1641
    def test_source(self):
        """Each construct that is not supported, by name."""
        for text, message in self.UNSUPPORTED:
            with self.subTest(text=text):
                self.assertIn(message, self.refused('-O2', '-c', self.source(text), '-o', self.directory / 'x.o'))

    # TRLC-LINKS: REQ-TC-1641
    def test_command_line(self):
        """Mistakes of the command line."""
        unit = self.source('int f() { return 1; }')
        self.assertIn('unknown processor', self.refused('-mcpu=adsp-9999', '-c', unit))
        self.assertIn('32 bits', self.refused('-fdouble64', '-c', unit))
        self.assertIn('usage', self.refused())
        self.assertIn('-o', self.refused(unit))


if __name__ == '__main__':
    add_builds()
    sys.exit(unittest.main())
