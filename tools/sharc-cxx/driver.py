# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-CXX
"""The driver of sharc-cxx: C++ through Clang and sharc-lower to the C of sharc-cc."""
import os
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

import source

HERE = Path(__file__).resolve().parent
# Built by the Makefile. SHARC_CXX_TOOLS names another directory of it (two versions of LLVM).
TOOLS = Path(os.environ.get('SHARC_CXX_TOOLS', HERE.parent.parent / 'target/release'))
SHARC_CC = os.environ.get('SHARC_CC', str(HERE.parent.parent / 'target/release/sharc-cc'))
USAGE = '''usage: sharc-cxx [options] file.cpp ... [file.c file.s file.o ...] -o program.elf
  -mcpu=adsp-2146x (default) | adsp-2137x | adsp-21489 | adsp-2156x
  -c | -S                 one object or one assembly file of all the C++ files together
  -c -emit-llvm           an object per C++ file that only sharc-cxx links
  --emit-llvm, --emit-c   print what the C++ files became
  -fwhole-program         nothing but main() is called from C, assembly or interrupts
  -I -D -U -include -isystem -std= -W -M as Clang, all other options as sharc-cc'''
CXX_SUFFIXES = ('.cpp', '.cc', '.cxx', '.c++', '.C')
# The macros that tell the processors apart, as sharc-cc and its users have them.
PROCESSORS = {
    'adsp-2146x': ['__ADSP21469__'],
    'adsp-2137x': ['__ADSP2137x__', '__ADSP21371__'],
    'adsp-21489': ['__ADSP21489__'],
    'adsp-2156x': ['__ADSP2156x__', '__SHARC_PLUS__'],
}
# Clang's own macros describe the i386 that carries the code. These are the target's
# (cfront::pp::predefined).
MACROS = ['__SHARC__', '__ADSP21000__', '__CHAR_BIT__=32', '__SIZE_TYPE__=unsigned int',
          '__PTRDIFF_TYPE__=int', '__WCHAR_TYPE__=int', '__INTMAX_TYPE__=long long',
          '__UINTMAX_TYPE__=unsigned long long', '__INT_MAX__=2147483647',
          '__SCHAR_MAX__=2147483647', '__SHRT_MAX__=2147483647', '__LONG_MAX__=2147483647L',
          '__LONG_LONG_MAX__=9223372036854775807LL', '__SHARC_DOUBLE_BITS__=32',
          '__SHARC_LONG_DOUBLE_BITS__=32', '__DOUBLES_ARE_FLOATS__', '__SIZEOF_LONG_LONG__=2',
          '__builtin_nop()=asm volatile("nop;")', '__builtin_idle()=asm volatile("idle;")',
          *(f'__SIZEOF_{t}__=1' for t in (
              'CHAR', 'SHORT', 'INT', 'LONG', 'FLOAT', 'DOUBLE', 'LONG_DOUBLE', 'POINTER',
              'SIZE_T', 'PTRDIFF_T', 'WCHAR_T'))]
# LLVM sees an i386, so nothing that depends on the machine may run: no vectors, no calls of
# a library it knows, and no address arithmetic that it makes of a loop, for that counts bytes.
CARRIER = ['--target=i386-none-elf', '-nostdinc', '-ffreestanding', '-fno-builtin',
           '-fno-exceptions', '-fno-strict-aliasing', '-fno-rtti', '-fno-threadsafe-statics',
           '-fno-c++-static-destructors', '-ffp-contract=off', '-fnew-alignment=8']
# The same for LLVM's passes. Clang's option -fno-slp-vectorize has no effect in version 21.
PASSES = ['-vectorize-slp=false', '-vectorize-loops=false', '-unroll-allow-partial=false',
          '-unroll-runtime=false', '-disable-lftr', '-replexitval=never',
          '-disable-loop-idiom-all', '-rotation-max-header-size=0']


class UsageError(Exception):
    """A command line that makes no sense."""


@dataclass
class Options:
    """The command line, sorted by who reads it."""
    cxx: list = field(default_factory=list)        # C++ sources
    llvm: list = field(default_factory=list)       # objects of -c -emit-llvm
    preprocess: list = field(default_factory=list)  # for C++ and C
    clang: list = field(default_factory=list)      # only for C++
    backend: list = field(default_factory=list)    # sharc-cc's, with its inputs
    output: str = ''
    emit: str = ''
    whole_program: bool = False


# TRLC-LINKS: REQ-TC-1641
def is_bitcode(path):
    """LLVM's files begin with a magic number (LLVM Bitcode File Format)."""
    if not path.endswith('.o') or not Path(path).is_file():
        return False
    with open(path, 'rb') as f:
        return f.read(4) == b'BC\xc0\xde'


# Options by who reads them: with the value in the next word, and by how they begin.
VALUES = {'preprocess': ('-I', '-D', '-U', '-include', '-isystem'), 'clang': ('-MF', '-MT', '-MQ'),
          'backend': ('-T', '-Map', '-e')}
PREFIXES = {'preprocess': ('-I', '-D', '-U'),
            'clang': ('-std=', '-W', '-M', '-pedantic', '-fstrict-aliasing', '-fno-strict-aliasing')}


# TRLC-LINKS: REQ-TC-1641
def reader(arg, options):
    """Who reads this option by one of the tables above, None for an option in neither."""
    test = arg.__eq__ if options is VALUES else arg.startswith
    return next((name for name, group in options.items() if any(map(test, group))), None)


# TRLC-LINKS: REQ-TC-1641
def refuse_double(arg):
    """double is float here: the lowering has no other."""
    if arg == '-fdouble64' or (arg.startswith(('-fdouble=', '-flong-double=')) and not arg.endswith('=32')):
        raise UsageError('C++ has a double of 32 bits only')


# TRLC-LINKS: REQ-TC-1641
def parse_option(o, arg, rest):
    """Puts one option, with its value from `rest`, where it belongs."""
    refuse_double(arg)
    if name := reader(arg, VALUES):
        getattr(o, name).extend((arg, next(rest, '')))
    elif arg in ('--emit-llvm', '--emit-c', '-emit-llvm'):
        o.emit = arg
    elif arg == '-fwhole-program':
        o.whole_program = True
    else:
        getattr(o, reader(arg, PREFIXES) or 'backend').append(arg)


# TRLC-LINKS: REQ-TC-1641
def parse(args):
    """The options of a command line."""
    o = Options()
    rest = iter(args)
    for arg in rest:
        if arg == '-o':
            o.output = next(rest, '')
        elif arg.endswith(CXX_SUFFIXES):
            o.cxx.append(arg)
        elif is_bitcode(arg):
            o.llvm.append(arg)
        else:
            parse_option(o, arg, rest)
    if not o.cxx and not o.llvm:
        raise UsageError(USAGE)
    return o


# TRLC-LINKS: REQ-TC-1641
def processor(backend):
    """The name after -mcpu=, the last one counts."""
    names = [arg.removeprefix('-mcpu=') for arg in backend if arg.startswith('-mcpu=')]
    name = names[-1] if names else 'adsp-2146x'
    if name not in PROCESSORS:
        raise UsageError(f'unknown processor {name} ({", ".join(PROCESSORS)})')
    return name


LANGUAGE = ('-std=', '-W', '-pedantic', '-f')  # Clang's options that are not about a make rule


# TRLC-LINKS: REQ-TC-1641
def clang(o):
    """Clang with the plugin, for the preprocessor and the compiler."""
    try:
        compiler = (TOOLS / 'sharc-cxx.clang').read_text().strip()
    except FileNotFoundError:
        raise UsageError(f'build it first: make -C {HERE} (README.md)') from None
    plugin = TOOLS / 'sharc-layout.so'
    levels = [f for f in o.backend if f.startswith('-O') or f == '-fno-unroll-loops']
    return [compiler, *CARRIER, f'-fplugin={plugin}', f'-fpass-plugin={plugin}', '-std=c++17', '-O2',
            *levels, *(f for f in o.clang if f.startswith(LANGUAGE))]


# TRLC-LINKS: REQ-TC-1641
def dependencies(o):
    """Clang's options for a make rule (-MMD). The rule is for our output, not for Clang's."""
    flags = [f for f in o.clang if not f.startswith(LANGUAGE)]
    if not flags or not o.output:
        return flags
    defaults = {'-MF': str(Path(o.output).with_suffix('.d')), '-MT': o.output}
    return flags + [word for flag, value in defaults.items() if flag not in flags for word in (flag, value)]


# TRLC-LINKS: REQ-TC-1641
def compile_unit(o, path, module):
    """One C++ file to LLVM bitcode."""
    macros = [*MACROS, *PROCESSORS[processor(o.backend)],
              *(['__FAST_MATH__'] if '-ffast-math' in o.backend else [])]
    rule = dependencies(o) if path in o.cxx else []  # none for the library of this directory
    text = subprocess.run(
        [*clang(o), '-E', '-undef', *(f'-D{m}' for m in macros), *rule, *o.preprocess,
         '-isystem', HERE / 'include', '-isystem', HERE / 'include/c++', path], check=True, capture_output=True, text=True)
    sys.stderr.write(text.stderr)
    # -fhosted after all gives main() its C linkage and its implicit return 0.
    passes = [word for flag in PASSES for word in ('-mllvm', flag)]
    subprocess.run([*clang(o), *passes, '-fhosted', '-fno-builtin', '-x', 'c++-cpp-output',
                    '-emit-llvm', '-c', '-', '-o', module],
                   input=source.translate(text.stdout), text=True, check=True)


# TRLC-LINKS: REQ-TC-1641
def compile_c(o, directory):
    """Compiles the C sources by themselves: their macros must not reach the generated C."""
    options = [f for f in o.backend if f.startswith(('-O', '-mcpu=', '-f', '-g'))]
    for n, path in enumerate(o.backend):
        if path.endswith('.c'):
            o.backend[n] = str(directory / f'{n}.o')
            subprocess.run([SHARC_CC, *options, *o.preprocess, '-c', path, '-o', o.backend[n]], check=True)


# TRLC-LINKS: REQ-TC-1641
def compile_units(o, directory):
    """Every C++ file and the library of this directory to LLVM bitcode, as sharc-lower takes them."""
    modules = []
    for n, path in enumerate(o.cxx):
        modules.append(str(directory / f'{n}.bc'))
        compile_unit(o, path, modules[-1])
    library = str(directory / 'runtime.bc')
    compile_unit(o, str(HERE / 'runtime.cpp'), library)
    return [f'--library={library}', *modules, *o.llvm]


# TRLC-LINKS: REQ-TC-1641
def whole_program(o):
    """The option of sharc-lower for a program that nothing outside calls but for main()."""
    return ['--whole-program'] if o.whole_program else []


# TRLC-LINKS: REQ-TC-1641
def lower(modules, flags, out):
    """Runs sharc-lower, which writes to the open file `out`."""
    subprocess.run([TOOLS / 'sharc-lower', *flags, *modules], stdout=out, check=True)


# TRLC-LINKS: REQ-TC-1641
def compile_separately(o, directory):
    """-c -emit-llvm: one file to an object that a later sharc-cxx links."""
    if len(o.cxx) != 1:
        raise UsageError('-c -emit-llvm takes one C++ file')
    compile_unit(o, o.cxx[0], o.output or Path(o.cxx[0]).stem + '.o')


# TRLC-LINKS: REQ-TC-1641
def default_output(o):
    """The name that sharc-cc would give, which knows only the generated file."""
    if '-c' in o.backend or '-S' in o.backend:
        return Path((o.cxx + o.llvm)[0]).stem + ('.s' if '-S' in o.backend else '.o')
    raise UsageError('name the program with -o')


# TRLC-LINKS: REQ-TC-1641
def emit(o, directory):
    """--emit-c and --emit-llvm: what the C++ became, to the output or a file."""
    modules = compile_units(o, directory)
    form = ['--output=ll'] if 'llvm' in o.emit else []
    target = open(o.output, 'wb') if o.output else None  # None: our own output
    lower(modules, [*whole_program(o), *form], target)


# TRLC-LINKS: REQ-TC-1641
def compile_all(o, directory):
    """A program, an object or assembly of all the sources together."""
    o.output = o.output or default_output(o)
    modules = compile_units(o, directory)
    unit = directory / 'unit.c'
    with unit.open('wb') as out:
        lower(modules, whole_program(o), out)
    compile_c(o, directory)
    subprocess.run([SHARC_CC, unit, *o.backend, '-o', o.output], check=True)


# TRLC-LINKS: REQ-TC-1641
def build(o, directory):
    """What the command line asks for."""
    processor(o.backend)
    if o.emit == '-emit-llvm' and '-c' in o.backend:
        compile_separately(o, directory)
    elif o.emit:
        emit(o, directory)
    else:
        compile_all(o, directory)


# TRLC-LINKS: REQ-TC-1641
def main(args):
    """Returns the exit status."""
    with tempfile.TemporaryDirectory() as directory:
        try:
            build(parse(args), Path(directory))
        except subprocess.CalledProcessError as error:
            sys.stderr.write(error.stderr or '')
            return error.returncode if error.returncode > 0 else 1
        except (UsageError, source.SourceError, FileNotFoundError) as error:
            print(f'sharc-cxx: {error}', file=sys.stderr)
            return 1
    return 0
