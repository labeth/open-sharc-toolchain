# cfront: C11 frontend (CHAR_BIT = 32) for SHARC

Preprocessor, lexer, parser and semantic analysis producing a typed AST
(`cfront::ast`). Lowering to `sir` lives in `src/lower/` (owned by the
compiler). Written from ISO/IEC 9899:2011 (public draft N1570) and
ISO/IEC TR 18037 (fixed-point); no vendor headers or sources.

## API

- `Options { include_dirs, defines, undefines, double, long_double, opt_size, trigraphs, .. }`
  (`double`, `long_double`: the `FloatFormat` of the two types, `-fdouble=32|40|64` and
  `-flong-double=`; the other fields switch optimisations off or on; `opt_size`: the file default for `sir::FuncAttrs::opt_size`; per function
  `hot`/`optimize("O2")` select speed, `cold`/`optimize("Os")` size; the last wins; `noinline` keeps calls to the function as calls)
- `preprocess(src, file, &opts) -> Result<Vec<Token>, Vec<Diag>>`
- `preprocess_to_string(...)` (`-E`-like text)
- `parse(src, file, &opts) -> Result<ast::TranslationUnit, Vec<Diag>>`
  (warnings in `tu.warnings`), `check(...)` returns both.
- Example driver: `cargo run -p cfront --example cfront -- [-E] [--dump] file.c`.

The typed AST (`ast.rs`) documents every node. Main points:
`TranslationUnit { symbols, records, enums, strings, functions, globals, pragmas }`;
`Expr { kind: ExprKind, ty, lvalue, loc }` with all implicit conversions as
`ExprKind::Cast(CastKind, _)` (`LValueToRValue`, `ArrayToPointer`, promotions...);
`Stmt { kind: StmtKind, loc, pragmas }`; local `Init` as a flat list of
(word offset, type, bit-field, value) stores; static `StaticInit` as words
(`Word(u32)` or `Addr { target, offset }`).

## Target model

See the crate rustdoc (`src/lib.rs`): all integer types except `long long`
are 32 bits and `sizeof` 1; `long long` is 2 words; `double` is IEEE single (32 bits) by
default, the 40-bit `__f40` with `-fdouble=40` and IEEE double with `-fdouble=64`
(`Options::double`); `long double` has the format of `double` unless `-flong-double=N`
(`Options::long_double`) names a wider one; `__f40` (keyword, `FloatKind::Ext40`) is the SHARC
40-bit extended float, 2 words (bits 7-0 in the top byte of the first, then bits 39-8:
docs/abi.md), literal suffix `w`/`W`; it ranks above a 32-bit `double` and below a 64-bit
one in the usual arithmetic conversions; `__builtin_sqrtf`, `__builtin_sqrtf40`,
`__builtin_fabsf40`; macros `__SHARC_F40__`, `__SIZEOF_F40__` 2, `__SHARC_DOUBLE_BITS__`,
`__SHARC_LONG_DOUBLE_BITS__`, `__SIZEOF_DOUBLE__`, `__SIZEOF_LONG_DOUBLE__`
(`__DOUBLES_ARE_FLOATS__`, `__LONG_DOUBLE_F40__` with the formats they name); pointers are
word addresses; the alignment of the 40-bit type is 2 words (`_Alignof`; an object, an array
and a structure or union with such a member start at an even address and have an even size),
that of every other type 1;
bit-fields pack LSB first in 32-bit units. The value of an assignment, compound assignment
or increment of a bit-field is the field's value after the store (C11 6.5.16p3): reduced
to the field's width, sign-extended for a signed field. Bit-fields of `long` and `long long`
type (implementation-defined, 6.7.2.1p5; at most 32 bits wide) promote as GCC takes them, like
`int`/`unsigned int` fields of their width: to `int` below 32 bits, to `int` (signed) or
`unsigned int` at 32 (so `sizeof(s.ll_field + 0)` is 1, not 2).

## Coverage

Supported:
- Phases 1-4: optional trigraphs, line splicing, comments, `#include` (quoted:
  includer's directory, then include dirs, then built-ins; angled: include
  dirs then built-ins), `#pragma once`, object/function-like and variadic
  macros, `#`, `##` with placemarkers, GNU `, ## __VA_ARGS__`, hide-set
  rescanning (all C11 6.10.3.5 examples are tests), conditionals with
  64-bit `intmax_t` arithmetic, `defined`, `#line` (and GNU `# n "file"`
  markers), `#error`, `#warning`, `#pragma` and `_Pragma` (kept as tokens),
  `__FILE__`, `__LINE__`, fixed `__DATE__`/`__TIME__`, `-D`/`-U`.
- All C11 tokens; integer/floating (incl. hex float) constants with suffixes,
  character constants (type `int`), string literals with `u8`/`u`/`U`/`L`,
  concatenation, escapes and UCNs; TR 18037 fixed-point constants
  (`r`, `k` with `h`/`l`/`u`).
- Declarations: storage classes, qualifiers, `_Atomic` (as qualifier, no
  semantics), all specifiers, `_Alignas`/`_Alignof`, `_Noreturn`, `inline`,
  `_Static_assert`, typedef-name disambiguation, nested/abstract declarators,
  K&R definitions, implicit `int`/implicit function declarations (warnings),
  `typeof`, tentative definitions, linkage merging and composite types.
- Struct/union layout (word offsets, bit-fields, anonymous members,
  flexible array members), enums (underlying type widens when needed).
- Initializers: designators (nested, anonymous members), brace elision,
  strings for char/wide arrays, unknown-size arrays, compound literals,
  static evaluation incl. address constants (`&x`, `&a[i]`, `&s.f`,
  strings, functions) and bit-field merging.
- Expressions: all operators with C11 typing, `_Generic`, `sizeof`,
  `__builtin_offsetof`, `__func__`, constant folding of integer, floating
  and fixed-point constant expressions.
- Statements: all C11 statements, labels/goto, switch with case collection,
  `asm`/`__asm__` (basic and GNU extended operands; the template string is kept).
- Attributes `__attribute__((...))`: all kept on symbols; interpreted:
  `interrupt`, `noreturn`, `section("x")`, `aligned(n)`, `weak`
  (`unused`, `used`, others are kept only).
- DSP extensions: `_Fract`, `_Accum`, `_Sat` types; `<stdfix.h>` (`fract`,
  `accum`, `sat`, `*_FBIT`, `*_MAX`, ...); address-space qualifiers
  `__pm`/`__dm` (and `pm`/`dm` from `<sharc.h>`); `#pragma interrupt` and
  `__attribute__((interrupt))`; builtins in one table (`src/builtins.rs`):
  `abs`, `fabsf`, `min`, `max`, `fmin`, `fmax`, `sat_add`, `expect`,
  `unreachable`, `idle`, `nop`, `sysreg_read/write/bit_set/bit_clr/bit_tgl`
  (register number must be an integer constant expression), `circindex`,
  `circptr`, `mac`, `msub`, `acc_sat_fract`, `mul_fract_rnd`,
  `va_start/arg/end/copy`.
- Built-in headers: `stddef.h stdint.h stdbool.h limits.h float.h stdarg.h
  iso646.h stdalign.h stdnoreturn.h stdfix.h sharc.h sharc40.h` (`sharc40.h`: `DOUBLE_DM`,
  `DOUBLE_PM` and the like for the native 40-bit qualifiers `__dm40`, `__pm40`, docs/abi.md).

Not supported (diagnosed): variable length arrays, `_Complex`, GNU
statement expressions, `a ?: b`, case ranges, designator ranges,
computed goto. Not implemented: UCNs in identifiers, `#include_next`
search semantics (treated as `#include`), `__COUNTER__`, `__has_include`,
atomics semantics, `_Thread_local` (accepted, warning), digraph spelling
under `#` (stringized as the canonical punctuator), signed overflow in `#if`
is not diagnosed (it is in C constant expressions, as a warning), some rare
constraints (`_Alignas` on typedefs/parameters is only partly checked,
`_Atomic(array)`, UCN range constraints, a struct with a flexible array
member as a member of another struct). Very deep chains of nested macro
expansions (hundreds of levels) are slow (hide sets are copied per token).

Limits (diagnosed): nesting of expressions/statements/declarators and
pointer levels 256, 4096 binary operators or comma operands per expression,
objects of at most 2^32-1 words.

## Decisions (made where the specification was loose)

- `size_t` is `unsigned int` (same size as `unsigned long`).
- `_Accum` is s16.63 (unsigned 16.63), i.e. the 80-bit multiplier result
  register with 63 fraction bits; stored in 3 words, least significant first,
  top word sign-extended. All `_Fract` sizes are 1.31 (0.32 unsigned).
- Fixed-point arithmetic (simplified TR 18037): fixed op fixed converts
  both to the higher rank (accum above fract, then size; unsigned only if
  both are; `_Sat` if either is); fixed op integer keeps the integer
  operand as a promoted integer and yields the fixed type (exact per TR
  18037 4.1.4); fixed op floating converts to floating. Fixed-point
  constants saturate (with a warning). `ACCUM_MAX` is written as
  `65536.0k` and saturates to the largest value.
- Multi-character constants: each element's low 8 bits are packed, first
  character most significant (the conventional four-character-code value),
  with a warning.
- Plain strings hold code points (one per element); `u8` strings UTF-8 code
  units.
- `aligned(n)` and `_Alignas(n)` are recorded in words (CHAR_BIT 32 makes
  bytes and words the same unit); layout ignores them (alignment 1).
- Tags first declared in a parameter list belong to the enclosing scope.
  Parameter names are in a prototype scope (visible to later parameters);
  every named parameter gets a symbol (`is_param`), reused as the
  parameter symbol when the declarator belongs to a function definition
  (prototype-only parameter symbols are otherwise unused).
- Wide string literals initialise arrays of any 32-bit integer element
  type (`int` or `unsigned int`); plain/`u8` literals only character arrays.
- An unknown `__builtin_*` name is an error (not an implicit declaration).
- Signed overflow while folding a constant is a warning; the value wraps.
- An unterminated `'`/`"` is only an error if the token survives
  preprocessing (apostrophes in `#if 0` text are accepted).
- Conditions (`if`, loops, `!`, `&&`, `||`, `?:`) are scalar rvalues the
  lowering compares with zero; no explicit `!= 0` node is inserted.
- File-scope `asm("...")` is recorded in `TranslationUnit::pragmas` with
  name `asm`; the lowering copies it into `sir::Module::asm` (emitted verbatim after the
  functions; it must not contain `"`).
- Block-scope `static` objects and file-scope compound literals have
  `Linkage::None` and static storage; they are in `globals` (the lowering
  must give them unique names, e.g. by symbol id).
- Incompatible pointer assignments, pointer/integer conversions without a
  cast and address-space mismatches are warnings (common practice), not
  errors.
- Symbol names in the AST are the C identifiers; the lowering (`src/lower/`,
  owned by the compiler) prefixes every identifier with linkage by `_` in
  sir/assembly (`main` becomes `_main`).
- `parse` runs on a thread with a 256 MiB stack; nesting is limited to 256
  levels of expressions/statements/declarators.
