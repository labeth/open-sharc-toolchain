# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-CXX
"""Preprocessed C++ for a machine whose char is a word, as C++ for Clang, whose char is a byte.

Clang fixes the size of char, and it computes sizes before a plugin sees them. So these change
in the text, token by token:

- char, unsigned char and signed char become other types of 32 bits, distinct for overloads;
  characters and strings follow them.
- sizeof, alignof and offsetof are divided by four, alignas is multiplied.
- pm and dm, which say where an object lies, become a section or nothing.
"""
import re

TOKEN = re.compile(r'''
    (?P<directive>(?<![^\n])[ \t]*\#[^\n]*)
  | (?P<raw>(?:u8|[uUL])?R"(?P<fence>[^()\\\s]{0,16})\(.*?\)(?P=fence)"\w*)
  | (?P<string>(?:u8|[uUL])?"(?:\\.|[^"\\\n])*"\w*)
  | (?P<char>(?:u8|[uUL])?'(?:\\.|[^'\\\n])+'\w*)
  | (?P<number>\.?[0-9](?:'?\w|(?<=[eEpP])[+-]|\.)*)
  | (?P<word>[^\W\d]\w*)
  | (?P<space>\s+)
  | (?P<mark>\.\.\.|->|::|\+\+|--|<<|>=|<=|.)
''', re.VERBOSE | re.DOTALL)

CHARACTER = re.compile(r"'(?:[^\\]|\\(?:x[0-9a-fA-F]+|[0-7]{1,3}|[^x0-7]))'")
SIZES = {'sizeof', 'alignof', '_Alignof', '__alignof__', '__alignof', '__builtin_offsetof'}
# The string in these is for the compiler or the linker, not in the program's memory.
COMPILER_STRINGS = {'asm', '__asm__', '__asm', '__attribute__', '__attribute'}
NOT_A_TYPE = {'return', 'case', 'else', 'do', 'throw', 'new', 'delete', 'sizeof', 'not'}
OPERATORS = {'and', 'or', 'xor', 'bitand', 'bitor', 'not_eq'}
INTERRUPT = '__attribute__((annotate("sharc.interrupt"), noinline))'
# alignas takes a type or a number of words: overloads tell them apart.
PRELUDE = '''\
extern "C" __attribute__((const)) void *__sharc_pointer(unsigned);
extern "C" __attribute__((const)) unsigned __sharc_address(const volatile void *);
extern "C" __attribute__((const)) unsigned __sharc_words(unsigned);
template <class T> constexpr unsigned __sharc_align() { return alignof(T); }
template <unsigned words> constexpr unsigned __sharc_align() { return 4 * words; }
'''


class SourceError(Exception):
    """A construct that this tool does not translate."""


class Source:
    """The tokens of a file. `words` are those that are not space; `at` has their places in `text`."""

    # TRLC-LINKS: REQ-TC-1641
    def __init__(self, source):
        self.text, self.kinds, self.at = [], [], []
        for match in TOKEN.finditer(source):
            if match.lastgroup not in ('space', 'directive'):
                self.at.append(len(self.text))
            self.text.append(match[0])
            self.kinds.append(match.lastgroup)
        self.words = [self.text[i] for i in self.at]
        self.ends, self.inside = {}, []
        self.match_brackets()

    # TRLC-LINKS: REQ-TC-1641
    def match_brackets(self):
        """Fills `ends` (opening to closing bracket) and `inside` (the innermost open bracket)."""
        pairs = {')': '(', ']': '[', '}': '{'}
        stack = []
        for i, word in enumerate(self.words):
            if word in pairs and stack and self.words[stack[-1]] == pairs[word]:
                self.ends[stack.pop()] = i
            self.inside.append(stack[-1] if stack else None)
            if word in ('(', '[', '{'):
                stack.append(i)

    # TRLC-LINKS: REQ-TC-1641
    def word(self, i):
        """Word i as it was in the source, '' outside the file."""
        return self.words[i] if 0 <= i < len(self.words) else ''

    # TRLC-LINKS: REQ-TC-1641
    def kind(self, i):
        """What word i is: the name of its group in TOKEN."""
        return self.kinds[self.at[i]] if 0 <= i < len(self.words) else ''

    # TRLC-LINKS: REQ-TC-1641
    def put(self, i, text):
        """Replaces word i."""
        self.text[self.at[i]] = text

    # TRLC-LINKS: REQ-TC-1641
    def apply(self, kind, rule):
        """Calls rule(self, i, word) for every word of a kind."""
        for i, word in enumerate(self.words):
            if self.kind(i) == kind:
                rule(self, i, word)

    # TRLC-LINKS: REQ-TC-1641
    def enclosing(self, i):
        """The open brackets around word i, from the inside out."""
        while (i := self.inside[i]) is not None:
            yield i

    # TRLC-LINKS: REQ-TC-1641
    def fail(self, i, message):
        """Names the file and line of word i, from the line markers of the preprocessor."""
        before = ''.join(self.text[:self.at[i]])
        markers = list(re.finditer(r'^# (\d+) "([^"]*)".*\n', before, re.MULTILINE))
        line, name, start = 1, '<source>', 0
        if markers:
            line, name, start = int(markers[-1][1]), markers[-1][2], markers[-1].end()
        raise SourceError(f'{name}:{line + before.count(chr(10), start)}: {message}')


# TRLC-LINKS: REQ-TC-1641
def directive(text):
    """The pragmas that name a place or a handler become attributes of the next declaration."""
    if match := re.fullmatch(r'\s*#\s*pragma\s+section\s*\(\s*("[^"]+")\s*\)\s*', text):
        return f'__attribute__((section({match[1]})))'
    if re.fullmatch(r'\s*#\s*pragma\s+interrupt_complete\s*', text):
        return INTERRUPT
    return text


# TRLC-LINKS: REQ-TC-1641
def character_type(src, i, word):
    """char is wchar_t, unsigned char is char32_t, signed char is _BitInt(32)."""
    if word in ('wchar_t', 'char8_t', 'char16_t', 'char32_t'):
        src.fail(i, f'the type {word} is unsupported')
    if word != 'char':
        return
    src.put(i, 'wchar_t')
    for j in (i - 1, i + 1):
        if src.word(j) in ('signed', 'unsigned'):
            src.put(i, 'char32_t' if src.word(j) == 'unsigned' else '_BitInt(32)')
            src.put(j, '')


# TRLC-LINKS: REQ-TC-1641
def character(src, i, word):
    """'a' has the type that stands for char."""
    if not CHARACTER.fullmatch(word) or not word.isascii():
        src.fail(i, f'{word} is not one plain character of ASCII')
    src.put(i, 'L' + word)


# TRLC-LINKS: REQ-TC-1641
def takes_compiler_string(src, bracket):
    """Does this bracket open an asm or an attribute?"""
    before = bracket - 1
    while src.word(before) in ('volatile', '__volatile__'):
        before -= 1
    return src.word(before) in COMPILER_STRINGS or (src.word(bracket), src.word(before)) == ('[', '[')


# TRLC-LINKS: REQ-TC-1641
def is_for_compiler(src, i):
    """Is string i a part of the language, as in extern "C" or [[deprecated("...")]]?"""
    brackets = list(src.enclosing(i))
    before = src.word(brackets[0] - 1) if brackets else ''
    is_message = before in ('static_assert', '_Static_assert') and src.word(i - 1) == ','
    return is_message or src.word(i - 1) in ('extern', 'operator') or any(
        takes_compiler_string(src, bracket) for bracket in brackets)


# TRLC-LINKS: REQ-TC-1641
def string(src, i, word):
    """A string is an array of char. Each byte of its UTF-8 is one char, as in C."""
    if is_for_compiler(src, i):
        return
    if not word.startswith(('"', 'R"')) or (word.startswith('R') and not word.isascii()):
        src.fail(i, 'a string with a prefix, or a raw one that is not ASCII, is unsupported')
    octal = ''.join(c if c.isascii() else ''.join(f'\\{b:03o}' for b in c.encode()) for c in word)
    src.put(i, 'L' + octal)


# TRLC-LINKS: REQ-TC-1641
def is_qualifier(src, i, word):
    """Is pm at word i a qualifier, or a name that the program gave to something?"""
    if word.startswith('__') or src.kind(i + 1) == 'word':
        return True
    after_type = src.kind(i - 1) == 'word' and src.word(i - 1) not in NOT_A_TYPE | OPERATORS
    return after_type and src.word(i + 1) == '*'


# TRLC-LINKS: REQ-TC-1641
def place(src, i, word):
    """`float pm x[4]` lies in program memory. In `float pm *p` what p points to does."""
    if word not in ('pm', 'dm', '__pm', '__dm') or not is_qualifier(src, i, word):
        return
    bracket = src.inside[i]
    is_object = src.word(i + 1) != '*' and (bracket is None or src.word(bracket) == '{')
    src.put(i, '__attribute__((section(".pmdata")))' if word.endswith('pm') and is_object else '')


# TRLC-LINKS: REQ-TC-1641
def alignment(src, i, word):
    """alignas and the GNU attribute count words, or take the alignment of a type."""
    gnu = word in ('aligned', '__aligned__') and any(
        src.word(b - 1) == '__attribute__' for b in src.enclosing(i))
    if (word != 'alignas' and not gnu) or src.word(i + 1) != '(':
        return
    closing = src.ends[i + 1]
    computed = src.kind(i + 2) != 'word' or '?' in src.words[i:closing]
    src.put(i + 1, '(__sharc_align<' + '(' * computed)
    src.put(closing, ')' * computed + '>())')


# TRLC-LINKS: REQ-TC-1641
def starts_operand(src, j):
    """Can word j begin an operand whose end size_operand() finds?"""
    if src.word(j) == '(':
        return True
    return src.kind(j) in ('word', 'string', 'raw') and src.word(j) not in SIZES | {'new', 'delete'}


# TRLC-LINKS: REQ-TC-1641
def continues(src, j):
    """Does the operand go on after word j, with a cast, a postfix operator or template arguments?"""
    after = src.word(j + 1)
    if src.kind(j + 1) in ('word', 'number'):
        return after not in OPERATORS
    return after in ('++', '--') or (after == '<' and src.word(j) != ')')


# TRLC-LINKS: REQ-TC-1641
def size_operand(src, i):
    """The last word of the operand of the sizeof at word i."""
    j = i + 1
    while src.word(j) in ('*', '&'):
        j += 1
    begins = starts_operand(src, j)
    j = src.ends.get(j, j)
    while src.word(j + 1) in ('[', '(', '.', '->', '::'):
        j = src.ends.get(j + 1, j + 2)
    if not begins or continues(src, j):
        src.fail(i, 'put the operand of sizeof in parentheses')
    return j


# TRLC-LINKS: REQ-TC-1641
def size(src, i, word):
    """Encloses a size in a division. The tokens inside have their final text already."""
    if word in SIZES and src.word(i + 1) != '...':
        last = src.at[size_operand(src, i)]
        src.text[src.at[i]] = '((unsigned)(' + src.text[src.at[i]]
        src.text[last] += ')/4u)'


# Sizes come last: they enclose what the other rules wrote.
RULES = (('word', character_type), ('word', place), ('word', alignment), ('char', character),
         ('string', string), ('raw', string), ('word', size))


# TRLC-LINKS: REQ-TC-1641
def translate(source):
    """The text for Clang: PRELUDE, then the source with every line on a line of its own still."""
    src = Source(source)
    for kind, rule in RULES:
        src.apply(kind, rule)
    lines = (directive(t) if kind == 'directive' else t
             for t, kind in zip(src.text, src.kinds, strict=True))
    return PRELUDE + ''.join(lines)
