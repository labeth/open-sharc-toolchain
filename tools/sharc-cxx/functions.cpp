// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
// Statements, functions and objects of the generated C.
#include "lower.h"
#include <llvm/IR/InstIterator.h>

using namespace llvm;
using std::string, std::to_string;

namespace sharc {
namespace {
// Text that becomes a part of the user's program, hence its own licence. math.h has the inline
// forms of fabsf, sqrtf, fminf and others, so C++ gets the same results as C.
constexpr const char *prelude = R"(// SPDX-License-Identifier: MIT
#include <math.h>
static inline float _float(unsigned x){union {unsigned u;float f;} a;a.u=x;return a.f;}
static inline unsigned _bits(float x){union {unsigned u;float f;} a;a.f=x;return a.u;}
static inline unsigned _shift_left(unsigned a,unsigned b,unsigned n){n&=31u;return n?a<<n|b>>(32u-n):a;}
static inline unsigned _shift_right(unsigned a,unsigned b,unsigned n){n&=31u;return n?a<<(32u-n)|b>>n:b;}
static inline unsigned _swap_bytes(unsigned x){return x<<24|(x&65280u)<<8|(x>>8&65280u)|x>>24;}
static inline unsigned _reverse_bits(unsigned x){unsigned r=0;for(int i=0;i<32;++i){r=r<<1|(x&1u);x>>=1;}return r;}
static inline unsigned _count_ones(unsigned x){unsigned n=0;for(;x;x&=x-1u)++n;return n;}
static inline unsigned _leading_zeros(unsigned x){unsigned n=0;for(;n<32u&&!(x>>31);x<<=1)++n;return n;}
static inline unsigned _trailing_zeros(unsigned x){unsigned n=0;for(;n<32u&&!(x&1u);x>>=1)++n;return n;}
static inline unsigned _saturate(long long x){return x>2147483647LL?2147483647u:x<-2147483648LL?2147483648u:(unsigned)x;}
static inline unsigned _overflows(long long x){return x!=(int)x;}
unsigned memcpy(unsigned,unsigned,unsigned) __attribute__((sharc_block));
unsigned memmove(unsigned,unsigned,unsigned);
unsigned memset(unsigned,unsigned,unsigned);
)";

// The functions that the prelude declares, some of them also as macros.
// TRLC-LINKS: REQ-TC-1641
bool isInPrelude(StringRef name) {
    static const StringSet<> names = {
        "acosf",  "acoshf", "asinf",  "asinhf",  "atan2f", "atanf",      "atanhf",     "cbrtf",  "ceilf",   "copysignf",
        "cosf",   "coshf",  "cospif", "exp10f",  "exp2f",  "expf",       "expm1f",     "fabsf",  "fdimf",   "floorf",
        "fmaxf",  "fminf",  "fmodf",  "frexpf",  "hypotf", "ilogbf",     "ldexpf",     "log10f", "log1pf",  "log2f",
        "logbf",  "logf",   "lrintf", "lroundf", "modff",  "nearbyintf", "nextafterf", "powf",   "remainderf", "remquof",
        "rintf",  "roundf", "scalblnf", "scalbnf", "sincosf", "sinf",    "sinhf",      "sinpif", "sqrtf",   "tanf",
        "tanhf",  "truncf", "memcpy", "memmove", "memset"};
    return names.contains(name);
}

// TRLC-LINKS: REQ-TC-1641
bool isDeclaredInC(const Function &f) {
    return f.isDeclaration() && (f.getName().starts_with("__builtin_") || isInPrelude(f.getName()));
}

// TRLC-LINKS: REQ-TC-1641
bool isStatementOnly(const Instruction &i) { return isa<CmpInst>(i) ? i.hasOneUse() : isa<PHINode, AllocaInst>(i); }
} // namespace

// TRLC-LINKS: REQ-TC-1641
void Lower::section(const GlobalObject &g) {
    if (!g.hasSection())
        return;
    if (g.getSection() == ".pmdata" && isa<GlobalVariable>(g)) {
        out << "__pm ";
        return;
    }
    if (g.getSection().find_first_of("\"\\\r\n") != StringRef::npos)
        unsupported(&g, "the name of this section");
    out << "__attribute__((section(\"" << g.getSection() << "\"))) ";
}

// TRLC-LINKS: REQ-TC-1641
void Lower::signature(Function &f) {
    if (f.hasFnAttribute("sharc.interrupt"))
        out << "__attribute__((interrupt)) ";
    section(f);
    if (f.hasLocalLinkage())
        out << "static ";
    // Parentheses keep a macro of math.h away from the program's own function.
    bool isMacro = isInPrelude(f.getName());
    out << type(f.getReturnType()) << " " << (isMacro ? "(" + name(&f) + ")" : name(&f)) << "(";
    if (f.arg_empty())
        out << (f.isVarArg() ? "" : "void");
    for (auto &a : f.args())
        out << (a.getArgNo() ? "," : "") << type(a.getType()) << " " << name(&a);
    out << (f.isVarArg() && !f.arg_empty() ? ",...)" : ")");
}

// TRLC-LINKS: REQ-TC-1641
void Lower::declareLocal(Instruction &i) {
    if (auto *a = dyn_cast<AllocaInst>(&i)) {
        if (!a->isStaticAlloca())
            unsupported(a, "an array whose length is not constant");
        // Stack slots are word-aligned. Reserve enough to round up inside the slot.
        uint64_t slack = a->getAlign().value() / wordBytes;
        slack -= slack ? 1 : 0;
        auto n = name(a);
        out << "unsigned " << n << "_s[" << divideCeil(a->getAllocationSize(dl)->getFixedValue(), wordBytes) + slack << "];\n";
        out << "unsigned " << n << "=((unsigned)" << n << "_s+" << slack << "u)&~" << slack << "u;\n";
        return;
    }
    if (auto *c = dyn_cast<CallInst>(&i))
        for (unsigned n = 0; n < c->arg_size(); ++n)
            if (auto *t = c->isByValArgument(n) ? c->getParamByValType(n) : nullptr)
                out << "unsigned " << name(c) << "_" << n << "[" << dl.getTypeAllocSize(t) / wordBytes << "];\n";
    auto *t = i.getType();
    if (!t->isVoidTy() && !t->isStructTy() && !(isa<CmpInst>(i) && i.hasOneUse()))
        out << localType(i) << " " << name(&i) << ";\n";
}

// A class passed by value: the callee gets an object of its own.
// TRLC-LINKS: REQ-TC-1641
void Lower::copyArguments(CallInst &c) {
    for (unsigned n = 0; n < c.arg_size(); ++n)
        if (c.isByValArgument(n))
            out << "memcpy((unsigned)" << name(&c) << "_" << n << "," << val(c.getArgOperand(n)) << ","
                << dl.getTypeAllocSize(c.getParamByValType(n)) / wordBytes << "u);\n";
}

// The PHIs of a block take their values at the same time: read all, then write all.
// TRLC-LINKS: REQ-TC-1641
void Lower::edge(BasicBlock &from, BasicBlock &to) {
    out << "{\n";
    for (auto &p : to.phis())
        out << localType(p) << " _t" << name(&p) << "=" << local(p.getIncomingValueForBlock(&from), p) << ";\n";
    for (auto &p : to.phis())
        out << name(&p) << "=_t" << name(&p) << ";\n";
    out << "goto " << name(&to) << ";}\n";
}

// TRLC-LINKS: REQ-TC-1641
void Lower::branch(Instruction &i) {
    auto &bb = *i.getParent();
    if (auto *condition = branchCondition(i)) {
        out << "if(" << val(condition) << ")";
        edge(bb, *i.getSuccessor(0));
        edge(bb, *i.getSuccessor(1));
    } else
        edge(bb, *i.getSuccessor(0));
}

// TRLC-LINKS: REQ-TC-1641
void Lower::switches(SwitchInst &s) {
    auto value = val(s.getCondition());
    bool wide = s.getCondition()->getType()->getIntegerBitWidth() > 32; // a C switch takes 32 bits
    if (!wide)
        out << "switch(" << value << "){\n";
    for (auto c : s.cases()) {
        out << (wide ? "if(" + value + "==" : "case ") << val(c.getCaseValue()) << (wide ? ")" : ":");
        edge(*s.getParent(), *c.getCaseSuccessor());
    }
    out << (wide ? "" : "default:");
    edge(*s.getParent(), *s.getDefaultDest());
    out << (wide ? "" : "}\n");
}

// TRLC-LINKS: REQ-TC-1641
void Lower::statement(Instruction &i) {
    if (isStatementOnly(i))
        return;
    if (isBranch(i))
        return branch(i);
    if (auto *s = dyn_cast<SwitchInst>(&i))
        return switches(*s);
    if (isa<UnreachableInst>(i)) {
        out << "for(;;){}\n";
        return;
    }
    if (auto *r = dyn_cast<ReturnInst>(&i)) {
        out << "return " << (r->getReturnValue() ? val(r->getReturnValue()) : "") << ";\n";
        return;
    }
    auto *c = dyn_cast<CallInst>(&i);
    if (c)
        copyArguments(*c);
    auto text = expression(i);
    if (text.empty())
        return;
    bool hasResult = !i.getType()->isVoidTy() && !(c && c->isInlineAsm());
    out << (hasResult ? name(&i) + "=" : "") << text << ";\n";
}

// TRLC-LINKS: REQ-TC-1641
void Lower::function(Function &f) {
    // LLVM reorders and merges translation units: a mode holds for one definition.
    bool speed = f.hasFnAttribute(Attribute::Hot), space = f.hasFnAttribute(Attribute::MinSize);
    if (speed || space)
        out << "#pragma optimize_for_" << (speed ? "speed" : "space") << "\n";
    signature(f);
    out << "{\n";
    countLoops(f);
    for (auto &i : instructions(f))
        declareLocal(i);
    for (auto &bb : f) {
        out << name(&bb) << ":;\n";
        for (auto &i : bb)
            statement(i);
    }
    out << "}\n";
    if (speed || space)
        out << "#pragma optimize_as_cmd_line\n";
}

// TRLC-LINKS: REQ-TC-1641
void Lower::variable(GlobalVariable &g, bool define) {
    if (g.isThreadLocal())
        unsupported(&g, "thread-local storage");
    if (g.hasLocalLinkage())
        out << "static ";
    else if (!define)
        out << "extern ";
    section(g);
    if (auto align = g.getAlign(); align && align->value() > wordBytes)
        out << "__attribute__((aligned(" << align->value() / wordBytes << "))) ";
    out << "unsigned " << name(&g) << "[" << std::max<uint64_t>(1, divideCeil(dl.getTypeAllocSize(g.getValueType()), wordBytes)) << "]";
    if (define && !g.getInitializer()->isNullValue())
        initializer(g.getInitializer());
    out << ";\n";
}

// TRLC-LINKS: REQ-TC-1641
void Lower::emit() {
    nameGlobals();
    out << prelude;
    for (auto &f : m)
        if (!f.isIntrinsic() && !isMarker(f) && !isDeclaredInC(f)) {
            signature(f);
            out << ";\n";
        }
    for (bool define : {false, true})
        for (auto &g : m.globals())
            if (!define || !g.isDeclaration())
                variable(g, define);
    for (auto &f : m)
        if (!f.isDeclaration())
            function(f);
}
} // namespace sharc
