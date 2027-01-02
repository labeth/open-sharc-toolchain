// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
// One LLVM instruction as one C expression.
#include "lower.h"
#include <llvm/IR/InlineAsm.h>
#include <llvm/IR/PatternMatch.h>

using namespace llvm;
using std::string, std::to_string;

namespace sharc {
// TRLC-LINKS: REQ-TC-1641
bool isMarker(const Function &f) {
    auto name = f.getName();
    return name == "__sharc_pointer" || name == "__sharc_address" || name == "__sharc_words";
}

namespace {
// How an intrinsic reads in C: `$0` is the first argument, `#0` the first argument as a signed
// number. Names that begin with an underscore are in the prelude (functions.cpp) and take 32
// bits. An empty text means that the intrinsic does nothing here.
struct Idiom {
    const char *name, *text;
};
constexpr Idiom intrinsics[] = {
    {"llvm.assume", ""},
    {"llvm.experimental.noalias.scope.decl", ""},
    {"llvm.lifetime.start", ""},
    {"llvm.lifetime.end", ""},
    {"llvm.invariant.start", "0u"},
    {"llvm.invariant.end", ""},
    {"llvm.donothing", ""},
    {"llvm.prefetch", ""},
    {"llvm.trap", "for(;;){}"},
    {"llvm.debugtrap", "for(;;){}"},
    {"llvm.expect", "$0"},
    {"llvm.launder.invariant.group", "$0"},
    {"llvm.strip.invariant.group", "$0"},
    {"llvm.umin", "$0<$1?$0:$1"},
    {"llvm.umax", "$0>$1?$0:$1"},
    {"llvm.smin", "#0<#1?$0:$1"},
    {"llvm.smax", "#0>#1?$0:$1"},
    {"llvm.abs", "#0<0?0u-$0:$0"},
    {"llvm.ucmp", "($0>$1)-($0<$1)"},
    {"llvm.scmp", "(#0>#1)-(#0<#1)"},
    {"llvm.fshl", "_shift_left($0,$1,$2)"},
    {"llvm.fshr", "_shift_right($0,$1,$2)"},
    {"llvm.bswap", "_swap_bytes($0)"},
    {"llvm.bitreverse", "_reverse_bits($0)"},
    {"llvm.ctpop", "_count_ones($0)"},
    {"llvm.ctlz", "_leading_zeros($0)"},
    {"llvm.cttz", "_trailing_zeros($0)"},
    {"llvm.uadd.sat", "$0+$1<$0?~0u:$0+$1"},
    {"llvm.usub.sat", "$0<$1?0u:$0 - $1"},
    {"llvm.sadd.sat", "_saturate((long long)#0+#1)"},
    {"llvm.ssub.sat", "_saturate((long long)#0 - #1)"},
    {"llvm.fabs", "fabsf($0)"},
    {"llvm.sqrt", "sqrtf($0)"},
    {"llvm.minnum", "fminf($0,$1)"},
    {"llvm.maxnum", "fmaxf($0,$1)"},
    {"llvm.copysign", "copysignf($0,$1)"},
    {"llvm.floor", "floorf($0)"},
    {"llvm.ceil", "ceilf($0)"},
    {"llvm.trunc", "truncf($0)"},
    {"llvm.round", "roundf($0)"},
    {"llvm.rint", "rintf($0)"},
    {"llvm.nearbyint", "nearbyintf($0)"},
    {"llvm.fmuladd", "$0*$1+$2"},
};
// The prelude works on whole words. The text for a value of `bits` bits, which a word holds with
// zeros above it, or nothing if there is none.
// TRLC-LINKS: REQ-TC-1641
std::optional<string> onBits(string text, unsigned bits) {
    StringRef s = text;
    bool ofWord = s.contains('_') || s.contains("~0u");
    if (bits == 32 || !ofWord || (bits < 32 && s.contains("_count_ones")))
        return text;
    if (bits < 32 && s.contains("_reverse_bits"))
        return text + ">>" + to_string(32 - bits);
    if (bits < 32 && s.contains("_leading_zeros"))
        return text + "-" + to_string(32 - bits) + "u";
    return std::nullopt;
}

// TRLC-LINKS: REQ-TC-1641
const char *comparison(CmpInst::Predicate p) {
    using P = CmpInst;
    switch (p) {
    case P::ICMP_EQ: case P::FCMP_OEQ: return "$0==$1";
    case P::ICMP_NE: case P::FCMP_UNE: return "$0!=$1";
    case P::ICMP_ULT: case P::FCMP_OLT: return "$0<$1";
    case P::ICMP_ULE: case P::FCMP_OLE: return "$0<=$1";
    case P::ICMP_UGT: case P::FCMP_OGT: return "$0>$1";
    case P::ICMP_UGE: case P::FCMP_OGE: return "$0>=$1";
    case P::ICMP_SLT: return "#0<#1";
    case P::ICMP_SLE: return "#0<=#1";
    case P::ICMP_SGT: return "#0>#1";
    case P::ICMP_SGE: return "#0>=#1";
    case P::FCMP_ULT: return "!($0>=$1)";
    case P::FCMP_ULE: return "!($0>$1)";
    case P::FCMP_UGT: return "!($0<=$1)";
    case P::FCMP_UGE: return "!($0<$1)";
    case P::FCMP_ONE: return "$0<$1||$0>$1";
    case P::FCMP_UEQ: return "!($0<$1||$0>$1)";
    case P::FCMP_ORD: return "$0==$0&&$1==$1";
    case P::FCMP_UNO: return "$0!=$0||$1!=$1";
    case P::FCMP_TRUE: return "1u";
    default: return "0u"; // FCMP_FALSE
    }
}

// The second result of `llvm.*.with.overflow`, on 32 bits.
constexpr Idiom overflows[] = {
    {"llvm.uadd.with.overflow", "(unsigned)($0+$1)<$0"},
    {"llvm.usub.with.overflow", "$0<$1"},
    {"llvm.umul.with.overflow", "(unsigned long long)$0*$1>>32!=0"},
    {"llvm.sadd.with.overflow", "_overflows((long long)#0+#1)"},
    {"llvm.ssub.with.overflow", "_overflows((long long)#0 - #1)"},
    {"llvm.smul.with.overflow", "_overflows((long long)#0*#1)"},
};

// Replaces `$n` and `#n` by operand n, unsigned and signed.
// TRLC-LINKS: REQ-TC-1641
template <class Unsigned, class Signed> string expand(StringRef text, Unsigned plain, Signed asSigned) {
    string s;
    for (size_t i = 0; i < text.size(); ++i) {
        if (text[i] == '$')
            s += plain(text[++i] - '0');
        else if (text[i] == '#')
            s += asSigned(text[++i] - '0');
        else
            s += text[i];
    }
    return s;
}
} // namespace

// Compares `a - b` with 0 as `a` with `b`: the subtraction sets the flags of the comparison,
// which those of its result lose when it overflows. Here it does not.
// TRLC-LINKS: REQ-TC-1641
string Lower::compare(CmpInst &i) {
    using namespace PatternMatch;
    Value *a, *b;
    if (i.isSigned() && match(i.getOperand(0), m_NSWSub(m_Value(a), m_Value(b))) && match(i.getOperand(1), m_Zero()))
        return expand(comparison(i.getPredicate()), [&](int n) { return val(n ? b : a); },
                      [&](int n) { return asSigned(n ? b : a); });
    return expand(comparison(i.getPredicate()), [&](int n) { return val(i.getOperand(n)); },
                  [&](int n) { return asSigned(i.getOperand(n)); });
}

// TRLC-LINKS: REQ-TC-1641
string Lower::binary(BinaryOperator &i) {
    if (counters.contains(&i))
        return name(i.getOperand(0)) + "+" + asSigned(i.getOperand(1));
    using I = Instruction;
    struct Operation {
        unsigned opcode;
        const char *text;
    };
    static constexpr Operation operations[] = {
        {I::Add, "$0+$1"},    {I::FAdd, "$0+$1"},  {I::Sub, "$0 - $1"}, {I::FSub, "$0 - $1"}, {I::Mul, "$0*$1"},
        {I::FMul, "$0*$1"},   {I::UDiv, "$0/$1"},  {I::FDiv, "$0/$1"},  {I::SDiv, "#0/#1"},   {I::URem, "$0%$1"},
        {I::SRem, "#0%#1"},   {I::Shl, "$0<<$1"},  {I::LShr, "$0>>$1"}, {I::AShr, "#0>>$1"},  {I::And, "$0&$1"},
        {I::Or, "$0|$1"},     {I::Xor, "$0^$1"},
    };
    auto *op = find_if(operations, [&](const Operation &o) { return o.opcode == i.getOpcode(); });
    if (op == std::end(operations))
        unsupported(&i);
    return masked(i.getType(), expand(op->text, [&](int n) { return val(i.getOperand(n)); },
                                      [&](int n) { return asSigned(i.getOperand(n)); }));
}

// TRLC-LINKS: REQ-TC-1641
string Lower::convert(CastInst &i) {
    auto *from = i.getOperand(0);
    auto *to = i.getType();
    auto cast = "(" + type(to) + ")";
    switch (i.getOpcode()) {
    case Instruction::ZExt:
        return cast + val(from);
    case Instruction::Trunc:
        return masked(to, cast + val(from));
    case Instruction::SExt:
        return masked(to, cast + asSigned(from));
    case Instruction::FPToUI:
        return masked(to, cast + val(from));
    case Instruction::FPToSI:
        return masked(to, cast + "(" + type(to, true) + ")" + val(from));
    case Instruction::UIToFP:
        return "(float)" + val(from);
    case Instruction::SIToFP:
        return "(float)" + asSigned(from);
    case Instruction::IntToPtr: // prepare() leaves only those that move a pointer unchanged
    case Instruction::PtrToInt:
        return val(from);
    case Instruction::BitCast:
        if (from->getType()->isIntegerTy(32) && to->isFloatTy())
            return "_float(" + val(from) + ")";
        if (from->getType()->isFloatTy() && to->isIntegerTy(32))
            return "_bits(" + val(from) + ")";
        [[fallthrough]];
    default:
        unsupported(&i);
    }
}

// Does a value of this type fill only a part of its word in memory?
// TRLC-LINKS: REQ-TC-1641
bool Lower::isNarrow(Type *t) const { return t->isIntegerTy() && t->getIntegerBitWidth() < 32; }

// TRLC-LINKS: REQ-TC-1641
Lower::Place Lower::place(Value *pointer, Instruction &access) {
    APInt offset(32, 0);
    auto *base = pointer;
    // One step keeps the object's address in its register and the offset in the instruction. A
    // bit-field may take several steps down to its word.
    if (auto *g = dyn_cast<GEPOperator>(pointer); g && g->accumulateConstantOffset(dl, offset))
        base = g->getPointerOperand();
    else
        offset = 0; // it may hold the constant part of a variable offset
    if (offset.urem(wordBytes)) {
        offset = 0;
        base = pointer->stripAndAccumulateConstantOffsets(dl, offset, true);
    }
    auto *t = getLoadStoreType(&access);
    unsigned byte = offset.urem(wordBytes);
    if (byte && (!isNarrow(t) || byte * 8 + t->getIntegerBitWidth() > 32))
        unsupported(&access, "an access across two words");
    auto words = to_string((offset.getSExtValue() - byte) / wordBytes);
    string cast = string("(") + (access.isVolatile() ? "volatile " : "") + type(t) + "*)";
    if (words == "0")
        return {"*" + cast + pointerTo(base), byte};
    bool isWord = dl.getTypeStoreSize(t) <= wordBytes; // the index of an array counts elements
    return {isWord ? "(" + cast + pointerTo(base) + ")[" + words + "]" : "*" + cast + "(" + pointerTo(base) + "+" + words + ")", byte};
}

// TRLC-LINKS: REQ-TC-1641
string Lower::load(LoadInst &i) {
    auto [word, byte] = place(i.getPointerOperand(), i);
    if (!isNarrow(i.getType()))
        return word;
    return masked(i.getType(), byte ? word + ">>" + to_string(byte * 8) : word);
}

// A bit-field shares its word: write it between the bits that are there.
// TRLC-LINKS: REQ-TC-1641
string Lower::store(StoreInst &i) {
    auto *value = i.getValueOperand();
    auto [word, byte] = place(i.getPointerOperand(), i);
    if (!isNarrow(value->getType()))
        return word + "=" + val(value);
    auto shift = to_string(byte * 8);
    uint64_t bits = dl.getTypeStoreSizeInBits(value->getType());
    uint32_t mask = ((uint64_t(1) << bits) - 1) << (byte * 8);
    return word + "=" + word + "&" + to_string(~mask) + "u|" + val(value) + "<<" + shift;
}

// TRLC-LINKS: REQ-TC-1641
string Lower::overflow(ExtractValueInst &i) {
    auto *c = dyn_cast<WithOverflowInst>(i.getAggregateOperand());
    if (!c || !c->getLHS()->getType()->isIntegerTy(32))
        unsupported(&i, "a value made of several parts");
    auto plain = [&](int n) { return val(c->getArgOperand(n)); };
    auto asNumber = [&](int n) { return asSigned(c->getArgOperand(n)); };
    if (i.getIndices()[0] == 0)
        return plain(0) + (c->getBinaryOp() == Instruction::Add ? "+" : c->getBinaryOp() == Instruction::Sub ? " - " : "*") + plain(1);
    auto name = c->getCalledFunction()->getName();
    auto *o = find_if(overflows, [&](const Idiom &o) { return name.starts_with(o.name); });
    return expand(o->text, plain, asNumber);
}

// Clears or fills bytes that do not begin or end with a word: what is left beside bit-fields.
// TRLC-LINKS: REQ-TC-1641
string Lower::fillBytes(MemSetInst &i, uint64_t length) {
    APInt offset(32, 0);
    auto *base = i.getDest()->stripAndAccumulateConstantOffsets(dl, offset, true);
    auto at = offset.getSExtValue();
    auto value = val(i.getValue()) + "*16843009u";
    string s;
    while (length) {
        unsigned first = at & (wordBytes - 1);
        auto count = std::min<uint64_t>(length, wordBytes - first);
        uint32_t mask = maskTrailingOnes<uint32_t>(count * 8) << (first * 8);
        auto word = string("((") + (i.isVolatile() ? "volatile " : "") + "unsigned*)" + val(base) + ")[" +
                    to_string((at - first) / wordBytes) + "]";
        s += (s.empty() ? "" : ";\n") + word + "=" + word + "&" + to_string(~mask) + "u|" + value + "&" + to_string(mask) + "u";
        at += count;
        length -= count;
    }
    return s;
}

// Clang copies and clears whole objects. The library's functions count words, and they may read
// or write a word twice, which a volatile object must not see.
// TRLC-LINKS: REQ-TC-1641
string Lower::memory(MemIntrinsic &i) {
    auto *set = dyn_cast<MemSetInst>(&i);
    auto *length = dyn_cast<ConstantInt>(i.getLength());
    if (length && length->getZExtValue() % wordBytes) {
        if (!set)
            unsupported(&i, "a copy of a part of a word");
        return fillBytes(*set, length->getZExtValue());
    }
    auto words = length ? to_string(length->getZExtValue() / wordBytes) + "u" : val(i.getLength()) + "/4u";
    auto to = val(i.getDest()), from = set ? val(set->getValue()) + "*16843009u" : val(i.getArgOperand(1));
    if (i.isVolatile())
        return "for(unsigned _i=0;_i<" + words + ";++_i)((volatile unsigned*)" + to + ")[_i]=" +
               (set ? from : "((volatile unsigned*)" + from + ")[_i]");
    return string(set ? "memset(" : isa<MemMoveInst>(i) ? "memmove(" : "memcpy(") + to + "," + from + "," + words + ")";
}

// TRLC-LINKS: REQ-TC-1641
string Lower::intrinsic(CallInst &c) {
    if (auto *m = dyn_cast<MemIntrinsic>(&c))
        return memory(*m);
    if (isa<WithOverflowInst>(c))
        return ""; // overflow() computes both results where they are used
    auto base = Intrinsic::getBaseName(c.getIntrinsicID());
    auto *i = find_if(intrinsics, [&](const Idiom &i) { return base == i.name; });
    if (i == std::end(intrinsics))
        unsupported(&c);
    auto *t = c.arg_empty() ? c.getType() : c.getArgOperand(0)->getType();
    auto text = onBits(i->text, t->isIntegerTy() ? t->getIntegerBitWidth() : 32);
    if (!text)
        unsupported(&c, "this operation on other than 32 bits");
    return masked(c.getType(), expand(*text, [&](int n) { return val(c.getArgOperand(n)); },
                                      [&](int n) { return asSigned(c.getArgOperand(n)); }));
}

// TRLC-LINKS: REQ-TC-1641
string Lower::arguments(CallInst &c) {
    string s;
    for (auto &a : c.args()) {
        unsigned n = a.getOperandNo();
        s += n ? "," : "(";
        s += c.isByValArgument(n) ? "(unsigned)" + name(&c) + "_" + to_string(n) : val(a);
    }
    return c.arg_empty() ? "()" : s + ")";
}

// TRLC-LINKS: REQ-TC-1641
string Lower::call(CallInst &c) {
    if (c.isInlineAsm())
        return inlineAsm(c);
    auto *f = c.getCalledFunction();
    if (f && f->isIntrinsic())
        return intrinsic(c);
    if (f && f->getFunctionType() == c.getFunctionType()) {
        if (isMarker(*f))
            return val(c.getArgOperand(0));
        return name(f) + arguments(c);
    }
    auto *t = c.getFunctionType();
    string pointer = "((" + type(c.getType()) + "(*)(";
    for (auto *p : t->params())
        pointer += type(p) + (p == t->params().back() ? "" : ",");
    return pointer + (t->isVarArg() ? ",..." : "") + "))" + val(c.getCalledOperand()) + ")" + arguments(c);
}

namespace {
// TRLC-LINKS: REQ-TC-1641
void printEscapedC(StringRef text, raw_ostream &out) {
    for (char c : text) {
        if (c == '"' || c == '\\')
            out << '\\';
        if (c == '\n')
            out << "\\n";
        else
            out << c;
    }
}

// Clang writes operand n as $n or ${n:F}, sharc-cc reads %n or %Fn.
// TRLC-LINKS: REQ-TC-1641
string templateText(StringRef text) {
    string s;
    while (!text.empty()) {
        if (text.consume_front("$$"))
            s += '$';
        else if (text.consume_front("${")) {
            auto [number, modifier] = text.take_until([](char c) { return c == '}'; }).split(':');
            s += "%" + modifier.str() + number.str();
            text = text.drop_until([](char c) { return c == '}'; }).drop_front();
        } else if (text.consume_front("$"))
            s += '%';
        else {
            s += text.front() == '%' ? "%%" : string(1, text.front());
            text = text.drop_front();
        }
    }
    return s;
}
} // namespace

// The statements of an asm: registers in, one register out. The carrier's register names mean
// nothing here, so Clang refuses an asm that names a changed register.
// TRLC-LINKS: REQ-TC-1641
string Lower::inlineAsm(CallInst &c) {
    auto *a = cast<InlineAsm>(c.getCalledOperand());
    string before, inputs, result, clobbers;
    unsigned n = 0;
    for (auto &constraint : a->ParseConstraints()) {
        StringRef code = constraint.Codes[0];
        bool isRegister = code == "r" && constraint.Codes.size() == 1 && !constraint.isIndirect;
        if (constraint.Type == InlineAsm::isClobber)
            clobbers += code == "{memory}" ? "\"memory\"" : "";
        else if (constraint.Type == InlineAsm::isOutput && isRegister && result.empty())
            result = "\"=r\"(" + name(&c) + ")";
        else if (constraint.Type == InlineAsm::isInput && isRegister)
            inputs += (inputs.empty() ? "" : ",") + ("\"r\"(" + val(c.getArgOperand(n++)) + ")");
        else if (constraint.Type == InlineAsm::isInput && code == "0") {
            before = name(&c) + "=" + val(c.getArgOperand(n++)) + ";";
            result = "\"+r\"(" + name(&c) + ")";
        } else
            unsupported(&c, "asm takes register operands (\"r\") and gives one result (\"=r\" or \"+r\")");
    }
    string s;
    raw_string_ostream text(s);
    text << before << "asm " << (a->hasSideEffects() ? "volatile" : "") << "(\"";
    printEscapedC(templateText(a->getAsmString()), text);
    text << "\" : " << result << " : " << inputs << " : " << clobbers << ")";
    text.flush();
    return s;
}

// TRLC-LINKS: REQ-TC-1641
string Lower::expression(Instruction &i) {
    if (auto *c = dyn_cast<CallInst>(&i))
        return call(*c);
    if (auto *g = dyn_cast<GEPOperator>(&i))
        return step(*g);
    if (auto *c = dyn_cast<CmpInst>(&i))
        return compare(*c);
    if (auto *b = dyn_cast<BinaryOperator>(&i))
        return binary(*b);
    if (auto *c = dyn_cast<CastInst>(&i))
        return convert(*c);
    if (auto *l = dyn_cast<LoadInst>(&i); l && !l->isAtomic())
        return load(*l);
    if (auto *s = dyn_cast<StoreInst>(&i); s && !s->isAtomic())
        return store(*s);
    if (auto *e = dyn_cast<ExtractValueInst>(&i))
        return overflow(*e);
    if (isa<SelectInst>(i))
        return val(i.getOperand(0)) + "?" + val(i.getOperand(1)) + ":" + val(i.getOperand(2));
    if (i.getOpcode() == Instruction::FNeg)
        return "-" + val(i.getOperand(0));
    if (isa<FreezeInst>(i))
        return val(i.getOperand(0));
    unsupported(&i, i.isAtomic() ? "atomic operations" : "");
}
} // namespace sharc
