// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
// Names, types, constants and addresses in the generated C.
#include "lower.h"
#include <llvm/Demangle/Demangle.h>
#include <llvm/IR/GetElementPtrTypeIterator.h>
#include <llvm/IR/PatternMatch.h>

using namespace llvm;
using std::string, std::to_string;

namespace sharc {
namespace {
// TRLC-LINKS: REQ-TC-1641
bool inIdentifier(char c) { return std::isalnum(static_cast<unsigned char>(c)) || c == '_'; }
// Is this an `unsigned *` in C?
// TRLC-LINKS: REQ-TC-1641
bool isPointer(const Value &v) { return v.getType()->isPointerTy() && isa<GetElementPtrInst, PHINode>(v); }
} // namespace

// TRLC-LINKS: REQ-TC-1641
void unsupported(const Value *v, StringRef why) {
    errs() << "sharc-cxx: unsupported: " << (why.empty() ? "this operation has no lowering" : why) << '\n';
    if (auto *i = dyn_cast<Instruction>(v); i && i->getFunction())
        errs() << "  in " << demangle(i->getFunction()->getName().str()) << '\n';
    errs() << "  LLVM IR: " << *v << '\n';
    exit(1);
}

// A local symbol that LLVM named (`table.1`) needs a C name that nothing else has.
// TRLC-LINKS: REQ-TC-1641
void Lower::nameGlobals() {
    for (auto &g : m.global_values())
        globalNames.insert(g.getName());
    for (auto &g : m.global_values()) {
        string s = g.getName().str();
        if (g.isDeclaration() && g.getName().contains("St11align_val_t"))
            unsupported(&g, "new or delete of an over-aligned type");
        bool plain = all_of(s, inIdentifier);
        if (!plain || s == "restrict") {
            if (!g.hasLocalLinkage() && !g.isDeclaration() && !s.starts_with("llvm."))
                unsupported(&g, "this name is not a C identifier");
            for (auto &c : s)
                c = inIdentifier(c) ? c : '_';
            while (!globalNames.insert(s).second)
                s += '_';
        }
        names[&g] = s;
    }
}

// Local names start with an underscore: the program cannot have such a global name.
// TRLC-LINKS: REQ-TC-1641
string Lower::name(const Value *v) {
    auto [it, fresh] = names.try_emplace(v);
    if (fresh)
        it->second = "_v" + to_string(names.size());
    return it->second;
}

// TRLC-LINKS: REQ-TC-1641
string Lower::type(Type *t, bool isSigned) const {
    if (t->isVoidTy())
        return "void";
    if (t->isFloatTy())
        return "float";
    if (t->isPointerTy() || (t->isIntegerTy() && t->getIntegerBitWidth() <= 32))
        return isSigned ? "int" : "unsigned";
    if (t->isIntegerTy() && t->getIntegerBitWidth() <= 64)
        return isSigned ? "long long" : "unsigned long long";
    errs() << "sharc-cxx: unsupported type: " << *t << '\n';
    exit(1);
}

// Clears the bits above an integer's width.
// TRLC-LINKS: REQ-TC-1641
string Lower::masked(Type *t, const string &text) const {
    if (!t->isIntegerTy() || t->isIntegerTy(32) || t->isIntegerTy(64))
        return text;
    auto mask = cast<IntegerType>(t)->getBitMask();
    return "(" + text + ")&" + to_string(mask) + (mask >> 32 ? "ull" : "u");
}

// TRLC-LINKS: REQ-TC-1641
string Lower::asSigned(Value *v) {
    if (counters.contains(v))
        return name(v);
    auto *t = v->getType();
    auto cast = "(" + type(t, true) + ")";
    unsigned width = t->isIntegerTy() ? t->getIntegerBitWidth() : 32, unused = (width <= 32 ? 32 : 64) - width;
    if (!unused)
        return "(" + cast + val(v) + ")";
    auto shift = to_string(unused);
    return "(" + cast + "(" + val(v) + "<<" + shift + ")>>" + shift + ")";
}

// TRLC-LINKS: REQ-TC-1641
string Lower::constantFloat(const ConstantFP &f) const {
    if (!f.getType()->isFloatTy())
        unsupported(&f, "only 32-bit floating point");
    auto &value = f.getValueAPF();
    if (!value.isFinite())
        return "_float(" + to_string(value.bitcastToAPInt().getZExtValue()) + "u)";
    char text[32];
    std::snprintf(text, sizeof text, "(%.9ef)", value.convertToFloat());
    return text;
}

// TRLC-LINKS: REQ-TC-1641
string Lower::constantAddress(ConstantExpr &c) {
    if (auto *g = dyn_cast<GEPOperator>(&c)) {
        APInt offset(32, 0);
        auto *object = dyn_cast<GlobalVariable>(g->stripAndAccumulateConstantOffsets(dl, offset, true));
        if (object && offset.srem(wordBytes) == 0) // a constant in C
            return "((unsigned)&" + name(object) + "[" + to_string(offset.getSExtValue() / wordBytes) + "])";
        return "((unsigned)(" + step(*g) + "))";
    }
    auto *from = c.getOperand(0);
    // The program's own addresses are behind markers. What is left is LLVM's, in bytes: a
    // member of an object at address zero (offsetof), or an entry of a virtual table.
    if (auto *bytes = dyn_cast<ConstantInt>(from); bytes && c.getOpcode() == Instruction::IntToPtr) {
        if (bytes->getSExtValue() % wordBytes)
            unsupported(&c, "an address inside a word");
        return to_string(uint32_t(bytes->getSExtValue() / wordBytes)) + "u";
    }
    if (c.isCast())
        return val(from);
    unsupported(&c, "arithmetic on the address of an object");
}

// TRLC-LINKS: REQ-TC-1641
string Lower::val(Value *v) {
    if (auto *cmp = dyn_cast<CmpInst>(v); cmp && cmp->hasOneUse())
        return "(" + compare(*cmp) + ")";
    if (auto *a = dyn_cast<GlobalAlias>(v))
        return val(a->getAliasee());
    if (isa<GlobalValue>(v))
        return "((unsigned)&" + name(v) + ")";
    if (auto *i = dyn_cast<ConstantInt>(v); i && i->getBitWidth() <= 64)
        return to_string(i->getZExtValue()) + (i->getBitWidth() > 32 ? "ull" : "u");
    if (auto *f = dyn_cast<ConstantFP>(v))
        return constantFloat(*f);
    if (isa<ConstantPointerNull, UndefValue>(v))
        return "0u";
    if (auto *c = dyn_cast<ConstantExpr>(v))
        return constantAddress(*c);
    if (isa<Constant>(v))
        unsupported(v, "a constant of this kind");
    return counters.contains(v) || isPointer(*v) ? "((unsigned)" + name(v) + ")" : name(v);
}

// The type of a local variable.
// TRLC-LINKS: REQ-TC-1641
string Lower::localType(const Value &v) const { return isPointer(v) ? "unsigned *" : type(v.getType(), counters.contains(&v)); }

// Value `v` in the type of local variable `like`.
// TRLC-LINKS: REQ-TC-1641
string Lower::local(Value *v, const Value &like) { return isPointer(like) ? pointerTo(v) : counters.contains(&like) ? asSigned(v) : val(v); }

// An address as an `unsigned *`.
// TRLC-LINKS: REQ-TC-1641
string Lower::pointerTo(Value *v) {
    if (isPointer(*v) || (isa<GlobalVariable>(v) && cast<GlobalVariable>(v)->getSection() != ".pmdata"))
        return name(v);
    return "((unsigned*)" + val(v) + ")";
}

// An index as 32 bits. LLVM extends a narrower one by its sign.
// TRLC-LINKS: REQ-TC-1641
string Lower::asWord(Value *index) {
    if (counters.contains(index))
        return name(index);
    unsigned width = index->getType()->getIntegerBitWidth();
    return width == 32 ? val(index) : "((unsigned)" + (width > 32 ? val(index) : asSigned(index)) + ")";
}

// Adds `index * bytes`. A byte offset that is a multiple of four converts term by term. So does
// one that LLVM made with a shift or a product that cannot wrap. The others only add up to
// whole words.
// TRLC-LINKS: REQ-TC-1641
void Lower::addTerm(Index &at, Value *index, int64_t bytes) {
    using namespace PatternMatch;
    Value *count;
    uint64_t by;
    bool whole = index->getType()->isIntegerTy(32);
    if (bytes == wordBytes)
        at.words += "+" + asWord(index);
    else if (bytes % wordBytes == 0)
        at.words += "+" + asWord(index) + "*" + to_string(int32_t(bytes / wordBytes));
    else if (whole && bytes == 1 && match(index, m_NSWShl(m_Value(count), m_ConstantInt(by))) && by >= 2)
        at.words += "+(" + val(count) + "<<" + to_string(by - 2) + "u)";
    else if (whole && bytes == 1 && match(index, m_NSWMul(m_Value(count), m_ConstantInt(by))) && by % wordBytes == 0)
        at.words += "+" + val(count) + "*" + to_string(uint32_t(int32_t(by) / wordBytes)) + "u";
    else
        at.bytes += "+" + asWord(index) + "*" + to_string(uint32_t(bytes)) + "u";
}

// The result is an `unsigned *`.
// TRLC-LINKS: REQ-TC-1641
string Lower::step(GEPOperator &g) {
    int64_t offset = 0;
    Index at;
    for (auto step = gep_type_begin(g), end = gep_type_end(g); step != end; ++step) {
        auto *index = step.getOperand();
        auto *field = dyn_cast<ConstantInt>(index);
        if (auto *record = step.getStructTypeOrNull())
            offset += dl.getStructLayout(record)->getElementOffset(field->getZExtValue());
        else if (int64_t size = dl.getTypeAllocSize(step.getIndexedType()); field)
            offset += field->getSExtValue() * size;
        else
            addTerm(at, index, size);
    }
    string s = pointerTo(g.getPointerOperand()) + at.words;
    if (!at.bytes.empty())
        s += "+((int)(" + to_string(offset) + at.bytes + ")>>2)";
    else if (offset % wordBytes)
        unsupported(&g, "an address inside a word");
    else if (offset)
        s += "+(" + to_string(offset / wordBytes) + ")";
    return s;
}

// TRLC-LINKS: REQ-TC-1641
void Lower::fillInteger(std::vector<Word> &words, uint64_t offset, const APInt &value) {
    for (unsigned bit = 0; bit < value.getBitWidth(); bit += 8) {
        uint64_t at = offset + bit / 8;
        unsigned count = std::min(8u, value.getBitWidth() - bit);
        words.at(at / wordBytes).bits |= uint32_t(value.extractBitsAsZExtValue(count, bit)) << (at % wordBytes * 8);
    }
}

// Writes constant `c` at byte `offset`, as it lies in LLVM's memory.
// TRLC-LINKS: REQ-TC-1641
void Lower::fill(std::vector<Word> &words, uint64_t offset, Constant *c) {
    auto *t = c->getType();
    if (c->isNullValue() || isa<UndefValue>(c))
        return;
    if (auto *i = dyn_cast<ConstantInt>(c))
        return fillInteger(words, offset, i->getValue());
    if (auto *f = dyn_cast<ConstantFP>(c))
        return fillInteger(words, offset, f->getValueAPF().bitcastToAPInt());
    if (auto *record = dyn_cast<StructType>(t)) {
        for (unsigned i = 0; i < record->getNumElements(); ++i)
            fill(words, offset + dl.getStructLayout(record)->getElementOffset(i), c->getAggregateElement(i));
    } else if (auto *array = dyn_cast<ArrayType>(t)) {
        uint64_t size = dl.getTypeAllocSize(array->getElementType());
        for (uint64_t i = 0; i < array->getNumElements(); ++i)
            fill(words, offset + i * size, c->getAggregateElement(i));
    } else if (offset % wordBytes == 0 && dl.getTypeStoreSize(t) == wordBytes)
        words.at(offset / wordBytes).address = val(c);
    else
        unsupported(c, "an initializer of this kind");
}

// TRLC-LINKS: REQ-TC-1641
void Lower::initializer(Constant *c) {
    std::vector<Word> words((dl.getTypeAllocSize(c->getType()) + wordBytes - 1) / wordBytes);
    fill(words, 0, c);
    while (words.size() > 1 && !words.back().bits && words.back().address.empty())
        words.pop_back();
    out << "={";
    for (auto &w : words)
        out << (w.address.empty() ? to_string(w.bits) + "u" : w.address) << ',';
    out << '}';
}
} // namespace sharc
