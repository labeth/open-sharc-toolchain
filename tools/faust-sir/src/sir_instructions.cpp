// ENGMODEL-OWNER-UNIT: FU-TC-FAUST-SIR
/************************************************************************
    FAUST compiler: SIR backend (sharc-cc's typed SSA IR, open-sharc-toolchain)
    Copyright (C) 2026 the open-sharc-toolchain authors
    ---------------------------------------------------------------------
    This program is free software; you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation; either version 3 of the License, or
    (at your option) any later version.

    This program is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.
 ************************************************************************/
// SPDX-License-Identifier: GPL-3.0-or-later

#include "sir_instructions.hh"

#include "binop.hh"
#include "global.hh"
// after global.hh: the FIR printer needs gGlobal and xfloat
#include "floats.hh"
#include "fir_instructions.hh"

using namespace std;

// ---- types ---------------------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
string sirType(Typed::VarType t)
{
    switch (t) {
        case Typed::kInt32:
        case Typed::kBool:
            return "i32";
        case Typed::kInt64:
            return "i64";
        case Typed::kFloat:
            return "f32";
        case Typed::kFloatMacro:
            // FAUSTFLOAT is float (-single only, see SirCodeContainer::createContainer)
            return "f32";
        case Typed::kDouble:
            return "f64";
        case Typed::kVoid:
            return "";
        default:
            if (isPtrType(t) || t == Typed::kObj_ptr || t == Typed::kVoid_ptr ||
                t == Typed::kSound_ptr || t == Typed::kUint_ptr) {
                return "ptr.dm";
            }
            SirInstVisitor::unsupported("the type " + Typed::gTypeString[t]);
    }
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
string sirType(Typed* t)
{
    if (auto* n = dynamic_cast<NamedTyped*>(t)) {
        return sirType(n->fType);
    }
    if (dynamic_cast<ArrayTyped*>(t)) {
        return "ptr.dm";
    }
    if (dynamic_cast<StructTyped*>(t)) {
        SirInstVisitor::unsupported("struct-typed values");
    }
    return sirType(t->getType());
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
int sirWords(Typed* t)
{
    if (auto* n = dynamic_cast<NamedTyped*>(t)) {
        return sirWords(n->fType);
    }
    if (auto* a = dynamic_cast<ArrayTyped*>(t)) {
        return a->fSize == 0 ? 1 : a->fSize * sirWords(a->fType);
    }
    if (auto* s = dynamic_cast<StructTyped*>(t)) {
        int w = 0;
        for (auto* f : s->fFields) {
            w += sirWords(f);
        }
        return w;
    }
    string ty = sirType(t->getType());
    return (ty == "i64" || ty == "f64") ? 2 : 1;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151, REQ-TC-363
int SirLayout::words(const string& f) const
{
    int g = guard(f);
    return sirWords(fType.at(f)) + (g > 0 ? g + 1 : 0);
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151, REQ-TC-363
void SirLayout::place()
{
    fWords = 0;
    for (auto& f : fOrder) {
        fOffset[f] = fWords;
        fWords += words(f);
    }
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
Typed* sirElem(Typed* t)
{
    if (auto* n = dynamic_cast<NamedTyped*>(t)) {
        return sirElem(n->fType);
    }
    if (auto* a = dynamic_cast<ArrayTyped*>(t)) {
        return a->fType;
    }
    Typed::VarType vt = t->getType();
    if (isPtrType(vt) && vt != Typed::kObj_ptr && vt != Typed::kVoid_ptr) {
        return IB::genBasicTyped(Typed::getTypeFromPtr(vt));
    }
    return nullptr;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
bool sirIsArray(Typed* t)
{
    if (auto* n = dynamic_cast<NamedTyped*>(t)) {
        return sirIsArray(n->fType);
    }
    auto* a = dynamic_cast<ArrayTyped*>(t);
    return a && a->fSize > 0;
}

// ---- module --------------------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-055, REQ-TC-151, REQ-TC-478
string SirModule::str(const string& s)
{
    auto it = fStrings.find(s);
    if (it != fStrings.end()) {
        return it->second;
    }
    string sym = "__sir_str" + to_string(fStrings.size());
    stringstream g;
    g << "global @" << sym << ": dm " << s.size() + 1 << " = [";
    for (unsigned char c : s) {
        g << (unsigned)c << ", ";
    }
    g << "0] const";
    fGlobals.push_back(g.str());
    fStrings[s] = sym;
    return sym;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151, REQ-TC-478
string SirModule::text() const
{
    stringstream o;
    for (auto& h : fHeader) {
        o << "; " << h << "\n";
    }
    for (auto& e : fExterns) {
        if (!fDefined.count(e.first)) {
            o << e.second << "\n";
        }
    }
    for (auto& g : fGlobals) {
        o << g << "\n";
    }
    for (auto& f : fFuncs) {
        o << f;
    }
    return o.str();
}

// ---- emission helpers ----------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::def(const string& ty, const string& text)
{
    SirVal r{fNext++, ty};
    fBlocks[fCur].fLines.push_back(v(r) + ": " + ty + " = " + text);
    return r;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::line(const string& text)
{
    fBlocks[fCur].fLines.push_back(text);
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
int SirInstVisitor::newBlock()
{
    fBlocks.push_back(Block());
    return int(fBlocks.size()) - 1;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::term(const string& t)
{
    if (terminated()) {
        return;
    }
    fBlocks[fCur].fTerm = t;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::param(int b, const string& ty)
{
    SirVal r{fNext++, ty};
    fBlocks[b].fParams.push_back(v(r) + ": " + ty);
    return r;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::slot(int words)
{
    SirVal r{fNext++, "ptr.dm"};
    fSlots.push_back(v(r) + ": ptr.dm = stack " + to_string(words));
    return r;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::ci(int32_t n)
{
    return def("i32", "const " + to_string(n));
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::cl(int64_t n)
{
    return def("i64", "const " + to_string(n));
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::cf(float f)
{
    uint32_t bits;
    memcpy(&bits, &f, 4);
    return def("f32", "const " + to_string(bits));
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::cd(double d)
{
    uint64_t bits;
    memcpy(&bits, &d, 8);
    return def("f64", "const " + to_string((int64_t)bits));
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::asInt(const SirVal& x)
{
    return x.ty == "i1" ? def("i32", "conv " + v(x)) : x;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::asCond(const SirVal& x)
{
    if (x.ty == "i1") {
        return x;
    }
    SirVal zero;
    if (x.ty == "i32") {
        zero = ci(0);
    } else if (x.ty == "i64") {
        zero = cl(0);
    } else if (x.ty == "f32") {
        zero = cf(0.0f);
    } else if (x.ty == "f64") {
        zero = cd(0.0);
    } else {
        unsupported("a condition of type " + x.ty);
    }
    // C's truth value: x != 0 (true for NaN, as SIR's cmp.ne)
    return def("i1", "cmp.ne " + v(x) + ", " + v(zero));
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::convert(const SirVal& x0, const string& ty)
{
    SirVal x = x0;
    if (x.ty == ty || ty.empty()) {
        return x;
    }
    if (ty == "i1") {
        return asCond(x);
    }
    x = asInt(x);
    if (x.ty == ty) {
        return x;
    }
    if (x.ty == "ptr.dm" || ty == "ptr.dm") {
        // no types: Faust takes the size of the machine it runs on for a pointer's
        unsupported("a conversion between a pointer and a number");
    }
    // C conversions: int <-> float (truncation toward zero), widening and narrowing.
    return def(ty, "conv " + v(x));
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::eval(ValueInst* inst)
{
    fVal = SirVal();
    inst->accept(this);
    if (!fVal.ok()) {
        unsupported("an expression without a value");
    }
    return fVal;
}

// ---- variables -----------------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVar* SirInstVisitor::lookup(const string& name)
{
    for (auto it = fScopes.rbegin(); it != fScopes.rend(); ++it) {
        auto f = it->find(name);
        if (f != it->end()) {
            return &f->second;
        }
    }
    return nullptr;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::declare(const string& name, const SirVar& var)
{
    fScopes.back()[name] = var;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::dspPtr()
{
    SirVar* d = lookup("dsp");
    if (!d) {
        unsupported("a struct field outside a method");
    }
    SirVal s{d->fSlot, "ptr.dm"};
    return def("ptr.dm", "load " + v(s));
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::varBase(const string& name, SirVar* var)
{
    switch (var->fKind) {
        case SirVar::kSlot:
            return SirVal{var->fSlot, "ptr.dm"};
        case SirVar::kField: {
            SirVal d = dspPtr();
            if (var->fOffset == 0) {
                return d;
            }
            SirVal o = ci(var->fOffset);
            return def("ptr.dm", "ptradd " + v(d) + ", " + v(o));
        }
        case SirVar::kGlobal:
            return def("ptr.dm", "addr @" + var->fSym);
    }
    unsupported("variable " + name);
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::address(Address* a, Typed** ty)
{
    if (auto* n = dynamic_cast<NamedAddress*>(a)) {
        SirVar* var = nullptr;
        SirVar  field;
        if (n->isStruct()) {
            if (!fStruct || !fStruct->fOffset.count(n->fName)) {
                unsupported("the struct field " + n->fName);
            }
            field.fKind   = SirVar::kField;
            field.fOffset = fStruct->fOffset[n->fName];
            field.fType   = fStruct->fType[n->fName];
            var           = &field;
        } else if (n->isStaticStruct() || (n->getAccess() & Address::kGlobal)) {
            auto g = fModule->fGlobalVars.find(n->fName);
            if (g == fModule->fGlobalVars.end()) {
                unsupported("the global " + n->fName);
            }
            var = &g->second;
        } else {
            var = lookup(n->fName);
            if (!var) {
                unsupported("the undeclared variable " + n->fName);
            }
        }
        *ty = var->fType;
        return varBase(n->fName, var);
    }
    if (auto* x = dynamic_cast<IndexedAddress*>(a)) {
        Typed* t    = nullptr;
        SirVal base = address(x->fAddress, &t);
        // a field of an interleaved lane pair: its words are 2 apart (sir_lanes.hh)
        auto*  fn     = dynamic_cast<NamedAddress*>(x->fAddress);
        int    stride = fn && fn->isStruct() && fStruct ? fStruct->stride(fn->fName) : 1;
        for (ValueInst* index : x->fIndices) {
            if (isStructType(x->getName())) {
                unsupported("indexed struct types");
            }
            if (!sirIsArray(t)) {
                // a pointer variable: its value is the base
                base = def("ptr.dm", "load " + v(base));
            }
            Typed* e = sirElem(t);
            if (!e) {
                unsupported("indexing a value that is neither an array nor a pointer");
            }
            int words = sirWords(e) * stride;
            if (auto* k = dynamic_cast<Int32NumInst*>(index)) {
                if (k->fNum != 0) {
                    SirVal o = ci(k->fNum * words);
                    base     = def("ptr.dm", "ptradd " + v(base) + ", " + v(o));
                }
            } else {
                SirVal i = convert(eval(index), "i32");
                fIndex   = i;
                if (words != 1) {
                    SirVal w = ci(words);
                    i        = def("i32", "mul " + v(i) + ", " + v(w));
                }
                base = def("ptr.dm", "ptradd " + v(base) + ", " + v(i));
            }
            t = e;
        }
        *ty = t;
        return base;
    }
    unsupported("this address form");
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::load(Address* a)
{
    Typed* t    = nullptr;
    SirVal addr = address(a, &t);
    if (sirIsArray(t)) {
        return addr;  // an array used as a value is its address (C's array decay)
    }
    string ty = sirType(t);
    return def(ty, "load " + v(addr));
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::store(Address* a, const SirVal& x)
{
    Typed* t    = nullptr;
    SirVal addr = address(a, &t);
    SirVal y    = convert(x, sirType(t));
    line("store " + v(addr) + ", " + v(y));
    mirror(a, y);
}

// A store into a mirrored ring (SirLayout::fGuard) also stores into word LEN + min(i, GUARD)
// of the field: the guard word of index i below GUARD, else the scratch word after the guard.
// The guard words then repeat the line's first GUARD words, as the `ring` fact promises.
// TRLC-LINKS: REQ-TC-363
void SirInstVisitor::mirror(Address* a, const SirVal& y)
{
    auto* x  = dynamic_cast<IndexedAddress*>(a);
    auto* fn = x ? dynamic_cast<NamedAddress*>(x->fAddress) : nullptr;
    if (!fn || !fn->isStruct() || !fStruct || x->fIndices.size() != 1) {
        return;
    }
    int g = fStruct->guard(fn->fName);
    if (g == 0) {
        return;
    }
    if (!fMirrorEach) {
        fToMirror.insert(fn->fName);
        return;
    }
    int    len = dynamic_cast<ArrayTyped*>(fStruct->fType.at(fn->fName))->fSize;
    Typed* t   = nullptr;
    SirVal p   = address(fn, &t);
    if (auto* k = dynamic_cast<Int32NumInst*>(x->fIndices[0])) {
        p = def("ptr.dm", "ptradd " + v(p) + ", " + v(ci(len + std::min(k->fNum, g))));
    } else {
        SirVal i  = fIndex;
        SirVal mn = def("i32", "min " + v(i) + ", " + v(ci(g)));
        p         = def("ptr.dm", "ptradd " + v(p) + ", " + v(ci(len)));
        p         = def("ptr.dm", "ptradd " + v(p) + ", " + v(mn));
    }
    line("store " + v(p) + ", " + v(y));
}

// Copies the first GUARD words of each ring this function stored into to its guard words.
// TRLC-LINKS: REQ-TC-363
void SirInstVisitor::remirror()
{
    for (auto& f : fToMirror) {
        auto*  arr = dynamic_cast<ArrayTyped*>(fStruct->fType.at(f));
        string ty  = sirType(sirElem(arr));
        SirVar field;
        field.fKind   = SirVar::kField;
        field.fOffset = fStruct->fOffset.at(f);
        for (int j = 0; j < fStruct->guard(f); j++) {
            SirVal b    = varBase(f, &field);
            SirVal from = def("ptr.dm", "ptradd " + v(b) + ", " + v(ci(j)));
            SirVal x    = def(ty, "load " + v(from));
            SirVal to   = def("ptr.dm", "ptradd " + v(b) + ", " + v(ci(arr->fSize + j)));
            line("store " + v(to) + ", " + v(x));
        }
    }
}

// ---- expressions ---------------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(LoadVarInst* inst)
{
    fVal = load(inst->fAddress);
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(LoadVarAddressInst* inst)
{
    Typed* t = nullptr;
    fVal     = address(inst->fAddress, &t);
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(TeeVarInst* inst)
{
    SirVal x = eval(inst->fValue);
    store(inst->fAddress, x);
    fVal = x;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(MinusInst* inst)
{
    SirVal x = asInt(eval(inst->fInst));
    fVal     = def(x.ty, "neg " + v(x));
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
static const char* sirCond(int op)
{
    switch (op) {
        case kGT:
            return "gt";
        case kLT:
            return "lt";
        case kGE:
            return "ge";
        case kLE:
            return "le";
        case kEQ:
            return "eq";
        case kNE:
            return "ne";
        default:
            return nullptr;
    }
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::binop(int op, SirVal a, SirVal b)
{
    a = asInt(a);
    b = asInt(b);
    // C's usual arithmetic conversions (the FIR is typed; this only guards mixed operands)
    if (a.ty != b.ty && !isShiftOpcode(op)) {
        auto rank = [](const string& t) {
            return t == "f64" ? 4 : t == "f32" ? 3 : t == "i64" ? 2 : 1;
        };
        string t = rank(a.ty) >= rank(b.ty) ? a.ty : b.ty;
        a        = convert(a, t);
        b        = convert(b, t);
    }
    if (const char* c = sirCond(op)) {
        return def("i1", string("cmp.") + c + " " + v(a) + ", " + v(b));
    }
    bool   flt = a.ty == "f32" || a.ty == "f64";
    string o;
    switch (op) {
        case kAdd:
            o = "add";
            break;
        case kSub:
            o = "sub";
            break;
        case kMul:
            o = "mul";
            break;
        case kDiv:
            o = "div";
            break;
        case kRem:
            if (flt) {
                return call(a.ty == "f32" ? "fmodf" : "fmod", {a, b});
            }
            o = "rem";
            break;
        case kLsh:
            o = "shl";
            break;
        case kARsh:
            o = "shr";
            break;
        case kLRsh: {
            // C: (int32_t)((uint32_t)x >> n)
            string u = a.ty == "i64" ? "u64" : "u32";
            SirVal x = def(u, "bitcast " + v(a));
            SirVal s = convert(b, "i32");
            SirVal r = def(u, "shr " + v(x) + ", " + v(s));
            return def(a.ty, "bitcast " + v(r));
        }
        case kAND:
            o = "and";
            break;
        case kOR:
            o = "or";
            break;
        case kXOR:
            o = "xor";
            break;
        default:
            unsupported("binary operator " + to_string(op));
    }
    if (flt && (op == kLsh || op == kARsh || op == kAND || op == kOR || op == kXOR)) {
        unsupported("bit operators on floats");
    }
    if (isShiftOpcode(op)) {
        b = convert(b, "i32");
    }
    return def(a.ty, o + " " + v(a) + ", " + v(b));
}

// The C backend prints a binary expression with the fewest parentheses its priorities allow
// (TextInstVisitor::left/rightArgNeedsParentheses), so the C compiler re-associates what it
// left out: FIR `a + (b + c)` is printed `a + b + c` and computed `(a + b) + c` (so are `*`
// chains; a right operand of another operator of the same priority keeps its parentheses). To
// compute what the C path computes, a binary
// expression is evaluated as C parses its printed text: the printer's operand and operator
// sequence, parsed with left associativity by priority (Faust's priorities order the operators
// it prints without parentheses as C does).
// TRLC-LINKS: REQ-TC-055, REQ-TC-151
static bool cSpecial(int op)
{
    string n = gBinOpTable[op]->fName;
    return n == "==" || n == "!=" || n == "<" || n == ">" || n == "<=" || n == ">=" || n == ">>" ||
           n == "<<" || n == "&" || n == "|" || n == ">>>";
}

// Whether the C printer puts the operand `arg` of `b` in parentheses (or prints it as a unit).
// TRLC-LINKS: REQ-TC-055, REQ-TC-151
static bool cParenthesised(BinopInst* b, ValueInst* arg, bool left)
{
    BinopInst* a = dynamic_cast<BinopInst*>(arg);
    if (!a) {
        return true;  // not a binary expression: a unit
    }
    if (gGlobal->gFullParentheses || cSpecial(b->fOpcode) || cSpecial(a->fOpcode)) {
        return true;  // `>>>` is printed in parentheses of its own
    }
    int p0 = gBinOpTable[b->fOpcode]->fPriority;
    int p1 = gBinOpTable[a->fOpcode]->fPriority;
    if (left) {
        return p0 > p1;
    }
    bool assoc = b->fOpcode == a->fOpcode && gBinOpTable[b->fOpcode]->fAssociativity;
    return !(p0 < p1 || assoc);
}

// The printed operands (units) and operators of `b`, in text order.
// TRLC-LINKS: REQ-TC-055, REQ-TC-151
static void cSequence(BinopInst* b, vector<ValueInst*>& units, vector<int>& ops)
{
    BinopInst* l = dynamic_cast<BinopInst*>(b->fInst1);
    if (cParenthesised(b, b->fInst1, true)) {
        units.push_back(b->fInst1);
    } else {
        cSequence(l, units, ops);
    }
    ops.push_back(b->fOpcode);
    BinopInst* r = dynamic_cast<BinopInst*>(b->fInst2);
    if (cParenthesised(b, b->fInst2, false)) {
        units.push_back(b->fInst2);
    } else {
        cSequence(r, units, ops);
    }
}

// Precedence climbing over units[k..] / ops[k..]: operators of priority >= `min`.
// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::cParse(const vector<ValueInst*>& units, const vector<int>& ops, size_t& k,
                              int min)
{
    SirVal lhs = eval(units[k]);
    while (k < ops.size() && gBinOpTable[ops[k]]->fPriority >= min) {
        int op = ops[k++];
        SirVal rhs = cParse(units, ops, k, gBinOpTable[op]->fPriority + 1);
        lhs        = binop(op, lhs, rhs);
    }
    return lhs;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(BinopInst* inst)
{
    if (cSpecial(inst->fOpcode)) {
        SirVal a = eval(inst->fInst1);
        SirVal b = eval(inst->fInst2);
        fVal     = binop(inst->fOpcode, a, b);
        return;
    }
    vector<ValueInst*> units;
    vector<int>        ops;
    cSequence(inst, units, ops);
    size_t k = 0;
    fVal     = cParse(units, ops, k, 0);
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(::CastInst* inst)
{
    SirVal x = eval(inst->fInst);
    string t = sirType(inst->fType);
    if (t == "ptr.dm" && x.ty == "ptr.dm") {
        fVal = x;
        return;
    }
    fVal = convert(x, t);
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(BitcastInst* inst)
{
    SirVal x = asInt(eval(inst->fInst));
    string t = sirType(inst->fType);
    fVal     = x.ty == t ? x : def(t, "bitcast " + v(x));
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
SirVal SirInstVisitor::call(const string& name0, vector<SirVal> args)
{
    string name = name0;
    // Polymorphic min/max (c_instructions.hh's fPolyMathLibTable): integer ones are the
    // architecture's `min`/`max` (a < b ? a : b, a < b ? b : a), float ones fminf/fmaxf.
    if (name == "min_i" || name == "max_i" || name == "min" || name == "max") {
        if (args.size() == 2 && asInt(args[0]).ty != "f32" && asInt(args[0]).ty != "f64") {
            SirVal a = convert(args[0], "i32");
            SirVal b = convert(args[1], "i32");
            SirVal c = def("i1", "cmp.lt " + v(a) + ", " + v(b));
            bool   mn = name[1] == 'i';
            return def("i32", "select " + v(c) + ", " + v(mn ? a : b) + ", " + v(mn ? b : a));
        }
    }
    if (name == "min_f") name = "fminf";
    if (name == "max_f") name = "fmaxf";
    if (name == "min_") name = "fmin";
    if (name == "max_") name = "fmax";

    auto ft = fModule->fFunTypes.find(name);
    if (ft == fModule->fFunTypes.end()) {
        ft = fModule->fFunTypes.find(name0);
    }
    if (ft == fModule->fFunTypes.end()) {
        unsupported("a call of " + name + " without a prototype");
    }
    FunTyped* f  = ft->second;
    string    rt = sirType(f->fResult);
    stringstream as, sig;
    size_t       i = 0;
    for (auto* p : f->fArgsTypes) {
        if (i >= args.size()) {
            unsupported("a call of " + name + " with too few arguments");
        }
        string pt = sirType(p);
        SirVal a  = convert(args[i], pt);
        as << (i ? ", " : "") << v(a);
        sig << (i ? ", " : "") << pt;
        i++;
    }
    string sym = sirSym(name);
    if (!fModule->fDefined.count(sym)) {
        fModule->fExterns[sym] =
            "extern func @" + sym + "(" + sig.str() + ")" + (rt.empty() ? "" : " -> " + rt);
    }
    string text = "call @" + sym + "(" + as.str() + ")";
    if (rt.empty()) {
        line(text);
        return SirVal();
    }
    return def(rt, text);
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(FunCallInst* inst)
{
    // Table sub-containers: C allocates them with calloc and frees them after the fill; here
    // they are a zeroed stack slot of the function (classInit).
    auto sub = fSubNews.find(inst->fName);
    if (sub != fSubNews.end()) {
        int    words = fModule->fLayouts[sub->second].fWords;
        SirVal s     = slot(words > 0 ? words : 1);
        SirVal z     = ci(0);
        for (int k = 0; k < words; k++) {
            SirVal o = ci(k);
            SirVal p = def("ptr.dm", "ptradd " + v(s) + ", " + v(o));
            line("store " + v(p) + ", " + v(z));
        }
        fVal = s;
        return;
    }
    for (auto& n : fSubNews) {
        if (inst->fName == "delete" + n.second) {
            fVal = SirVal();
            return;
        }
    }
    // A method call (the table fills `instanceInitmydspSIG0(sig0, sample_rate)`) is a plain
    // call of the sub-container's function, as in C.
    vector<SirVal> args;
    for (auto* a : inst->fArgs) {
        args.push_back(eval(a));
    }
    fVal = call(inst->fName, args);
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(Select2Inst* inst)
{
    // C's ?: (lazy): a branch diamond, as cfront lowers it
    SirVal c  = asCond(eval(inst->fCond));
    int    bt = newBlock(), be = newBlock(), bj = newBlock();
    term("cbr " + v(c) + ", bb" + to_string(bt) + "(), bb" + to_string(be) + "()");
    setBlock(bt);
    SirVal a = asInt(eval(inst->fThen));
    int    at = fCur;
    setBlock(be);
    SirVal b  = asInt(eval(inst->fElse));
    int    ae = fCur;
    if (a.ty != b.ty) {
        unsupported("select2 arms of different types");
    }
    setBlock(at);
    term("br bb" + to_string(bj) + "(" + v(a) + ")");
    setBlock(ae);
    term("br bb" + to_string(bj) + "(" + v(b) + ")");
    setBlock(bj);
    fVal = param(bj, a.ty);
}

// ---- statements ----------------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(DeclareVarInst* inst)
{
    Address* a = inst->fAddress;
    if (a->isStruct() || a->isStaticStruct() || (a->getAccess() & Address::kGlobal)) {
        unsupported("a struct or global declaration inside a function");
    }
    SirVar var;
    var.fKind = SirVar::kSlot;
    var.fType = inst->fType;
    var.fSlot = slot(sirWords(inst->fType)).id;
    declare(a->getName(), var);
    if (inst->fValue) {
        if (sirIsArray(inst->fType)) {
            unsupported("initialised local arrays");
        }
        SirVal x = eval(inst->fValue);
        SirVal s{var.fSlot, "ptr.dm"};
        line("store " + v(s) + ", " + v(convert(x, sirType(inst->fType))));
    }
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(StoreVarInst* inst)
{
    SirVal x = eval(inst->fValue);
    store(inst->fAddress, x);
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(DropInst* inst)
{
    if (inst->fResult) {
        fVal = SirVal();
        inst->fResult->accept(this);
    }
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(RetInst* inst)
{
    if (inst->fResult) {
        SirVal x = convert(eval(inst->fResult), fRetType);
        remirror();
        term("ret " + v(x));
    } else {
        remirror();
        term("ret");
    }
    // code after a return is unreachable: give it a block of its own
    setBlock(newBlock());
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::genBlock(BlockInst* b)
{
    // As in C, only an indented block is a scope: the compute prologue's declarations
    // (`input0`) are seen by the loop after it.
    if (b->fIndent) {
        fScopes.emplace_back();
    }
    for (auto* s : b->fCode) {
        s->accept(this);
    }
    if (b->fIndent) {
        fScopes.pop_back();
    }
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151, REQ-TC-152, REQ-TC-477
void SirInstVisitor::visit(IfInst* inst)
{
    SirVal c  = asCond(eval(inst->fCond));
    int    bt = newBlock(), be = newBlock(), bj = newBlock();
    // An event region is taken rarely (a hint: the probability is not known, 5 % is assumed).
    string cbr = "cbr ";
    if (fRare.count(inst)) {
        cbr = inst->fThen->fCode.empty() ? "cbr.p950 " : "cbr.p50 ";
    }
    term(cbr + v(c) + ", bb" + to_string(bt) + "(), bb" + to_string(be) + "()");
    setBlock(bt);
    genBlock(inst->fThen);
    branchTo(bj);
    setBlock(be);
    genBlock(inst->fElse);
    branchTo(bj);
    setBlock(bj);
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(ControlInst* inst)
{
    unsupported("ControlInst (not produced for -lang c)");
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(SwitchInst* inst)
{
    unsupported("SwitchInst (not produced for -lang c)");
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(ForLoopInst* inst)
{
    // As the C backend: an empty loop is not generated at all
    if (inst->fCode->size() == 0) {
        return;
    }
    fScopes.emplace_back();
    inst->fInit->accept(this);
    int h = newBlock(), body = newBlock(), x = newBlock();
    branchTo(h);
    setBlock(h);
    SirVal c = asCond(eval(inst->fEnd));
    term("cbr " + v(c) + ", bb" + to_string(body) + "(), bb" + to_string(x) + "()");
    setBlock(body);
    genBlock(inst->fCode);
    inst->fIncrement->accept(this);
    branchTo(h);
    setBlock(x);
    fScopes.pop_back();
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(SimpleForLoopInst* inst)
{
    unsupported("SimpleForLoopInst (not produced for -lang c)");
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirInstVisitor::visit(WhileLoopInst* inst)
{
    int h = newBlock(), body = newBlock(), x = newBlock();
    branchTo(h);
    setBlock(h);
    SirVal c = asCond(eval(inst->fCond));
    term("cbr " + v(c) + ", bb" + to_string(body) + "(), bb" + to_string(x) + "()");
    setBlock(body);
    genBlock(inst->fCode);
    branchTo(h);
    setBlock(x);
}

// ---- user interface ------------------------------------------------------------------------

// Word offsets of the UIGlue members (the prelude, crates/sharc-faust/mit/prelude.c).
enum {
    kUiInterface = 0,
    kOpenTabBox,
    kOpenHorizontalBox,
    kOpenVerticalBox,
    kCloseBox,
    kAddButton,
    kAddCheckButton,
    kAddVerticalSlider,
    kAddHorizontalSlider,
    kAddNumEntry,
    kAddHorizontalBargraph,
    kAddVerticalBargraph,
    kDeclare
};

// TRLC-LINKS: REQ-TC-478
SirVal SirInstVisitor::uiArg()
{
    SirVar* u = lookup("ui_interface");
    if (!u) {
        unsupported("user interface code outside buildUserInterface");
    }
    SirVal s{u->fSlot, "ptr.dm"};
    return def("ptr.dm", "load " + v(s));
}

// TRLC-LINKS: REQ-TC-478
void SirInstVisitor::uiCall(int field, vector<SirVal> args)
{
    SirVal ui = uiArg();
    SirVal o  = ci(field);
    SirVal pa = def("ptr.dm", "ptradd " + v(ui) + ", " + v(o));
    SirVal fp = def("ptr.pm", "load " + v(pa));  // a function pointer, as cfront types it
    SirVal ii = def("ptr.dm", "load " + v(ui));  // ui_interface->uiInterface
    string as = v(ii);
    for (auto& a : args) {
        as += ", " + v(a);
    }
    line("calli " + v(fp) + "(" + as + ")");
}

// TRLC-LINKS: REQ-TC-478
SirVal SirInstVisitor::zoneAddr(const string& zone)
{
    NamedAddress a(zone, Address::kStruct);
    Typed*       t = nullptr;
    return address(&a, &t);
}

// The bytes of a C string literal body (Faust labels are written between quotes as they are).
// TRLC-LINKS: REQ-TC-478
static string cUnescape(const string& s)
{
    string r;
    for (size_t i = 0; i < s.size(); i++) {
        if (s[i] != '\\' || i + 1 == s.size()) {
            r += s[i];
            continue;
        }
        char c = s[++i];
        switch (c) {
            case 'n':
                r += '\n';
                break;
            case 't':
                r += '\t';
                break;
            case 'r':
                r += '\r';
                break;
            case '0':
                r += '\0';
                break;
            default:
                r += c;  // \\ \" \'
        }
    }
    return r;
}

// TRLC-LINKS: REQ-TC-478
void SirInstVisitor::visit(AddMetaDeclareInst* inst)
{
    SirVal zone = inst->fZone == "0" ? def("ptr.dm", "const 0") : zoneAddr(inst->fZone);
    SirVal k    = def("ptr.dm", "addr @" + fModule->str(cUnescape(inst->fKey)));
    SirVal val  = def("ptr.dm", "addr @" + fModule->str(cUnescape(inst->fValue)));
    uiCall(kDeclare, {zone, k, val});
}

// TRLC-LINKS: REQ-TC-478
void SirInstVisitor::visit(OpenboxInst* inst)
{
    int f = inst->fOrient == OpenboxInst::kVerticalBox     ? kOpenVerticalBox
            : inst->fOrient == OpenboxInst::kHorizontalBox ? kOpenHorizontalBox
                                                           : kOpenTabBox;
    SirVal l = def("ptr.dm", "addr @" + fModule->str(cUnescape(inst->fName)));
    uiCall(f, {l});
}

// TRLC-LINKS: REQ-TC-478
void SirInstVisitor::visit(CloseboxInst* inst)
{
    uiCall(kCloseBox, {});
}

// TRLC-LINKS: REQ-TC-478
void SirInstVisitor::visit(AddButtonInst* inst)
{
    int    f = inst->fType == AddButtonInst::kDefaultButton ? kAddButton : kAddCheckButton;
    SirVal l = def("ptr.dm", "addr @" + fModule->str(cUnescape(inst->fLabel)));
    uiCall(f, {l, zoneAddr(inst->fZone)});
}

// TRLC-LINKS: REQ-TC-478
void SirInstVisitor::visit(AddSliderInst* inst)
{
    int f = inst->fType == AddSliderInst::kHorizontal ? kAddHorizontalSlider
            : inst->fType == AddSliderInst::kVertical ? kAddVerticalSlider
                                                      : kAddNumEntry;
    SirVal l = def("ptr.dm", "addr @" + fModule->str(cUnescape(inst->fLabel)));
    SirVal z = zoneAddr(inst->fZone);
    // (FAUSTFLOAT)checkReal(x): the double rounded to float
    uiCall(f, {l, z, cf(float(inst->fInit)), cf(float(inst->fMin)), cf(float(inst->fMax)),
               cf(float(inst->fStep))});
}

// TRLC-LINKS: REQ-TC-478
void SirInstVisitor::visit(AddBargraphInst* inst)
{
    int f = inst->fType == AddBargraphInst::kHorizontal ? kAddHorizontalBargraph
                                                        : kAddVerticalBargraph;
    SirVal l = def("ptr.dm", "addr @" + fModule->str(cUnescape(inst->fLabel)));
    SirVal z = zoneAddr(inst->fZone);
    uiCall(f, {l, z, cf(float(inst->fMin)), cf(float(inst->fMax))});
}

// TRLC-LINKS: REQ-TC-476
void SirInstVisitor::visit(AddSoundfileInst* inst)
{
    unsupported("soundfiles");
}

// TRLC-LINKS: REQ-TC-478
void SirInstVisitor::metadata(const string& name, const vector<pair<string, string>>& kv)
{
    fBlocks.clear();
    fSlots.clear();
    fScopes.clear();
    fNext = 0;
    fCur  = newBlock();
    SirVal m{fNext++, "ptr.dm"};
    fBlocks[0].fParams.push_back(v(m) + ": ptr.dm");
    for (auto& p : kv) {
        SirVal o  = ci(1);  // MetaGlue: metaInterface, declare
        SirVal pa = def("ptr.dm", "ptradd " + v(m) + ", " + v(o));
        SirVal fp = def("ptr.pm", "load " + v(pa));  // a function pointer, as cfront types it
        SirVal mi = def("ptr.dm", "load " + v(m));
        SirVal k  = def("ptr.dm", "addr @" + fModule->str(p.first));
        SirVal x  = def("ptr.dm", "addr @" + fModule->str(p.second));
        line("calli " + v(fp) + "(" + v(mi) + ", " + v(k) + ", " + v(x) + ")");
    }
    stringstream o;
    string       sym = sirSym(name);
    fModule->fDefined.insert(sym);
    o << "func @" << sym << "(ptr.dm) export {\n";
    o << "bb0(" << v(m) << ": ptr.dm):\n";
    for (auto& l : fBlocks[0].fLines) {
        o << "  " << l << "\n";
    }
    o << "  ret\n}\n";
    fModule->fFuncs.push_back(o.str());
}

// ---- functions -----------------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-055, REQ-TC-151, REQ-TC-477
void SirInstVisitor::function(DeclareFunInst* inst, bool exported, const string& attrs,
                              const map<int, int>& noalias)
{
    fBlocks.clear();
    fSlots.clear();
    fScopes.clear();
    fNext = 0;
    fCur  = newBlock();
    fScopes.emplace_back();
    fRetType = sirType(inst->fType->fResult);
    // compute keeps the mirror at each store; the other methods once before returning
    fMirrorEach = inst->fName.rfind("compute", 0) == 0;
    fToMirror.clear();

    // parameters, each moved to a slot (mem2reg in sharc-cc makes SSA of them)
    vector<SirVal> params;
    stringstream   sig;
    size_t         i = 0;
    for (auto* a : inst->fType->fArgsTypes) {
        string t = sirType(a);
        params.push_back(param(0, t));
        sig << (i ? ", " : "") << t;
        auto n = noalias.find(int(i));
        if (n != noalias.end()) {
            sig << " noalias " << n->second;
        }
        i++;
    }
    i = 0;
    for (auto* a : inst->fType->fArgsTypes) {
        SirVar var;
        var.fKind = SirVar::kSlot;
        var.fType = a->fType;
        var.fSlot = slot(1).id;
        declare(a->fName, var);
        SirVal s{var.fSlot, "ptr.dm"};
        line("store " + v(s) + ", " + v(params[i++]));
    }
    genBlock(inst->fCode);
    if (!terminated()) {
        if (fRetType.empty()) {
            remirror();
            term("ret");
        } else {
            term("unreachable");
        }
    }

    // Unreachable blocks (after returns) still need a terminator.
    for (auto& b : fBlocks) {
        if (b.fTerm.empty()) {
            b.fTerm = fRetType.empty() ? "ret" : "unreachable";
        }
    }

    string       sym = sirSym(inst->fName);
    stringstream o;
    o << "func @" << sym << "(" << sig.str() << ")";
    if (!fRetType.empty()) {
        o << " -> " << fRetType;
    }
    if (exported) {
        o << " export";
    }
    o << attrs << " {\n";
    for (size_t b = 0; b < fBlocks.size(); b++) {
        o << "bb" << b << "(";
        for (size_t p = 0; p < fBlocks[b].fParams.size(); p++) {
            o << (p ? ", " : "") << fBlocks[b].fParams[p];
        }
        o << "):\n";
        if (b == 0) {
            for (auto& s : fSlots) {
                o << "  " << s << "\n";
            }
        }
        for (auto& l : fBlocks[b].fLines) {
            o << "  " << l << "\n";
        }
        o << "  " << fBlocks[b].fTerm << "\n";
    }
    o << "}\n";
    fModule->fFuncs.push_back(o.str());
    fScopes.clear();
}

// ---- access scan ---------------------------------------------------------------------------

// TRLC-LINKS: REQ-TC-477
static string structField(Address* a)
{
    auto* n = dynamic_cast<NamedAddress*>(a);
    return (n && n->isStruct()) ? n->fName : "";
}

// TRLC-LINKS: REQ-TC-477
void SirAccessScan::visit(StoreVarInst* inst)
{
    Address* a = inst->fAddress;
    while (auto* x = dynamic_cast<IndexedAddress*>(a)) {
        a = x->fAddress;
    }
    string f = structField(a);
    if (!f.empty()) {
        fStored.insert(f);
    } else if (auto* n = dynamic_cast<NamedAddress*>(a)) {
        if (n->isStaticStruct() || (n->getAccess() & Address::kGlobal)) {
            fStoredGlobals.insert(n->fName);
        }
    }
    DispatchVisitor::visit(inst);
}

namespace {

// An index modulo `m + 1` as signed terms (FIR text) and a constant: sums, differences and
// inner masks `x & m'` with m' >= m (both 2^j - 1) are taken apart; false when it has too many.
struct TapForm {
    map<string, int> terms;
    int64_t          k = 0;
    int              nodes = 0;

    // TRLC-LINKS: REQ-TC-363
    bool add(ValueInst* v, int sign, int m)
    {
        if (++nodes > 24) {
            return false;
        }
        if (auto* n = dynamic_cast<Int32NumInst*>(v)) {
            k += sign * int64_t(n->fNum);
            return true;
        }
        if (auto* b = dynamic_cast<BinopInst*>(v)) {
            if (b->fOpcode == kAdd || b->fOpcode == kSub) {
                return add(b->fInst1, sign, m) && add(b->fInst2, b->fOpcode == kAdd ? sign : -sign, m);
            }
            auto* c = dynamic_cast<Int32NumInst*>(b->fInst2);
            if (b->fOpcode == kAND && c && c->fNum > 0 && (c->fNum & (c->fNum + 1)) == 0 &&
                (c->fNum & m) == m) {
                return add(b->fInst1, sign, m);
            }
        }
        stringstream str;
        FIRInstVisitor fir(&str);
        v->accept(&fir);
        terms[str.str()] += sign;
        return true;
    }

    // TRLC-LINKS: REQ-TC-363
    string key() const
    {
        string r;
        for (auto& t : terms) {
            if (t.second != 0) {
                r += to_string(t.second) + "*" + t.first + ";";
            }
        }
        return r;
    }
};

}  // namespace

// TRLC-LINKS: REQ-TC-363
void SirAccessScan::visit(LoadVarInst* inst)
{
    auto* x  = dynamic_cast<IndexedAddress*>(inst->fAddress);
    auto* b  = x && x->fIndices.size() == 1 ? dynamic_cast<BinopInst*>(x->getIndex()) : nullptr;
    auto* mk = b && b->fOpcode == kAND ? dynamic_cast<Int32NumInst*>(b->fInst2) : nullptr;
    string f = x ? structField(x->fAddress) : "";
    if (mk && !f.empty() && mk->fNum > 0) {
        TapForm form;
        if (form.add(b->fInst1, 1, mk->fNum)) {
            fTaps[f][form.key()].insert(form.k);
        }
    }
    DispatchVisitor::visit(inst);
}

// TRLC-LINKS: REQ-TC-363
map<string, int> SirAccessScan::guards(int cap) const
{
    map<string, int> out;
    for (auto& f : fMasked) {
        auto t = fTaps.find(f.first);
        auto* a = fStruct ? dynamic_cast<ArrayTyped*>(fStruct->fType.at(f.first)) : nullptr;
        if (!f.second || t == fTaps.end() || !a) {
            continue;
        }
        int64_t span = 0, saved = 0;
        for (auto& g : t->second) {
            span = std::max(span, *g.second.rbegin() - *g.second.begin());
            saved += int64_t(g.second.size()) - 1;
        }
        int64_t g = std::min<int64_t>({span, cap, a->fSize - 1});
        if (g > 0 && saved >= kMinSaved) {
            out[f.first] = int(g);
        }
    }
    return out;
}

// TRLC-LINKS: REQ-TC-477, REQ-TC-363
void SirAccessScan::visit(IndexedAddress* inst)
{
    string f = structField(inst->fAddress);
    if (!f.empty() && fStruct && fStruct->fType.count(f)) {
        auto*  arr  = dynamic_cast<ArrayTyped*>(fStruct->fType[f]);
        bool   ring = false;
        auto*  b    = dynamic_cast<BinopInst*>(inst->getIndex());
        if (arr && arr->fSize > 1 && inst->fIndices.size() == 1 && b && b->fOpcode == kAND) {
            auto* k = dynamic_cast<Int32NumInst*>(b->fInst2);
            ring    = k && k->fNum == arr->fSize - 1 && (arr->fSize & (arr->fSize - 1)) == 0;
        }
        auto it = fMasked.find(f);
        fMasked[f] = (it == fMasked.end() ? true : it->second) && ring;
    }
    DispatchVisitor::visit(inst);
}
