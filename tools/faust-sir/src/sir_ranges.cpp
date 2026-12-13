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

#include "sir_ranges.hh"

#include <algorithm>
#include <climits>

using namespace std;

namespace {

const int64_t kMin   = INT32_MIN;
const int64_t kMax   = INT32_MAX;
const int     kWiden = 8;  // rounds before a growing range becomes the full range

// TRLC-LINKS: REQ-TC-410
SirRange full()
{
    return SirRange{kMin, kMax, true};
}

// TRLC-LINKS: REQ-TC-410
SirRange real()
{
    return SirRange{0, -1, false};
}

// TRLC-LINKS: REQ-TC-410
SirRange exact(int64_t n)
{
    return SirRange{n, n, true};
}

// TRLC-LINKS: REQ-TC-410
SirRange boolean()
{
    return SirRange{0, 1, true};
}

// [lo, hi] when it fits 32 bits, else the full range (SIR's integers wrap).
// TRLC-LINKS: REQ-TC-410
SirRange fit(int64_t lo, int64_t hi)
{
    return (lo < kMin || hi > kMax) ? full() : SirRange{lo, hi, true};
}

// TRLC-LINKS: REQ-TC-410
SirRange join(const SirRange& a, const SirRange& b)
{
    if (!a.isInt || !b.isInt) {
        return real();
    }
    if (a.empty()) {
        return b;
    }
    if (b.empty()) {
        return a;
    }
    return SirRange{min(a.lo, b.lo), max(a.hi, b.hi), true};
}

// TRLC-LINKS: REQ-TC-410
bool same(const SirRange& a, const SirRange& b)
{
    return a.isInt == b.isInt && (a.empty() ? b.empty() : (a.lo == b.lo && a.hi == b.hi));
}

// TRLC-LINKS: REQ-TC-410
bool intType(Typed::VarType t)
{
    return isInt32Type(t) || t == Typed::kBool;
}

// The product's interval from the four corner products (operands within 32 bits, so the
// products fit 64 bits).
// TRLC-LINKS: REQ-TC-410
SirRange product(const SirRange& a, const SirRange& b)
{
    int64_t c[4] = {a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi};
    return fit(*min_element(c, c + 4), *max_element(c, c + 4));
}

// Bitwise and/or/xor of two non-negative ranges: within [0, 2^k - 1] for the wider one
// (and: at most the smaller maximum).
// TRLC-LINKS: REQ-TC-410
SirRange bitwise(int op, const SirRange& a, const SirRange& b)
{
    if (a.lo < 0 || b.lo < 0) {
        return full();
    }
    int64_t m = 1;
    while (m <= max(a.hi, b.hi)) {
        m <<= 1;
    }
    return op == kAND ? SirRange{0, min(a.hi, b.hi), true} : SirRange{0, m - 1, true};
}

// The abstract state: the ranges of fields ("F:x") and locals ("$x") stored so far.
struct State {
    map<string, SirRange>  fVars;
    set<string>            fUnbounded;  // never narrowed (address taken, user interface)
    map<string, bool>      fLocalInt;   // local -> integer typed
    SirLayout*             fLay;
    bool                   fChanged = false;
    int                    fRound   = 0;
    map<string, SirRange>  fFirst;      // value at the widening round

    // TRLC-LINKS: REQ-TC-410
    string key(Address* a)
    {
        if (auto* x = dynamic_cast<IndexedAddress*>(a)) {
            auto* n = dynamic_cast<NamedAddress*>(x->fAddress);
            return (n && n->isStruct()) ? "F:" + n->fName : string();
        }
        auto* n = dynamic_cast<NamedAddress*>(a);
        if (!n) {
            return string();
        }
        if (n->isStruct()) {
            return "F:" + n->fName;
        }
        return (n->getAccess() & (Address::kStack | Address::kLoop)) ? "$" + n->fName : string();
    }

    // The range a field or local of key `k` holds.
    // TRLC-LINKS: REQ-TC-410
    SirRange read(const string& k)
    {
        if (k.empty() || fUnbounded.count(k)) {
            return full();  // arguments, buffers, zones
        }
        if (k[0] == 'F') {
            auto t = fLay->fType.find(k.substr(2));
            if (t == fLay->fType.end()) {
                return full();
            }
            Typed* e = sirIsArray(t->second) ? sirElem(t->second) : t->second;
            if (!intType(e->getType())) {
                return real();
            }
        } else if (fLocalInt.count(k) && !fLocalInt[k]) {
            return real();
        }
        auto it = fVars.find(k);
        return it == fVars.end() ? SirRange{} : it->second;
    }

    // TRLC-LINKS: REQ-TC-410
    void write(const string& k, const SirRange& r)
    {
        if (k.empty()) {
            return;
        }
        SirRange old = fVars.count(k) ? fVars[k] : SirRange{};
        SirRange nw  = join(old, r);
        if (fRound >= kWiden && nw.isInt && !same(nw, old)) {
            nw = full();  // widening
        }
        if (!same(nw, old)) {
            fVars[k] = nw;
            fChanged = true;
        }
    }

    SirRange eval(ValueInst* v);
    SirRange binop(BinopInst* b);
};

// TRLC-LINKS: REQ-TC-410
SirRange State::binop(BinopInst* b)
{
    SirRange x = eval(b->fInst1), y = eval(b->fInst2);
    if (b->fOpcode >= kGT && b->fOpcode <= kNE) {
        return boolean();
    }
    if (!x.isInt || !y.isInt) {
        return real();
    }
    if (x.empty() || y.empty()) {
        return SirRange{};
    }
    switch (b->fOpcode) {
        case kAdd:
            return fit(x.lo + y.lo, x.hi + y.hi);
        case kSub:
            return fit(x.lo - y.hi, x.hi - y.lo);
        case kMul:
            return product(x, y);
        case kAND:
        case kOR:
        case kXOR:
            return bitwise(b->fOpcode, x, y);
        default:
            return full();
    }
}

// TRLC-LINKS: REQ-TC-410
SirRange State::eval(ValueInst* v)
{
    if (auto* n = dynamic_cast<Int32NumInst*>(v)) {
        return exact(n->fNum);
    }
    if (auto* n = dynamic_cast<BoolNumInst*>(v)) {
        return exact(n->fNum ? 1 : 0);
    }
    if (dynamic_cast<FloatNumInst*>(v) || dynamic_cast<DoubleNumInst*>(v)) {
        return real();
    }
    if (auto* l = dynamic_cast<LoadVarInst*>(v)) {
        return read(key(l->fAddress));
    }
    if (auto* b = dynamic_cast<BinopInst*>(v)) {
        return binop(b);
    }
    if (auto* s = dynamic_cast<Select2Inst*>(v)) {
        eval(s->fCond);
        return join(eval(s->fThen), eval(s->fElse));
    }
    if (auto* c = dynamic_cast<::CastInst*>(v)) {
        SirRange x = eval(c->fInst);
        if (!intType(c->fType->getType())) {
            return real();
        }
        return x.isInt ? x : full();  // int of a float: anything
    }
    if (auto* m = dynamic_cast<MinusInst*>(v)) {
        SirRange x = eval(m->fInst);
        return (!x.isInt || x.empty()) ? x : fit(-x.hi, -x.lo);
    }
    return full();  // calls, bit casts, anything else: not bounded (or a float, never read)
}

// One round over the statements: every store joins its value's range into its target.
struct Round : public DispatchVisitor {
    using DispatchVisitor::visit;
    State& fS;
    // TRLC-LINKS: REQ-TC-410
    explicit Round(State& s) : fS(s) {}

    // TRLC-LINKS: REQ-TC-410
    virtual void visit(DeclareVarInst* inst)
    {
        auto* n = dynamic_cast<NamedAddress*>(inst->fAddress);
        if (!n || n->isStruct()) {
            return;
        }
        string k = "$" + n->fName;
        fS.fLocalInt[k] = intType(inst->fType->getType());
        if (inst->fValue) {
            fS.write(k, fS.eval(inst->fValue));
        }
    }
    // TRLC-LINKS: REQ-TC-410
    virtual void visit(StoreVarInst* inst) { fS.write(fS.key(inst->fAddress), fS.eval(inst->fValue)); }
    // TRLC-LINKS: REQ-TC-410
    virtual void visit(TeeVarInst* inst) { fS.write(fS.key(inst->fAddress), full()); }
    // TRLC-LINKS: REQ-TC-410
    virtual void visit(SimpleForLoopInst* inst)
    {
        fS.write("$" + inst->getName(), full());
        DispatchVisitor::visit(inst);
    }
};

// Fields whose address is taken (user interface zones): never bounded.
struct Escapes : public DispatchVisitor {
    using DispatchVisitor::visit;
    set<string>* fOut;
    // TRLC-LINKS: REQ-TC-410
    virtual void visit(LoadVarAddressInst* inst)
    {
        if (auto* n = dynamic_cast<NamedAddress*>(inst->fAddress)) {
            fOut->insert("F:" + n->fName);
            fOut->insert("$" + n->fName);
        }
    }
};

}  // namespace

// TRLC-LINKS: REQ-TC-410
map<string, SirRange> SirRanges::find(const vector<StatementInst*>& code, SirLayout* lay,
                                       const set<string>& ui)
{
    State st;
    st.fLay = lay;
    Escapes esc;
    esc.fOut = &st.fUnbounded;
    for (auto* s : code) {
        s->accept(&esc);
    }
    for (auto& z : ui) {
        st.fUnbounded.insert("F:" + z);
    }
    for (st.fRound = 0; st.fRound < 4 * kWiden; st.fRound++) {
        st.fChanged = false;
        Round r(st);
        for (auto* s : code) {
            s->accept(&r);
        }
        if (!st.fChanged) {
            break;
        }
    }
    map<string, SirRange> out;
    if (st.fChanged) {
        return out;  // no fixed point (cannot happen after widening): state nothing
    }
    for (auto& f : lay->fOrder) {
        auto it = st.fVars.find("F:" + f);
        if (it == st.fVars.end() || st.fUnbounded.count(it->first)) {
            continue;
        }
        const SirRange& r = it->second;
        if (r.isInt && !r.empty() && (r.lo > kMin || r.hi < kMax)) {
            out[f] = r;
        }
    }
    return out;
}

// TRLC-LINKS: REQ-TC-410
string SirRanges::facts(const map<string, SirRange>& ranges, SirLayout* lay)
{
    // word -> range, then runs of consecutive words with the same range
    map<int, SirRange> words;
    for (auto& r : ranges) {
        const string& f = r.first;
        if (lay->guard(f) > 0) {
            continue;
        }
        int n = sirWords(lay->fType[f]), s = lay->stride(f), off = lay->fOffset[f];
        for (int i = 0; i < n; i++) {
            words[off + s * i] = r.second;
        }
    }
    string out;
    auto   it = words.begin();
    while (it != words.end()) {
        int      lo = it->first, hi = lo + 1;
        SirRange r  = it->second;
        for (++it; it != words.end() && it->first == hi && same(it->second, r); ++it) {
            hi++;
        }
        out += " range %0 " + to_string(lo) + " " + to_string(hi - lo) + " " + to_string(r.lo) +
               " " + to_string(r.hi);
    }
    return out;
}
