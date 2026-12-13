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

#include "sir_event.hh"

#include "global.hh"
#include "typing_instructions.hh"
#include "fir_to_fir.hh"

#include <algorithm>
#include <functional>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>

using namespace std;

namespace {

// ---- what a statement reads and writes -----------------------------------------------------
//
// Keys: "F:x" a scalar struct field, "F:x[k]" / "F:x[*]" an element of a struct array (constant
// or variable index), "G:..." the same for static tables, "$x" a local or argument, "*" memory
// reached through a pointer variable (the audio buffers).

// TRLC-LINKS: REQ-TC-152
NamedAddress* named(Address* a)
{
    return dynamic_cast<NamedAddress*>(a);
}

// TRLC-LINKS: REQ-TC-152
bool storage(NamedAddress* n)
{
    return n && (n->isStruct() || n->isStaticStruct() || (n->getAccess() & Address::kGlobal));
}

// TRLC-LINKS: REQ-TC-152
string base(NamedAddress* n)
{
    return (n->isStruct() ? "F:" : storage(n) ? "G:" : "$") + n->fName;
}

struct Access {
    set<string> reads, writes;
    bool        barrier = false;
};

void exprReads(ValueInst* v, Access& acc);

// The key of the word an address names, adding the reads its computation makes.
// TRLC-LINKS: REQ-TC-152
string addrKey(Address* a, Access& acc)
{
    if (auto* n = named(a)) {
        return base(n);
    }
    auto* x = dynamic_cast<IndexedAddress*>(a);
    if (!x) {
        acc.barrier = true;
        return "?";
    }
    for (auto* i : x->fIndices) {
        exprReads(i, acc);
    }
    auto* n = named(x->fAddress);
    if (storage(n)) {
        auto* k = dynamic_cast<Int32NumInst*>(x->getIndex());
        string idx = (x->fIndices.size() == 1 && k) ? to_string(k->fNum) : "*";
        return base(n) + "[" + idx + "]";
    }
    if (n) {
        acc.reads.insert(base(n));  // the pointer variable
    } else {
        addrKey(x->fAddress, acc);
    }
    return "*";
}

struct ReadCollector : public DispatchVisitor {
    using DispatchVisitor::visit;
    Access& fAcc;
    // TRLC-LINKS: REQ-TC-152
    explicit ReadCollector(Access& a) : fAcc(a) {}
    // TRLC-LINKS: REQ-TC-152
    virtual void visit(LoadVarInst* inst) { fAcc.reads.insert(addrKey(inst->fAddress, fAcc)); }
    // TRLC-LINKS: REQ-TC-152
    virtual void visit(LoadVarAddressInst* inst) { fAcc.barrier = true; }
    // TRLC-LINKS: REQ-TC-152
    virtual void visit(TeeVarInst* inst) { fAcc.barrier = true; }
    // TRLC-LINKS: REQ-TC-152
    virtual void visit(FunCallInst* inst)
    {
        // Faust's calls in the sample loop are math functions and its own pure helpers
        for (auto* a : inst->fArgs) {
            a->accept(this);
        }
    }
};

// TRLC-LINKS: REQ-TC-152
void exprReads(ValueInst* v, Access& acc)
{
    ReadCollector c(acc);
    v->accept(&c);
}

// TRLC-LINKS: REQ-TC-152
Access statementAccess(StatementInst* s)
{
    Access acc;
    if (auto* d = dynamic_cast<DeclareVarInst*>(s)) {
        NamedAddress* n = named(d->fAddress);
        if (!n || storage(n) || sirIsArray(d->fType)) {
            acc.barrier = true;
            return acc;
        }
        acc.writes.insert(base(n));
        if (d->fValue) {
            exprReads(d->fValue, acc);
        }
    } else if (auto* st = dynamic_cast<StoreVarInst*>(s)) {
        acc.writes.insert(addrKey(st->fAddress, acc));
        exprReads(st->fValue, acc);
    } else {
        acc.barrier = true;
    }
    return acc;
}

// TRLC-LINKS: REQ-TC-152
string keyBase(const string& k)
{
    return k.substr(0, k.find('['));
}

// TRLC-LINKS: REQ-TC-152
bool conflict(const string& a, const string& b)
{
    if (a == b) {
        return true;
    }
    bool ia = a.find('[') != string::npos, ib = b.find('[') != string::npos;
    if (ia && ib && keyBase(a) == keyBase(b)) {
        return a.find("[*]") != string::npos || b.find("[*]") != string::npos;
    }
    return false;
}

// TRLC-LINKS: REQ-TC-152
bool conflicts(const set<string>& x, const set<string>& y)
{
    for (auto& a : x) {
        for (auto& b : y) {
            if (conflict(a, b)) {
                return true;
            }
        }
    }
    return false;
}

// TRLC-LINKS: REQ-TC-152
bool dependent(const Access& a, const Access& b)
{
    return a.barrier || b.barrier || conflicts(a.writes, b.reads) || conflicts(a.reads, b.writes) ||
           conflicts(a.writes, b.writes);
}

// ---- hold words ----------------------------------------------------------------------------

// X[k] of a two-word struct array, or nullptr.
// TRLC-LINKS: REQ-TC-152
NamedAddress* stateElem(Address* a, int k, SirLayout* l)
{
    auto* x = dynamic_cast<IndexedAddress*>(a);
    if (!x || x->fIndices.size() != 1) {
        return nullptr;
    }
    auto* i = dynamic_cast<Int32NumInst*>(x->getIndex());
    auto* n = named(x->fAddress);
    if (!i || i->fNum != k || !n || !n->isStruct() || !l->fType.count(n->fName)) {
        return nullptr;
    }
    auto* arr = dynamic_cast<ArrayTyped*>(l->fType[n->fName]);
    return (arr && arr->fSize == 2) ? n : nullptr;
}

// TRLC-LINKS: REQ-TC-152
bool isLoadOf(ValueInst* v, const string& x, int k, SirLayout* l)
{
    auto* ld = dynamic_cast<LoadVarInst*>(v);
    NamedAddress* n = ld ? stateElem(ld->fAddress, k, l) : nullptr;
    return n && n->fName == x;
}

struct Hold {
    string     word;    // X
    string     clock;   // the local variable c
    bool       pol;     // the event is c != 0 (true) or c == 0 (false)
    ValueInst* value;   // e
};

struct Region {
    int         pos;      // the statement it replaces in the order
    string      clock;
    bool        pol;
    vector<int> members;  // statement indices, in order
};

}  // namespace

// A clone of an expression with some loads replaced.
struct SubstClone : public BasicCloneVisitor {
    std::function<ValueInst*(LoadVarInst*)> fSub;
    // TRLC-LINKS: REQ-TC-311
    virtual ValueInst* visit(LoadVarInst* inst)
    {
        if (ValueInst* r = fSub(inst)) {
            return r;
        }
        return BasicCloneVisitor::visit(inst);
    }
};

// Operations of an expression: selects, and all operations (GAP2 E1's worth test).
struct OpCount : public DispatchVisitor {
    using DispatchVisitor::visit;
    int fSelects = 0, fOps = 0;
    // TRLC-LINKS: REQ-TC-311
    virtual void visit(Select2Inst* inst)
    {
        fSelects++;
        fOps++;
        DispatchVisitor::visit(inst);
    }
    // TRLC-LINKS: REQ-TC-311
    virtual void visit(BinopInst* inst)
    {
        fOps++;
        DispatchVisitor::visit(inst);
    }
    // TRLC-LINKS: REQ-TC-311
    virtual void visit(CastInst* inst)
    {
        fOps++;
        DispatchVisitor::visit(inst);
    }
    // TRLC-LINKS: REQ-TC-311
    virtual void visit(FunCallInst* inst)
    {
        fOps++;
        DispatchVisitor::visit(inst);
    }
};

// TRLC-LINKS: REQ-TC-311
// A clone of a statement's expression in which each largest part that `fHeld` accepts (not the
// whole expression) is replaced by what `fTake` makes of it.
struct HeldSplit : public BasicCloneVisitor {
    std::function<bool(ValueInst*)>       fHeld;
    std::function<ValueInst*(ValueInst*)> fTake;
    ValueInst*                            fRoot = nullptr;
    // TRLC-LINKS: REQ-TC-311
    ValueInst* take(ValueInst* inst) { return inst != fRoot && fHeld(inst) ? fTake(inst) : nullptr; }
    // TRLC-LINKS: REQ-TC-311
    virtual ValueInst* visit(BinopInst* inst)
    {
        ValueInst* r = take(inst);
        return r ? r : BasicCloneVisitor::visit(inst);
    }
    // A select's arms run only when it picks them: nothing is taken out of them.
    // TRLC-LINKS: REQ-TC-311
    virtual ValueInst* visit(Select2Inst* inst)
    {
        if (ValueInst* r = take(inst)) {
            return r;
        }
        BasicCloneVisitor plain;
        return IB::genSelect2Inst(inst->fCond->clone(this), inst->fThen->clone(&plain),
                                  inst->fElse->clone(&plain));
    }
    // TRLC-LINKS: REQ-TC-311
    virtual ValueInst* visit(CastInst* inst)
    {
        ValueInst* r = take(inst);
        return r ? r : BasicCloneVisitor::visit(inst);
    }
    // TRLC-LINKS: REQ-TC-311
    virtual ValueInst* visit(FunCallInst* inst)
    {
        ValueInst* r = take(inst);
        return r ? r : BasicCloneVisitor::visit(inst);
    }
};

// Nesting of `rewrite` (it runs once more after splitting held subexpressions out).
static int gSirHeldDepth = 0;
// Held subexpression locals made so far (their names).
static int gSirHeldCount = 0;

// The expression a declaration or store computes (nullptr for other statements).
// TRLC-LINKS: REQ-TC-311
static ValueInst** valueSlot(StatementInst* s)
{
    if (auto* d = dynamic_cast<DeclareVarInst*>(s)) {
        return d->fValue ? &d->fValue : nullptr;
    }
    auto* w = dynamic_cast<StoreVarInst*>(s);
    return w ? &w->fValue : nullptr;
}

// TRLC-LINKS: REQ-TC-311
// Splits the held subexpressions of the loop body's statements out (see `rewrite`): each
// becomes `T name = e;` right before its statement, which reads `name` instead. Hold stores,
// copy-downs and held values are left as they are. Returns whether anything was split out.
template <class HeldReads>
static bool splitHeld(const vector<StatementInst*>& st, const vector<Access>& acc,
                      HeldReads& heldReads, const map<pair<string, bool>, int>& clockDefOf,
                      const map<int, Hold>& holds, const map<string, int>& copyAt,
                      const map<pair<string, bool>, set<int>>& heldAt, BlockInst* body)
{
    set<int> skip;
    for (auto& h : holds) {
        skip.insert(h.first);
    }
    for (auto& c : copyAt) {
        skip.insert(c.second);
    }
    for (auto& h : heldAt) {
        skip.insert(h.second.begin(), h.second.end());
    }
    list<StatementInst*> code;
    int                  made = 0;
    for (int t = 0; t < int(st.size()); t++) {
        ValueInst** slot = valueSlot(st[t]);
        bool        open = slot && !skip.count(t) && !acc[t].barrier;
        for (auto& c : clockDefOf) {
            if (!open || c.second < 0 || t <= c.second) {
                continue;
            }
            HeldSplit hs;
            hs.fRoot = *slot;
            hs.fHeld = [&](ValueInst* e) {
                Access a;
                exprReads(e, a);
                OpCount oc;
                e->accept(&oc);
                return (oc.fSelects > 0 || oc.fOps >= 3) && heldReads(a, c.first);
            };
            int before = made;
            hs.fTake   = [&](ValueInst* e) -> ValueInst* {
                Typed::VarType vt   = TypingVisitor::getType(e);
                string         name = string(vt == Typed::kInt32 ? "i" : "f") + "SirHeld" +
                              to_string(gSirHeldCount++);
                if (getenv("FAUST_SIR_EVENTS_DEBUG")) {
                    cerr << "faust-sir events: held split " << name << " at " << t << " clock "
                         << c.first.first << "\n";
                    dump2FIR(e, cerr);
                }
                code.push_back(IB::genDecStackVar(name, IB::genBasicTyped(vt),
                                                  e->clone(new BasicCloneVisitor())));
                made++;
                return IB::genLoadStackVar(name);
            };
            ValueInst* nv = (*slot)->clone(&hs);
            if (made > before) {
                *slot = nv;
            }
        }
        code.push_back(st[t]);
    }
    if (made > 0) {
        body->fCode = code;
    }
    return made > 0;
}

// TRLC-LINKS: REQ-TC-152, REQ-TC-311
int SirEventRewrite::rewrite(BlockInst* body, SirLayout* l, set<IfInst*>& rare,
                             const set<string>& ui, vector<SirEventCache>* caches)
{
    vector<StatementInst*> st(body->fCode.begin(), body->fCode.end());
    int                    n = int(st.size());
    vector<Access>         acc(n);
    for (int i = 0; i < n; i++) {
        acc[i] = statementAccess(st[i]);
    }

    // Hold stores and copy-downs.
    map<int, Hold>        holds;
    map<string, int>      holdAt, copyAt, stores;
    for (int i = 0; i < n; i++) {
        auto* s = dynamic_cast<StoreVarInst*>(st[i]);
        if (!s) {
            continue;
        }
        for (auto& w : acc[i].writes) {
            stores[keyBase(w)]++;
        }
        if (NamedAddress* x = stateElem(s->fAddress, 0, l)) {
            auto* sel = dynamic_cast<Select2Inst*>(s->fValue);
            auto* c   = sel ? dynamic_cast<LoadVarInst*>(sel->fCond) : nullptr;
            NamedAddress* cv = c ? named(c->fAddress) : nullptr;
            if (!cv || storage(cv)) {
                continue;
            }
            if (isLoadOf(sel->fElse, x->fName, 1, l)) {
                holds[i] = {x->fName, cv->fName, true, sel->fThen};
            } else if (isLoadOf(sel->fThen, x->fName, 1, l)) {
                holds[i] = {x->fName, cv->fName, false, sel->fElse};
            } else {
                continue;
            }
            holdAt[x->fName] = i;
        } else if (NamedAddress* x = stateElem(s->fAddress, 1, l)) {
            if (isLoadOf(s->fValue, x->fName, 0, l)) {
                copyAt[x->fName] = i;
            }
        }
    }
    // A hold word is stored only by its hold and its copy-down.
    for (auto it = holds.begin(); it != holds.end();) {
        const string& x = it->second.word;
        if (!copyAt.count(x) || stores["F:" + x] != 2) {
            it = holds.erase(it);
        } else {
            ++it;
        }
    }
    if (holds.empty()) {
        return 0;
    }

    // Uses of each local.
    map<string, vector<int>> uses;
    for (int i = 0; i < n; i++) {
        for (auto& r : acc[i].reads) {
            if (r[0] == '$') {
                uses[r].push_back(i);
            }
        }
    }

    // Holds per clock.
    map<pair<string, bool>, vector<int>> byClock;
    for (auto& h : holds) {
        byClock[{h.second.clock, h.second.pol}].push_back(h.first);
    }

    // Held values (DESIGN 4.2 step 2): per clock, the locals declared after the clock whose
    // operands are its hold words (either index), constants (fields compute and the user
    // interface do not write, tables compute does not write) and other held values, reading at
    // least one hold word or held value. Only with caches: one used outside its region needs one.
    set<string> storedF, storedG;
    for (int i = 0; i < n; i++) {
        for (auto& w : acc[i].writes) {
            string b = keyBase(w);
            if (b.rfind("F:", 0) == 0) {
                storedF.insert(b.substr(2));
            } else if (b.rfind("G:", 0) == 0) {
                storedG.insert(b.substr(2));
            }
        }
    }
    map<pair<string, bool>, set<string>>             wordsOf;
    map<pair<string, bool>, map<string, ValueInst*>> heldOf;    // local -> its expression
    // Whether what `a` reads is clock `ck`'s hold words, constants (fields compute and the user
    // interface do not write, tables compute does not write) and its held values, with at least
    // one hold word or held value.
    auto heldReads = [&](const Access& a, const pair<string, bool>& ck) {
        const set<string>&                 words = wordsOf[ck];
        const map<string, ValueInst*>&     held  = heldOf[ck];
        bool                               ok = !a.barrier, some = false;
        for (auto& r : a.reads) {
            string b = keyBase(r), nm = b.size() > 2 ? b.substr(2) : string();
            bool   hold  = b.rfind("F:", 0) == 0 && words.count(nm) &&
                         (r == b + "[0]" || r == b + "[1]");
            bool   konst = (b == r && b.rfind("F:", 0) == 0 && !storedF.count(nm) && !ui.count(nm)) ||
                         (b.rfind("G:", 0) == 0 && !storedG.count(nm));
            bool   local = r[0] == '$' && held.count(r.substr(1));
            ok           = ok && (hold || konst || local);
            some         = some || hold || local;
        }
        return ok && some;
    };
    map<pair<string, bool>, set<int>>                heldAt;    // their statements
    map<pair<string, bool>, int>                     clockDefOf;
    for (auto& c : byClock) {
        set<string>& words = wordsOf[c.first];
        for (int h : c.second) {
            words.insert(holds[h].word);
        }
        int clockDef = -1;
        for (int d = 0; d < n; d++) {
            if (acc[d].writes.count("$" + c.first.first)) {
                clockDef = d;
            }
        }
        clockDefOf[c.first] = clockDef;
        auto& held          = heldOf[c.first];
        for (int t = clockDef + 1; caches && clockDef >= 0 && t < n; t++) {
            auto* d = dynamic_cast<DeclareVarInst*>(st[t]);
            if (!d || acc[t].barrier || !d->fValue || d->getName() == c.first.first) {
                continue;
            }
            if (heldReads(acc[t], c.first)) {
                held[d->getName()] = d->fValue;
                heldAt[c.first].insert(t);
            }
        }
    }

    // Held subexpressions (research asm-ref/trk/GAP2.md row E, E1): a part of a statement's
    // expression that is a function of one clock's hold words, constants and held values
    // (`1.6f * (iTemp43 ? fTemp39 : fRec31[0])` inside a per-sample comparison) becomes a local
    // of its own, declared right before the statement, and `rewrite` runs again: the local is
    // then a held value, and its cache computes it only on events. The local's value is the
    // same expression evaluated at the same place, so the statement's result keeps its bits.
    // Worth it for a select or at least three operations.
    if (caches && gSirHeldDepth == 0 && splitHeld(st, acc, heldReads, clockDefOf, holds, copyAt,
                                                  heldAt, body)) {
        gSirHeldDepth++;
        int k = rewrite(body, l, rare, ui, caches);
        gSirHeldDepth--;
        return k;
    }

    vector<int>    region_of(n, -1);
    vector<Region> regions;

    // The order with `regions`: a statement in place keeps its index; a region's members go
    // together at the region's position (in original order), and the statements between its
    // first member and its position that depend on a member go right after it. Keys:
    // (position, 0 in place / 1 member / 2 after a region, original index).
    using Key = tuple<int, int, int>;
    auto keys = [&]() {
        vector<Key> k(n);
        for (int i = 0; i < n; i++) {
            int r = region_of[i];
            k[i]  = r < 0 ? Key{i, 0, i} : Key{regions[r].pos, 1, i};
        }
        for (auto& r : regions) {
            vector<int> moved(r.members);
            for (int j = r.members.front() + 1; j < r.pos; j++) {
                if (region_of[j] >= 0) {
                    continue;
                }
                bool dep = any_of(moved.begin(), moved.end(),
                                  [&](int m) { return m < j && dependent(acc[m], acc[j]); });
                if (dep) {
                    moved.push_back(j);
                    k[j] = max(k[j], Key{r.pos, 2, j});
                }
            }
        }
        return k;
    };
    auto orderOf = [&]() {
        vector<Key> k = keys();
        vector<int> order(n);
        for (int i = 0; i < n; i++) {
            order[i] = i;
        }
        sort(order.begin(), order.end(), [&](int a, int b) { return k[a] < k[b]; });
        return order;
    };

    // Does every dependent pair keep its original order, and does each region's clock come
    // before it?
    auto valid = [&]() {
        vector<int> order = orderOf();
        vector<int> rank(n);
        for (int k = 0; k < n; k++) {
            rank[order[k]] = k;
        }
        for (int a = 0; a < n; a++) {
            for (int b = a + 1; b < n; b++) {
                if (rank[a] > rank[b] && dependent(acc[a], acc[b])) {
                    if (getenv("FAUST_SIR_EVENTS_DEBUG")) {
                        cerr << "faust-sir events: " << a << " must stay before " << b << "\n";
                    }
                    return false;
                }
            }
        }
        // the region reads its clock where its first member goes: the clock's definition first
        for (auto& r : regions) {
            for (int d = 0; d < n; d++) {
                if (acc[d].writes.count("$" + r.clock) && rank[d] > rank[r.members.front()]) {
                    if (getenv("FAUST_SIR_EVENTS_DEBUG")) {
                        cerr << "faust-sir events: clock " << r.clock << " defined at " << d << "\n";
                    }
                    return false;
                }
            }
        }
        return true;
    };

    // Statements a region may take along: locals whose every use is in the region.
    auto close = [&](vector<int> members, const set<int>& held, const string& clock) {
        set<int> in(members.begin(), members.end());
        bool     grew = true;
        while (grew) {
            grew = false;
            for (int i = 0; i < n; i++) {
                if (in.count(i) || region_of[i] >= 0 || acc[i].barrier ||
                    !dynamic_cast<DeclareVarInst*>(st[i])) {
                    continue;
                }
                const string& w = *acc[i].writes.begin();
                if (w == "$" + clock) {
                    continue;  // the region reads its clock before it runs
                }
                auto&         us = uses[w];
                bool all = !us.empty() && all_of(us.begin(), us.end(), [&](int u) { return in.count(u) > 0; });
                bool feeds = any_of(us.begin(), us.end(), [&](int u) { return in.count(u) > 0; });
                if (all || (feeds && held.count(i))) {
                    in.insert(i);
                    grew = true;
                }
            }
        }
        return vector<int>(in.begin(), in.end());
    };

    // A region of `seed` and what it takes along, placed at its last member or, failing that,
    // at its first hold.
    auto tryRegion = [&](const string& clock, bool pol, vector<int> seed) {
        vector<int> m  = close(seed, heldAt[{clock, pol}], clock);
        int         id = int(regions.size());
        for (int pos : {m.back(), *min_element(seed.begin(), seed.end())}) {
            regions.push_back(Region{pos, clock, pol, m});
            for (int i : m) {
                region_of[i] = id;
            }
            if (valid()) {
                return true;
            }
            for (int i : m) {
                region_of[i] = -1;
            }
            regions.pop_back();
        }
        return false;
    };

    // Per clock: all its holds in one region, else one region per hold.
    map<pair<string, bool>, vector<int>> done;
    for (auto& c : byClock) {
        if (tryRegion(c.first.first, c.first.second, c.second)) {
            done[c.first] = c.second;
            continue;
        }
        for (int h : c.second) {
            if (tryRegion(c.first.first, c.first.second, {h})) {
                done[c.first].push_back(h);
            }
        }
    }
    // Copy-downs of every hold word (moved or not), per clock, at the first one's place.
    for (auto& c : byClock) {
        vector<int> cps;
        for (int h : c.second) {
            cps.push_back(copyAt[holds[h].word]);
        }
        sort(cps.begin(), cps.end());
        if (!tryRegion(c.first.first, c.first.second, cps)) {
            for (int cp : cps) {
                tryRegion(c.first.first, c.first.second, {cp});
            }
        }
    }
    // Held values and their caches (part 2). A held value outside the regions becomes
    // `c ? e : cache`; one inside its region but used after it is declared before the region as
    // its cache and assigned e in the region. The caches are written at the end of each event.
    vector<pair<string, bool>>                               cacheClocks;
    map<pair<string, bool>, vector<pair<string, ValueInst*>>> cacheUpdates;  // field, value
    map<int, string>                                         memberCache;   // statement -> field
    map<string, string> directCache;  // local -> field: read from the struct after its region
    for (auto& c : byClock) {
        if (!caches) {
            break;
        }
        const set<string>& words = wordsOf[c.first];
        auto&              held  = heldOf[c.first];
        map<string, string> cached;  // local -> cache field
        vector<int>         order;
        for (int t : heldAt[c.first]) {
            int  r       = region_of[t];
            auto us      = uses["$" + static_cast<DeclareVarInst*>(st[t])->getName()];
            bool outside = any_of(us.begin(), us.end(), [&](int u) { return region_of[u] != r; });
            if (r < 0 || (outside && regions[r].clock == c.first.first &&
                          regions[r].pol == c.first.second)) {
                order.push_back(t);
            }
        }
        if (order.empty()) {
            continue;
        }
        // The value of an expression from the end of an event sample on: X[1] read as X[0],
        // cached locals as their cache, other held locals expanded.
        std::function<ValueInst*(ValueInst*)> after = [&](ValueInst* e) -> ValueInst* {
            SubstClone sc;
            sc.fSub = [&](LoadVarInst* ld) -> ValueInst* {
                auto* x = dynamic_cast<IndexedAddress*>(ld->fAddress);
                NamedAddress* nx = x ? named(x->fAddress) : nullptr;
                if (nx && nx->isStruct() && words.count(nx->fName)) {
                    return IB::genLoadArrayStructVar(nx->fName, IB::genInt32NumInst(0));
                }
                NamedAddress* nv = named(ld->fAddress);
                if (nv && !storage(nv)) {
                    auto k = cached.find(nv->fName);
                    if (k != cached.end()) {
                        return IB::genLoadStructVar(k->second);
                    }
                    auto h = held.find(nv->fName);
                    if (h != held.end()) {
                        return after(h->second);
                    }
                }
                return nullptr;
            };
            return e->clone(&sc);
        };
        for (int t : order) {
            auto*      d     = static_cast<DeclareVarInst*>(st[t]);
            string     field = "fSirHold" + to_string(caches->size());
            ValueInst* e     = d->fValue;
            ValueInst* now   = after(e);  // before `cached` names this local
            cached[d->getName()] = field;
            caches->push_back({field, d->fType, now});
            cacheUpdates[c.first].push_back({field, now});
            if (region_of[t] >= 0) {
                memberCache[t] = field;
                // A value that reads no hold word's [1] (directly or through held locals) is
                // its cache's value on the event sample too: the region writes the cache, and
                // the statements after it read the field instead of a long-lived local.
                bool x1 = false;
                std::function<void(ValueInst*)> scan = [&](ValueInst* v) {
                    SubstClone sc;
                    sc.fSub = [&](LoadVarInst* ld) -> ValueInst* {
                        auto* x = dynamic_cast<IndexedAddress*>(ld->fAddress);
                        NamedAddress* nx = x ? named(x->fAddress) : nullptr;
                        auto* k = x ? dynamic_cast<Int32NumInst*>(x->getIndex()) : nullptr;
                        if (nx && nx->isStruct() && words.count(nx->fName) && !(k && k->fNum == 0)) {
                            x1 = true;
                        }
                        NamedAddress* nv = named(ld->fAddress);
                        if (nv && !storage(nv) && held.count(nv->fName)) {
                            scan(held[nv->fName]);
                        }
                        return nullptr;
                    };
                    v->clone(&sc);
                };
                scan(e);
                if (!x1) {
                    directCache[d->getName()] = field;
                    cacheUpdates[c.first].pop_back();  // written in the region instead
                }
                continue;
            }
            ValueInst* c0 = IB::genLoadStackVar(c.first.first);
            ValueInst* k  = IB::genLoadStructVar(field);
            d->fValue = c.first.second ? static_cast<ValueInst*>(IB::genSelect2Inst(c0, e, k))
                                       : static_cast<ValueInst*>(IB::genSelect2Inst(c0, k, e));
        }
        cacheClocks.push_back(c.first);
    }
    if (regions.empty() && cacheClocks.empty()) {
        return 0;
    }

    if (getenv("FAUST_SIR_EVENTS_DEBUG")) {
        for (auto& r : regions) {
            cerr << "faust-sir events: region " << r.clock << " at " << r.pos << ":";
            for (int m : r.members) {
                cerr << " " << m << (memberCache.count(m) ? "c" : "");
            }
            cerr << "\n";
        }
    }
    // Statements outside a direct local's region read its cache field.
    if (!directCache.empty()) {
        SubstClone sc;
        sc.fSub = [&](LoadVarInst* ld) -> ValueInst* {
            NamedAddress* nv = named(ld->fAddress);
            auto          k  = nv && !storage(nv) ? directCache.find(nv->fName) : directCache.end();
            return k != directCache.end() ? IB::genLoadStructVar(k->second) : nullptr;
        };
        for (int i = 0; i < n; i++) {
            int r = region_of[i];
            auto* d = dynamic_cast<DeclareVarInst*>(st[i]);
            auto* w = dynamic_cast<StoreVarInst*>(st[i]);
            bool own = false;  // inside the region that defines a direct local it reads
            for (auto& rd : acc[i].reads) {
                if (rd[0] != '$' || !directCache.count(rd.substr(1))) {
                    continue;
                }
                for (int def = 0; def < n; def++) {
                    auto* dd = dynamic_cast<DeclareVarInst*>(st[def]);
                    if (dd && dd->getName() == rd.substr(1) && r >= 0 && region_of[def] == r) {
                        own = true;
                    }
                }
            }
            if (own) {
                continue;
            }
            if (d && d->fValue) {
                d->fValue = d->fValue->clone(&sc);
            } else if (w) {
                w->fValue = w->fValue->clone(&sc);
            }
        }
    }
    // The new body, in the order of `orderOf` (each region as one `if` at its first member).
    list<StatementInst*> code;
    for (int i : orderOf()) {
        int r = region_of[i];
        if (r < 0) {
            code.push_back(st[i]);
            continue;
        }
        if (regions[r].members.front() != i) {
            continue;  // emitted with the region
        }
        BlockInst* blk = IB::genBlockInst();
        for (int m : regions[r].members) {
            auto h = holds.find(m);
            auto k = memberCache.find(m);
            auto* dm = dynamic_cast<DeclareVarInst*>(st[m]);
            if (dm && directCache.count(dm->getName())) {
                blk->pushBackInst(st[m]);
                blk->pushBackInst(IB::genStoreStructVar(directCache[dm->getName()],
                                                        IB::genLoadStackVar(dm->getName())));
            } else if (k != memberCache.end()) {
                // declared before the region as its cache, assigned in it
                auto* d = static_cast<DeclareVarInst*>(st[m]);
                code.push_back(IB::genDecStackVar(d->getName(), d->fType,
                                                  IB::genLoadStructVar(k->second)));
                blk->pushBackInst(IB::genStoreStackVar(d->getName(), d->fValue));
            } else if (h != holds.end()) {
                auto* s = static_cast<StoreVarInst*>(st[m]);
                blk->pushBackInst(IB::genStoreVarInst(s->fAddress, h->second.value));
            } else {
                blk->pushBackInst(st[m]);
            }
        }
        ValueInst* c  = IB::genLoadStackVar(regions[r].clock);
        IfInst*    ii = regions[r].pol ? IB::genIfInst(c, blk, IB::genBlockInst())
                                       : IB::genIfInst(c, IB::genBlockInst(), blk);
        rare.insert(ii);
        code.push_back(ii);
    }
    // Cache updates at the end of each event sample.
    for (auto& k : cacheClocks) {
        BlockInst* blk = IB::genBlockInst();
        for (auto& u : cacheUpdates[k]) {
            blk->pushBackInst(IB::genStoreStructVar(u.first, u.second->clone(new BasicCloneVisitor())));
        }
        ValueInst* c  = IB::genLoadStackVar(k.first);
        IfInst*    ii = k.second ? IB::genIfInst(c, blk, IB::genBlockInst())
                                 : IB::genIfInst(c, IB::genBlockInst(), blk);
        rare.insert(ii);
        code.push_back(ii);
    }
    body->fCode = code;
    return int(regions.size() + cacheClocks.size());
}
