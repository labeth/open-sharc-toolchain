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

#include "sir_lanes.hh"

#include <algorithm>
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <iterator>
#include <list>
#include <map>
#include <set>
#include <sstream>

#include "global.hh"
#include "floats.hh"
#include "fir/fir_instructions.hh"

using namespace std;

namespace {

// ---- what a statement of the loop body writes and reads ------------------------------------

struct Stmt {
    StatementInst* fInst;
    set<string>    fWrites;  // struct fields, locals, buffers (by base name)
    set<string>    fReads;
    set<string>    fLocals;  // loop counters it declares
};

struct Names : public DispatchVisitor {
    using DispatchVisitor::visit;
    Stmt& fS;
    // TRLC-LINKS: REQ-TC-153
    explicit Names(Stmt& s) : fS(s) {}

    // The base name of `a` into `into` (loop counters and arguments are not names here), and
    // the reads of its indices.
    // TRLC-LINKS: REQ-TC-153
    void use(Address* a, set<string>& into)
    {
        if (auto* x = dynamic_cast<IndexedAddress*>(a)) {
            for (auto* i : x->fIndices) {
                i->accept(this);
            }
            use(x->fAddress, into);
            return;
        }
        auto* n = dynamic_cast<NamedAddress*>(a);
        if (n && !(n->getAccess() & (Address::kLoop | Address::kFunArgs))) {
            into.insert(n->fName);
        }
    }
    // TRLC-LINKS: REQ-TC-153
    virtual void visit(LoadVarInst* i) { use(i->fAddress, fS.fReads); }
    // TRLC-LINKS: REQ-TC-153
    virtual void visit(LoadVarAddressInst* i) { use(i->fAddress, fS.fReads); }
    // TRLC-LINKS: REQ-TC-153
    virtual void visit(StoreVarInst* i)
    {
        use(i->fAddress, fS.fWrites);
        i->fValue->accept(this);
    }
    // TRLC-LINKS: REQ-TC-153
    virtual void visit(TeeVarInst* i)
    {
        use(i->fAddress, fS.fWrites);
        i->fValue->accept(this);
    }
    // TRLC-LINKS: REQ-TC-153
    virtual void visit(DeclareVarInst* i)
    {
        auto* n = dynamic_cast<NamedAddress*>(i->fAddress);
        if (n && (n->getAccess() & Address::kLoop)) {
            fS.fLocals.insert(n->fName);
        } else {
            use(i->fAddress, fS.fWrites);
        }
        if (i->fValue) {
            i->fValue->accept(this);
        }
    }
};

// `name` is `prefix` followed by a channel number: that number, else -1.
// TRLC-LINKS: REQ-TC-153
int channel(const string& name, const string& prefix)
{
    if (name.compare(0, prefix.size(), prefix) != 0 || name.size() == prefix.size()) {
        return -1;
    }
    for (size_t k = prefix.size(); k < name.size(); k++) {
        if (!isdigit((unsigned char)name[k])) {
            return -1;
        }
    }
    return stoi(name.substr(prefix.size()));
}

// TRLC-LINKS: REQ-TC-153
string firText(StatementInst* s)
{
    stringstream    out;
    FIRInstVisitor  v(&out);
    s->accept(&v);
    return out.str();
}

// A root's candidate lane: its canonical text and its block.
struct Candidate {
    string  fText;
    SirLane fLane;
};

struct Renamer;

class Finder {
    SirLayout*                 fLay;
    vector<Stmt>               fStmts;
    map<string, string>        fParent;   // union-find over co-written names
    map<string, set<string>>   fDeps;     // unit -> units it reads
    map<string, vector<string>> fMembers;  // unit -> its names
    vector<string>             fUnits;    // in order of first write

    // TRLC-LINKS: REQ-TC-153
    string unit(const string& n)
    {
        string& p = fParent[n];
        if (p.empty() || p == n) {
            p = n;
            return n;
        }
        p = unit(p);
        return p;
    }
    // TRLC-LINKS: REQ-TC-153
    bool mutableName(const string& n) const { return fParent.count(n) > 0; }
    // TRLC-LINKS: REQ-TC-153
    bool isField(const string& n) const { return fLay->fOffset.count(n) > 0; }

    void collect(BlockInst* body);
    void link();
    set<string> cone(const string& root);
    void expand(const string& u, vector<string>& out, set<string>& seen);
    vector<Candidate> candidates(const vector<vector<string>>& clusters);
    Candidate canon(const set<string>& priv, const set<string>& consts);
    string    renameText(const string& text, const function<bool(const string&)>& own,
                         Renamer& r);
    string    renamed(const string& tok, Renamer& r);
    set<string> externals(const set<string>& priv);

   public:
    // TRLC-LINKS: REQ-TC-153
    Finder(BlockInst* body, SirLayout* lay) : fLay(lay)
    {
        collect(body);
        link();
    }
    vector<SirLaneGroup> groups(const vector<vector<string>>& clusters);
    vector<string>       outputRoots();
    vector<string>       fieldRoots(const vector<string>& outputs);
    vector<string>       deeperRoots(const vector<string>& roots);
    vector<vector<string>> clusters(const vector<string>& roots);
};

// TRLC-LINKS: REQ-TC-153
void Finder::collect(BlockInst* body)
{
    for (auto* s : body->fCode) {
        Stmt st;
        st.fInst = s;
        Names n(st);
        s->accept(&n);
        if (!st.fWrites.empty()) {
            fStmts.push_back(st);
        }
    }
}

// Units (names written together), and what each unit reads.
// TRLC-LINKS: REQ-TC-153
void Finder::link()
{
    for (auto& s : fStmts) {
        for (auto& w : s.fWrites) {
            string first = unit(*s.fWrites.begin());
            fParent[unit(w)] = first;
        }
    }
    for (auto& s : fStmts) {
        string u = unit(*s.fWrites.begin());
        if (fMembers.find(u) == fMembers.end()) {
            fUnits.push_back(u);
        }
        auto& m = fMembers[u];
        for (auto& w : s.fWrites) {
            if (find(m.begin(), m.end(), w) == m.end()) {
                m.push_back(w);
            }
        }
        for (auto& r : s.fReads) {
            if (mutableName(r)) {
                fDeps[u].insert(unit(r));
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-153
set<string> Finder::cone(const string& root)
{
    set<string>    seen{root};
    vector<string> work{root};
    while (!work.empty()) {
        string u = work.back();
        work.pop_back();
        for (auto& d : fDeps[u]) {
            if (seen.insert(d).second) {
                work.push_back(d);
            }
        }
    }
    return seen;
}

// TRLC-LINKS: REQ-TC-153
vector<string> Finder::outputRoots()
{
    vector<string> roots;
    for (auto& u : fUnits) {
        for (auto& n : fMembers[u]) {
            if (channel(n, "output") >= 0) {
                roots.push_back(u);
                break;
            }
        }
    }
    return roots;
}

// The units holding a struct field reached from `u` through locals and buffers only.
// TRLC-LINKS: REQ-TC-153
void Finder::expand(const string& u, vector<string>& out, set<string>& seen)
{
    if (!seen.insert(u).second) {
        return;
    }
    const auto& m     = fMembers[u];
    bool        field = any_of(m.begin(), m.end(), [this](const string& n) { return isField(n); });
    if (field) {
        out.push_back(u);
        return;
    }
    for (auto& d : fDeps[u]) {
        expand(d, out, seen);
    }
}

// TRLC-LINKS: REQ-TC-153
vector<string> Finder::fieldRoots(const vector<string>& outputs)
{
    vector<string> out;
    set<string>    seen;
    for (auto& o : outputs) {
        expand(o, out, seen);
    }
    // in program order
    vector<string> roots;
    for (auto& u : fUnits) {
        if (find(out.begin(), out.end(), u) != out.end()) {
            roots.push_back(u);
        }
    }
    return roots;
}

// The names a root's private statements read that no statement of the loop writes (fields,
// buffers, values computed before the loop).
// TRLC-LINKS: REQ-TC-153
set<string> Finder::externals(const set<string>& priv)
{
    set<string> ext;
    for (auto& s : fStmts) {
        if (!priv.count(unit(*s.fWrites.begin()))) {
            continue;
        }
        for (auto& r : s.fReads) {
            if (!mutableName(r)) {
                ext.insert(r);
            }
        }
    }
    return ext;
}

// Renaming of a root's own names by first occurrence, and what they tell about its lane.
struct Renamer {
    map<string, string> fNames;
    vector<int>         fIns;
    stringstream        fTypes;
    Candidate           fC;
};

// The token at `k` of `text` (an identifier) and the index after it.
// TRLC-LINKS: REQ-TC-153
size_t tokenEnd(const string& text, size_t k)
{
    while (k < text.size() && (isalnum((unsigned char)text[k]) || text[k] == '_')) {
        k++;
    }
    return k;
}

// The canonical text of the statements writing the units `priv`, with their names, the
// constants `consts` and loop counters renamed by first occurrence, and float literals as K
// (a filter bank's bands differ in their coefficients); and the lane's block.
// TRLC-LINKS: REQ-TC-153
Candidate Finder::canon(const set<string>& priv, const set<string>& consts)
{
    Renamer r;
    for (auto& s : fStmts) {
        if (!priv.count(unit(*s.fWrites.begin()))) {
            continue;
        }
        auto own = [&](const string& t) {
            return (mutableName(t) && priv.count(unit(t))) || consts.count(t) ||
                   s.fLocals.count(t);
        };
        r.fC.fText += renameText(firText(s.fInst), own, r) + "\n";
        r.fC.fLane.fStmts.push_back(s.fInst);
    }
    r.fC.fText += r.fTypes.str();
    r.fC.fLane.fIn = r.fIns.size() == 1 ? r.fIns[0] : -1;
    if (r.fC.fLane.fOut < 0) {
        r.fC.fLane.fOut = -1;
    }
    return r.fC;
}

// TRLC-LINKS: REQ-TC-153
string Finder::renameText(const string& text, const function<bool(const string&)>& own,
                          Renamer& r)
{
    string out;
    for (size_t k = 0; k < text.size();) {
        if (!(isalpha((unsigned char)text[k]) || text[k] == '_')) {
            out += text[k++];
            continue;
        }
        size_t e   = tokenEnd(text, k);
        string tok = text.substr(k, e - k);
        k          = e;
        if ((tok == "Float" || tok == "Double") && k < text.size() && text[k] == '(') {
            k = text.find(')', k) + 1;
            out += tok + "(K)";
        } else {
            out += own(tok) ? renamed(tok, r) : tok;
        }
    }
    return out;
}

// The new name of one of the root's own names `tok`, noting its field, input or output.
// TRLC-LINKS: REQ-TC-153
string Finder::renamed(const string& tok, Renamer& r)
{
    auto it = r.fNames.find(tok);
    if (it != r.fNames.end()) {
        return it->second;
    }
    string n       = "$" + to_string(r.fNames.size());
    r.fNames[tok]  = n;
    if (isField(tok)) {
        FIRInstVisitor tv(&r.fTypes);
        r.fC.fLane.fFields.push_back(tok);
        r.fTypes << n << ":" << tv.generateType(fLay->fType[tok]) << ";";
    }
    if (channel(tok, "input") >= 0) {
        r.fIns.push_back(channel(tok, "input"));
    }
    if (channel(tok, "output") >= 0) {
        int& o = r.fC.fLane.fOut;
        o      = o == -1 ? channel(tok, "output") : -2;
    }
    return n;
}

// TRLC-LINKS: REQ-TC-153
vector<Candidate> Finder::candidates(const vector<vector<string>>& clusters)
{
    map<string, int> readers;  // unit -> clusters reading it
    vector<set<string>> cones;
    for (auto& c : clusters) {
        set<string> all;
        for (auto& r : c) {
            set<string> one = cone(r);
            all.insert(one.begin(), one.end());
        }
        cones.push_back(all);
        for (auto& u : all) {
            readers[u]++;
        }
    }
    vector<set<string>> privs, exts;
    map<string, int>    extReaders;
    for (auto& c : cones) {
        set<string> p;
        for (auto& u : c) {
            if (readers[u] == 1) {
                p.insert(u);
            }
        }
        privs.push_back(p);
        exts.push_back(externals(p));
        for (auto& x : exts.back()) {
            extReaders[x]++;
        }
    }
    vector<Candidate> out;
    for (size_t k = 0; k < clusters.size(); k++) {
        set<string> consts;
        for (auto& x : exts[k]) {
            if (extReaders[x] == 1) {
                consts.insert(x);
            }
        }
        out.push_back(canon(privs[k], consts));
    }
    return out;
}

// The fields the roots' own statements read through locals (one level below `roots`: a
// band's state read by a selection that combines the bands).
// TRLC-LINKS: REQ-TC-153
vector<string> Finder::deeperRoots(const vector<string>& roots)
{
    vector<string> out;
    set<string>    seen(roots.begin(), roots.end());
    for (auto& r : roots) {
        for (auto& d : fDeps[r]) {
            if (!seen.count(d)) {
                expand(d, out, seen);
            }
        }
    }
    vector<string> ordered;
    for (auto& u : fUnits) {
        if (find(out.begin(), out.end(), u) != out.end()) {
            ordered.push_back(u);
        }
    }
    return ordered;
}

// The roots of one channel together: a unit that two or three groups of roots read joins
// them (a band's filter state read by its period, its flag and its level), smallest reader
// sets first; one that more groups read is a common input (the filtered input, the gate).
// TRLC-LINKS: REQ-TC-153
vector<vector<string>> Finder::clusters(const vector<string>& roots)
{
    size_t                    n = roots.size();
    vector<size_t>            parent(n);
    map<string, set<size_t>> readers;
    for (size_t k = 0; k < n; k++) {
        parent[k] = k;
        for (auto& u : cone(roots[k])) {
            readers[u].insert(k);
        }
    }
    function<size_t(size_t)> top = [&](size_t k) { return parent[k] == k ? k : parent[k] = top(parent[k]); };
    vector<pair<size_t, string>> order;
    for (auto& r : readers) {
        if (r.second.size() >= 2) {
            order.push_back({r.second.size(), r.first});
        }
    }
    sort(order.begin(), order.end());
    for (auto& o : order) {
        set<size_t> touched;
        for (auto k : readers[o.second]) {
            touched.insert(top(k));
        }
        if (touched.size() <= 3) {
            for (auto t : touched) {
                parent[t] = *touched.begin();
            }
        }
    }
    map<size_t, vector<string>> by;
    for (size_t k = 0; k < n; k++) {
        by[top(k)].push_back(roots[k]);
    }
    vector<vector<string>> out;
    for (auto& b : by) {
        out.push_back(b.second);
    }
    return out;
}

// TRLC-LINKS: REQ-TC-153
vector<vector<string>> singletons(const vector<string>& roots)
{
    vector<vector<string>> out;
    for (auto& r : roots) {
        out.push_back({r});
    }
    return out;
}

// TRLC-LINKS: REQ-TC-153
vector<SirLaneGroup> Finder::groups(const vector<vector<string>>& clusters)
{
    vector<Candidate>    cs = candidates(clusters);
    vector<SirLaneGroup> gs;
    vector<bool>         used(cs.size(), false);
    for (size_t a = 0; a < cs.size(); a++) {
        if (used[a] || cs[a].fLane.fFields.empty()) {
            continue;
        }
        SirLaneGroup g;
        for (size_t b = a; b < cs.size(); b++) {
            if (!used[b] && cs[b].fText == cs[a].fText) {
                used[b] = true;
                g.fLanes.push_back(cs[b].fLane);
            }
        }
        if (g.fLanes.size() >= 2) {
            gs.push_back(g);
        }
    }
    return gs;
}

// TRLC-LINKS: REQ-TC-153
int words(const vector<SirLaneGroup>& gs, SirLayout* lay)
{
    int n = 0;
    for (auto& g : gs) {
        for (auto& l : g.fLanes) {
            for (auto& f : l.fFields) {
                n += sirWords(lay->fType[f]);
            }
        }
    }
    return n;
}

// Lane pairs are interleaved word by word (stride 2) when every field's words are single
// scalars (one-word values or arrays of them): a two-word value would be split.
// FAUST_SIR_PAIR=0 keeps the blocks.
// TRLC-LINKS: REQ-TC-176
bool interleavable(const SirLaneGroup& g, SirLayout* l)
{
    const char* e = getenv("FAUST_SIR_PAIR");
    if (e && string(e) == "0") {
        return false;
    }
    for (auto& f : g.fLanes[0].fFields) {
        Typed* t = l->fType[f];
        Typed* s = sirIsArray(t) ? sirElem(t) : t;
        if (!s || sirIsArray(s) || sirWords(s) != 1) {
            return false;
        }
    }
    return true;
}

// Lays out lanes `a` and `b` word by word from the end of the struct: word i of a field of
// `a` at P + 2 i, of `b` at P + 2 i + 1 (the same quantity of both lanes in adjacent words, so
// one SIMD access moves both, PGR table 6-4).
// TRLC-LINKS: REQ-TC-176
void interleaveLayout(const SirLane& a, const SirLane& b, SirLayout* l)
{
    int base = l->fWords;
    int w    = 0;
    for (size_t k = 0; k < a.fFields.size(); k++) {
        const string& fa = a.fFields[k];
        const string& fb = b.fFields[k];
        l->fOffset[fa]   = base + 2 * w;
        l->fOffset[fb]   = base + 2 * w + 1;
        l->fStride[fa]   = 2;
        l->fStride[fb]   = 2;
        l->fGuard.erase(fa);  // an interleaved line is no ring (no guard words)
        l->fGuard.erase(fb);
        w += sirWords(l->fType[fa]);
    }
    l->fWords = base + 2 * w;
}

}  // namespace

// TRLC-LINKS: REQ-TC-153
vector<SirLaneGroup> SirLanes::find(BlockInst* body, SirLayout* layout)
{
    Finder         f(body, layout);
    vector<string> outputs = f.outputRoots();
    vector<string> fields  = f.fieldRoots(outputs);
    auto           level0  = f.groups(singletons(outputs));
    auto           level1  = f.groups(singletons(fields));
    auto           best    = words(level1, layout) > words(level0, layout) ? level1 : level0;
    // channels with several state fields each, and one level deeper (sir_lanes.hh)
    for (auto& g : {f.groups(f.clusters(fields)), f.groups(f.clusters(f.deeperRoots(fields)))}) {
        if (words(g, layout) > words(best, layout)) {
            best = g;
        }
    }
    return best;
}

// TRLC-LINKS: REQ-TC-153, REQ-TC-176
string SirLanes::place(const vector<SirLaneGroup>& groups, SirLayout* l)
{
    set<string> inLane;
    for (auto& g : groups) {
        for (auto& ln : g.fLanes) {
            inLane.insert(ln.fFields.begin(), ln.fFields.end());
        }
    }
    vector<string> order;
    for (auto& f : l->fOrder) {
        if (!inLane.count(f)) {
            order.push_back(f);
        }
    }
    l->fWords = 0;
    for (auto& f : order) {
        l->fOffset[f] = l->fWords;
        l->fWords += l->words(f);
    }
    for (auto& g : groups) {
        bool pair = interleavable(g, l);
        for (size_t k = 0; k < g.fLanes.size(); k++) {
            if (pair && k + 1 < g.fLanes.size()) {
                interleaveLayout(g.fLanes[k], g.fLanes[k + 1], l);
                order.insert(order.end(), g.fLanes[k].fFields.begin(), g.fLanes[k].fFields.end());
                order.insert(order.end(), g.fLanes[k + 1].fFields.begin(),
                             g.fLanes[k + 1].fFields.end());
                k++;
                continue;
            }
            for (auto& f : g.fLanes[k].fFields) {
                order.push_back(f);
                l->fOffset[f] = l->fWords;
                l->fWords += l->words(f);
            }
        }
    }
    l->fOrder = order;
    string facts;
    for (auto& g : groups) {
        auto list = [&g](auto get) {
            string s;
            for (auto& ln : g.fLanes) {
                int v = get(ln);
                if (v < 0) {
                    return string();
                }
                s += (s.empty() ? "" : " ") + to_string(v);
            }
            return "[" + s + "]";
        };
        int width = 0;
        for (auto& f : g.fLanes[0].fFields) {
            width += sirWords(l->fType[f]);
        }
        string offs = list([l](const SirLane& ln) { return l->fOffset[ln.fFields[0]]; });
        string ins  = list([](const SirLane& ln) { return ln.fIn; });
        string outs = list([](const SirLane& ln) { return ln.fOut; });
        string strd = list([l](const SirLane& ln) { return l->stride(ln.fFields[0]); });
        facts += " lanes %0 " + to_string(width) + " " + offs;
        facts += ins.empty() ? "" : " in " + ins;
        facts += outs.empty() ? "" : " out " + outs;
        facts += strd.find('2') == string::npos ? "" : " stride " + strd;
    }
    return facts;
}

namespace {

// The names statement `s` writes and reads.
// TRLC-LINKS: REQ-TC-153
Stmt names(StatementInst* s)
{
    Stmt st;
    st.fInst = s;
    Names n(st);
    s->accept(&n);
    return st;
}

// TRLC-LINKS: REQ-TC-153
bool meets(const set<string>& a, const set<string>& b)
{
    return any_of(a.begin(), a.end(), [&b](const string& x) { return b.count(x) > 0; });
}

// Interleaves lane `b`'s statements after `a`'s in `code` when every other statement that
// conflicts with one of `b`'s (one writes what the other reads or writes) stays on the same
// side of it (see SirLanes::interleave).
// TRLC-LINKS: REQ-TC-176
bool interleavePair(list<StatementInst*>& code, const SirLane& a, const SirLane& b)
{
    if (a.fStmts.size() != b.fStmts.size() || a.fStmts.empty()) {
        return false;
    }
    // Only lanes with branches inside (selects, conditionals): without, a lane's code is one
    // straight run that the compiler pairs where it is.
    bool branches = any_of(a.fStmts.begin(), a.fStmts.end(), [](StatementInst* s) {
        string t = firText(s);
        return t.find("Select2Inst") != string::npos || t.find("IfInst") != string::npos;
    });
    if (!branches) {
        return false;
    }
    map<StatementInst*, int> pos;
    for (auto* s : code) {
        pos[s] = int(pos.size());
    }
    set<StatementInst*> own(a.fStmts.begin(), a.fStmts.end());
    own.insert(b.fStmts.begin(), b.fStmts.end());
    for (auto* s : own) {
        if (!pos.count(s)) {
            return false;
        }
    }
    for (size_t j = 0; j < b.fStmts.size(); j++) {
        Stmt bj  = names(b.fStmts[j]);
        int  old = pos[b.fStmts[j]];
        // its new place: right after a's statement j (between it and a's next one)
        double now = pos[a.fStmts[j]] + 0.5;
        for (auto* x : code) {
            if (own.count(x)) {
                continue;
            }
            Stmt st       = names(x);
            bool conflict = meets(st.fWrites, bj.fReads) || meets(st.fReads, bj.fWrites) ||
                            meets(st.fWrites, bj.fWrites);
            if (conflict && ((pos[x] < old) != (pos[x] < now))) {
                if (getenv("FAUST_SIR_DEBUG")) {
                    fprintf(stderr, "lanes: no interleave: %s", firText(x).c_str());
                }
                return false;
            }
        }
    }
    for (size_t i = 0; i < a.fStmts.size(); i++) {
        code.remove(b.fStmts[i]);
        auto at = find(code.begin(), code.end(), a.fStmts[i]);
        code.insert(next(at), b.fStmts[i]);
    }
    return true;
}

}  // namespace

// TRLC-LINKS: REQ-TC-176
int SirLanes::interleave(BlockInst* body, const vector<SirLaneGroup>& groups, SirLayout* l)
{
    const char* e = getenv("FAUST_SIR_INTERLEAVE");
    if (e && string(e) == "0") {
        return 0;
    }
    int n = 0;
    for (auto& g : groups) {
        for (size_t k = 0; k + 1 < g.fLanes.size(); k += 2) {
            if (l->stride(g.fLanes[k].fFields[0]) == 2) {
                n += interleavePair(body->fCode, g.fLanes[k], g.fLanes[k + 1]);
            }
        }
    }
    return n;
}
