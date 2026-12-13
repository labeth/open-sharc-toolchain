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

#include "sir_code_container.hh"
#include "sir_ranges.hh"

#include <cstdlib>

#include "sir_event.hh"
#include "sir_lanes.hh"

#include "exception.hh"
#include "global.hh"

using namespace std;

SirModule* SirCodeContainer::gModule = nullptr;

// TRLC-LINKS: REQ-TC-478
SirCodeContainer::SirCodeContainer(const string& name, int numInputs, int numOutputs,
                                   ostream* out, int sub_container_type)
{
    initialize(numInputs, numOutputs);
    fKlassName        = name;
    fOut              = out;
    fSubContainerType = sub_container_type;
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
CodeContainer* SirCodeContainer::createScalarContainer(const string& name, int sub_container_type)
{
    return new SirCodeContainer(name, 0, 1, fOut, sub_container_type);
}

// TRLC-LINKS: REQ-TC-478, REQ-TC-476
CodeContainer* SirCodeContainer::createContainer(const string& name, int numInputs,
                                                 int numOutputs, ostream* dst)
{
    // What sharc-cc's C path is tested with: scalar code, binary32 (`-single`), the DSP state
    // in one struct. Everything else is refused rather than translated untested.
    if (gGlobal->gVectorSwitch || gGlobal->gOpenMPSwitch || gGlobal->gSchedulerSwitch ||
        gGlobal->gOpenCLSwitch || gGlobal->gCUDASwitch) {
        throw faustexception("ERROR : -lang sir supports the scalar mode only\n");
    }
    if (gGlobal->gFloatSize != 1) {
        throw faustexception("ERROR : -lang sir supports -single only\n");
    }
    if (gGlobal->gMemoryManager >= 0 || gGlobal->gOneSample || gGlobal->gExtControl ||
        gGlobal->gInPlace || gGlobal->gInlineTable) {
        throw faustexception(
            "ERROR : -lang sir does not support -mem, -os, -ec, -inpl or -it (yet)\n");
    }
    gModule = new SirModule();
    return new SirCodeContainer(name, numInputs, numOutputs, dst, kInt);
}

// TRLC-LINKS: REQ-TC-478
dsp_factory_base* SirCodeContainer::produceFactory()
{
    auto* s = dynamic_cast<ostringstream*>(fOut);
    return new text_dsp_factory_aux(fKlassName, "", "", s ? s->str() : "", "");
}

// The struct layout: the fields in declaration order, one word per scalar.
// TRLC-LINKS: REQ-TC-055, REQ-TC-151, REQ-TC-476
void SirCodeContainer::layout()
{
    SirLayout& l = gModule->fLayouts[fKlassName];
    l.fName      = fKlassName;
    for (auto* s : fDeclarationInstructions->fCode) {
        auto* d = dynamic_cast<DeclareVarInst*>(s);
        if (!d) {
            continue;
        }
        if (!d->fAddress->isStruct()) {
            SirInstVisitor::unsupported("a non-struct field declaration");
        }
        string n     = d->getName();
        l.fOffset[n] = l.fWords;
        l.fType[n]   = d->fType;
        l.fOrder.push_back(n);
        l.fWords += sirWords(d->fType);
    }
}

// TRLC-LINKS: REQ-TC-055, REQ-TC-151
void SirCodeContainer::collectFunTypes(BlockInst* block)
{
    for (auto* s : block->fCode) {
        if (auto* f = dynamic_cast<DeclareFunInst*>(s)) {
            gModule->fFunTypes[f->fName] = f->fType;
            if (f->fCode && f->fCode->fCode.size() > 0) {
                gModule->fDefined.insert(sirSym(f->fName));
            }
        }
    }
}

// Words of a global initialiser, or false if it is not a constant.
// TRLC-LINKS: REQ-TC-055, REQ-TC-151
static bool initWords(ValueInst* v, int words, vector<uint32_t>& out)
{
    auto fbits = [](float f) {
        uint32_t b;
        memcpy(&b, &f, 4);
        return b;
    };
    if (auto* a = dynamic_cast<FloatArrayNumInst*>(v)) {
        for (float f : a->fNumTable) {
            out.push_back(fbits(f));
        }
    } else if (auto* a = dynamic_cast<Int32ArrayNumInst*>(v)) {
        for (int i : a->fNumTable) {
            out.push_back(uint32_t(i));
        }
    } else if (auto* f = dynamic_cast<FloatNumInst*>(v)) {
        out.push_back(fbits(f->fNum));
    } else if (auto* i = dynamic_cast<Int32NumInst*>(v)) {
        out.push_back(uint32_t(i->fNum));
    } else {
        return false;
    }
    while (int(out.size()) < words) {
        out.push_back(0);  // C: the rest of an aggregate is zero
    }
    return int(out.size()) == words;
}

// Static tables, waveforms and helper functions of a global declaration block.
// TRLC-LINKS: REQ-TC-055, REQ-TC-151, REQ-TC-477, REQ-TC-476
void SirCodeContainer::globals(BlockInst* block, SirInstVisitor* producer,
                               const set<string>& written)
{
    for (auto* s : block->fCode) {
        if (auto* d = dynamic_cast<DeclareVarInst*>(s)) {
            Address* a = d->fAddress;
            if (!(a->isStaticStruct() || (a->getAccess() & Address::kGlobal))) {
                SirInstVisitor::unsupported("a global declaration of " + d->getName());
            }
            string n     = d->getName();
            int    words = sirWords(d->fType);
            SirVar var;
            var.fKind                 = SirVar::kGlobal;
            var.fType                 = d->fType;
            var.fSym                  = sirSym(n);
            gModule->fGlobalVars[n]   = var;
            stringstream g;
            g << "global @" << var.fSym << ": dm " << words;
            if (d->fValue) {
                vector<uint32_t> w;
                if (!initWords(d->fValue, words, w)) {
                    SirInstVisitor::unsupported("the initialiser of " + n);
                }
                g << " = [";
                for (size_t k = 0; k < w.size(); k++) {
                    g << (k ? ", " : "") << "0x" << hex << w[k] << dec;
                }
                g << "]";
            }
            // Faust's static tables and waveforms: reached only by this module's functions
            // (tables are filled by classInit through fill), and written only while
            // initialising unless compute writes them (rwtable).
            g << " private";
            if (!written.count(n)) {
                g << " init_const";
            }
            gModule->fGlobals.push_back(g.str());
        }
    }
    // A helper (`faustpower2_f`) can be in the global block of the DSP and of a table
    // sub-container; C prints it once too.
    static set<string> emitted;
    for (auto* s : block->fCode) {
        if (auto* f = dynamic_cast<DeclareFunInst*>(s)) {
            if (f->fCode && f->fCode->fCode.size() > 0 && emitted.insert(f->fName).second) {
                producer->function(f, false);
            }
        }
    }
}

// Table sub-containers (rdtable/rwtable generators): the struct, instanceInit and fill, as
// the C backend's CCodeContainer::produceInternal.
// TRLC-LINKS: REQ-TC-055, REQ-TC-151, REQ-TC-477
void SirCodeContainer::produceInternal()
{
    layout();
    collectFunTypes(fExtGlobalDeclarationInstructions);
    collectFunTypes(fGlobalDeclarationInstructions);
    SirInstVisitor producer(gModule);
    producer.setStruct(&gModule->fLayouts[fKlassName]);
    globals(fGlobalDeclarationInstructions, &producer, set<string>());

    Names init_args;
    init_args.push_back(IB::genNamedTyped("dsp", Typed::kObj_ptr));
    init_args.push_back(IB::genNamedTyped("sample_rate", Typed::kInt32));
    BlockInst* init = IB::genBlockInst();
    init->pushBackInst(fInitInstructions);
    init->pushBackInst(fResetUserInterfaceInstructions);
    init->pushBackInst(fClearInstructions);
    init->pushBackInst(IB::genRetInst());
    DeclareFunInst* f_init = IB::genVoidFunction("instanceInit" + fKlassName, init_args, init, false);

    Names fill_args;
    fill_args.push_back(IB::genNamedTyped("dsp", Typed::kObj_ptr));
    fill_args.push_back(IB::genNamedTyped("count", Typed::kInt32));
    fill_args.push_back(IB::genNamedTyped(
        fTableName, fSubContainerType == kInt ? Typed::kInt32_ptr : itfloatptr()));
    BlockInst* fill = IB::genBlockInst();
    fill->pushBackInst(fComputeBlockInstructions);
    fill->pushBackInst(fCurLoop->generateScalarLoop("count"));
    fill->pushBackInst(IB::genRetInst());
    DeclareFunInst* f_fill = IB::genVoidFunction("fill" + fKlassName, fill_args, fill, false);

    for (auto* f : {f_init, f_fill}) {
        gModule->fFunTypes[f->fName] = f->fType;
        gModule->fDefined.insert(sirSym(f->fName));
    }
    // Run from classInit: initialisation functions, the struct reached only through `dsp`.
    map<int, int> na{{0, gModule->fLayouts[fKlassName].fWords}};
    if (na[0] == 0) {
        na.clear();
    }
    producer.function(f_init, false, " init", na);
    producer.function(f_fill, false, " init", na);
}

// TRLC-LINKS: REQ-TC-478
static DeclareFunInst* method(const string& name, const string& klass, Names args,
                              BlockInst* body, Typed* result = nullptr)
{
    if (!result) {
        body->pushBackInst(IB::genRetInst());
        return IB::genVoidFunction(name + klass, args, body, false);
    }
    FunTyped* t = IB::genFunTyped(args, static_cast<BasicTyped*>(result), FunTyped::kDefault);
    return IB::genDeclareFunInst(name + klass, t, body);
}

// TRLC-LINKS: REQ-TC-478
static ValueInst* arg(const string& n)
{
    return IB::genLoadFunArgsVar(n);
}

// ENGMODEL-LINKS: IF-TC-FAUST-SIR, FLOW-TC-FAUST-SIR, DO-TC-FAUST-PROGRAM, DO-TC-SIR-MODULE
// TRLC-LINKS: REQ-TC-478, REQ-TC-477, REQ-TC-153, REQ-TC-152, REQ-TC-410, REQ-TC-363
void SirCodeContainer::produceClass()
{
    const string& K = fKlassName;

    // Every function type first: sub-containers and helpers call each other.
    collectFunTypes(fExtGlobalDeclarationInstructions);
    collectFunTypes(fGlobalDeclarationInstructions);
    for (auto* c : fSubContainers) {
        auto* s = dynamic_cast<SirCodeContainer*>(c);
        collectFunTypes(s->fExtGlobalDeclarationInstructions);
        collectFunTypes(s->fGlobalDeclarationInstructions);
    }

    // Sub containers (table generators), then the globals they and the class share.
    generateSubContainers();
    layout();
    SirInstVisitor producer(gModule);
    SirLayout&     lay = gModule->fLayouts[K];
    producer.setStruct(&lay);
    for (auto* c : fSubContainers) {
        producer.addSubContainer(c->getClassName());
    }
    // What compute writes (the fields and tables it leaves alone are its read-only facts).
    SirAccessScan scan(&lay);
    fComputeBlockInstructions->accept(&scan);
    fCurLoop->generateScalarLoop(fFullCount)->accept(&scan);
    fPostComputeBlockInstructions->accept(&scan);
    globals(fGlobalDeclarationInstructions, &producer, scan.fStoredGlobals);
    // Mirrored lines: guard words after the delay lines whose taps come in groups
    // (crates/sir ring/taps.rs); FAUST_SIR_RING_GUARD caps them per line (default 8, 0: none).
    {
        const char* gv  = getenv("FAUST_SIR_RING_GUARD");
        int         cap = gv ? atoi(gv) : 8;
        lay.fGuard      = scan.guards(cap);
        lay.place();
        int words = 0;
        for (auto& g : lay.fGuard) {
            words += g.second + 1;
        }
        gModule->fHeader.push_back("faust-sir mirrored lines " + to_string(lay.fGuard.size()) +
                                   " extra words " + to_string(words));
    }

    auto dsp = [] {
        Names a;
        a.push_back(IB::genNamedTyped("dsp", Typed::kObj_ptr));
        return a;
    };
    auto dsp_sr = [&dsp] {
        Names a = dsp();
        a.push_back(IB::genNamedTyped("sample_rate", Typed::kInt32));
        return a;
    };
    auto call = [](const string& f, Values args) { return IB::genVoidFunCallInst(f, args); };
    vector<DeclareFunInst*> funs;
    string                  lane_facts;
    string                  range_facts;

    {
        BlockInst* b = IB::genBlockInst();
        b->pushBackInst(IB::genRetInst(IB::genLoadStructVar("fSampleRate")));
        funs.push_back(method("getSampleRate", K, dsp(), b, IB::genInt32Typed()));
    }
    for (auto io : {make_pair(string("getNumInputs"), fNumInputs),
                    make_pair(string("getNumOutputs"), fNumOutputs)}) {
        BlockInst* b = IB::genBlockInst();
        b->pushBackInst(IB::genRetInst(IB::genInt32NumInst(io.second)));
        funs.push_back(method(io.first, K, dsp(), b, IB::genInt32Typed()));
    }
    {
        Names a;
        a.push_back(IB::genNamedTyped("sample_rate", Typed::kInt32));
        BlockInst* b = IB::genBlockInst();
        b->pushBackInst(fStaticInitInstructions);
        b->pushBackInst(fPostStaticInitInstructions);
        funs.push_back(method("classInit", K, a, b));
    }
    {
        BlockInst* b = IB::genBlockInst();
        b->pushBackInst(fResetUserInterfaceInstructions);
        funs.push_back(method("instanceResetUserInterface", K, dsp(), b));
    }
    {
        BlockInst* b = IB::genBlockInst();
        b->pushBackInst(fClearInstructions);
        funs.push_back(method("instanceClear", K, dsp(), b));
    }
    {
        BlockInst* b = IB::genBlockInst();
        b->pushBackInst(fInitInstructions);
        b->pushBackInst(fPostInitInstructions);
        funs.push_back(method("instanceConstants", K, dsp_sr(), b));
    }
    {
        BlockInst* b = IB::genBlockInst();
        b->pushBackInst(call("instanceConstants" + K, {arg("dsp"), arg("sample_rate")}));
        b->pushBackInst(call("instanceResetUserInterface" + K, {arg("dsp")}));
        b->pushBackInst(call("instanceClear" + K, {arg("dsp")}));
        funs.push_back(method("instanceInit", K, dsp_sr(), b));
    }
    {
        BlockInst* b = IB::genBlockInst();
        b->pushBackInst(call("classInit" + K, {arg("sample_rate")}));
        b->pushBackInst(call("instanceInit" + K, {arg("dsp"), arg("sample_rate")}));
        funs.push_back(method("init", K, dsp_sr(), b));
    }
    {
        Names a = dsp();
        a.push_back(IB::genNamedTyped("ui_interface", Typed::kVoid_ptr));
        BlockInst* b = IB::genBlockInst();
        b->pushBackInst(fUserInterfaceInstructions);
        funs.push_back(method("buildUserInterface", K, a, b));
    }
    {
        Names a = dsp();
        a.push_back(IB::genNamedTyped("count", Typed::kInt32));
        a.push_back(IB::genNamedTyped("inputs", Typed::kFloatMacro_ptr_ptr));
        a.push_back(IB::genNamedTyped("outputs", Typed::kFloatMacro_ptr_ptr));
        BlockInst*   b    = IB::genBlockInst();
        ForLoopInst* loop = fCurLoop->generateScalarLoop(fFullCount);
        // Lane groups (sir_lanes.hh), found before the event rewrite moves statements;
        // FAUST_SIR_LANES=0 keeps the declaration order and states none.
        const char* lv = getenv("FAUST_SIR_LANES");
        if (!(lv && string(lv) == "0")) {
            vector<SirLaneGroup> groups = SirLanes::find(loop->fCode, &lay);
            lane_facts                  = SirLanes::place(groups, &lay);
            int pairs                   = SirLanes::interleave(loop->fCode, groups, &lay);
            gModule->fHeader.push_back("faust-sir lanes interleaved pairs " + to_string(pairs));
            size_t lanes                = 0;
            for (auto& g : groups) {
                lanes += g.fLanes.size();
            }
            gModule->fHeader.push_back("faust-sir lanes groups " + to_string(groups.size()) +
                                       " lanes " + to_string(lanes));
        }
        // Event regions (sir_event.hh); FAUST_SIR_EVENTS=0 leaves the loop as the C backend's.
        // FAUST_SIR_EVENTS=1: regions only, no held-value caches.
        const char* ev = getenv("FAUST_SIR_EVENTS");
        string      evs = ev ? string(ev) : "2";
        // the fields the user interface writes are not constants
        set<string> ui;
        struct Zones : public DispatchVisitor {
            using DispatchVisitor::visit;
            set<string>* fZ;
            // TRLC-LINKS: REQ-TC-311
            virtual void visit(AddButtonInst* i) { fZ->insert(i->fZone); }
            // TRLC-LINKS: REQ-TC-311
            virtual void visit(AddSliderInst* i) { fZ->insert(i->fZone); }
            // TRLC-LINKS: REQ-TC-311
            virtual void visit(AddBargraphInst* i) { fZ->insert(i->fZone); }
        } zones;
        zones.fZ = &ui;
        fUserInterfaceInstructions->accept(&zones);
        if (evs != "0") {
            vector<SirEventCache> caches;
            int k = SirEventRewrite::rewrite(loop->fCode, &lay, producer.fRare, ui,
                                             evs == "1" ? nullptr : &caches);
            for (auto& c : caches) {
                lay.fOffset[c.fField] = lay.fWords;
                lay.fType[c.fField]   = c.fType;
                lay.fOrder.push_back(c.fField);
                lay.fWords += sirWords(c.fType);
                scan.fStored.insert(c.fField);
                fClearInstructions->pushBackInst(IB::genStoreStructVar(c.fField, c.fInit));
                fInitInstructions->pushBackInst(
                    IB::genStoreStructVar(c.fField, c.fInit->clone(new BasicCloneVisitor())));
            }
            gModule->fHeader.push_back("faust-sir event regions " + to_string(k) + " caches " +
                                       to_string(caches.size()));
        }
        // Value ranges of the integer fields (sir_ranges.hh), over every method's code as it
        // is emitted; FAUST_SIR_RANGES=0 states none.
        const char* rv = getenv("FAUST_SIR_RANGES");
        if (!(rv && string(rv) == "0")) {
            vector<StatementInst*> all = {fInitInstructions,      fPostInitInstructions,
                                          fResetUserInterfaceInstructions, fClearInstructions,
                                          fComputeBlockInstructions, loop,
                                          fPostComputeBlockInstructions};
            map<string, SirRange> ranges = SirRanges::find(all, &lay, ui);
            range_facts                  = SirRanges::facts(ranges, &lay);
            gModule->fHeader.push_back("faust-sir ranges fields " + to_string(ranges.size()));
        }
        b->pushBackInst(fComputeBlockInstructions);
        b->pushBackInst(loop);
        b->pushBackInst(fPostComputeBlockInstructions);
        funs.push_back(method("compute", K, a, b));
    }
    for (auto* f : funs) {
        gModule->fFunTypes[f->fName] = f->fType;
        gModule->fDefined.insert(sirSym(f->fName));
    }
    gModule->fDefined.insert(sirSym("metadata" + K));

    // metadata (as CCodeContainer::produceMetadata: the top level, authors accumulated)
    vector<pair<string, string>> meta;
    auto                         unq = [](Tree t) {
        stringstream s;
        s << *t;
        string r = s.str();
        if (r.size() >= 2 && r.front() == '"' && r.back() == '"') {
            r = r.substr(1, r.size() - 2);
        }
        return r;
    };
    for (const auto& i : gGlobal->gMetaDataSet) {
        string key = unq(i.first);
        for (auto j = i.second.begin(); j != i.second.end(); j++) {
            bool first = j == i.second.begin();
            if (!first && i.first != tree("author")) {
                break;
            }
            meta.push_back({first ? key : string("contributor"), unq(*j)});
        }
    }
    producer.metadata("metadata" + K, meta);

    // Facts (crates/sir/src/facts.rs). The DSP struct is reached only through `dsp` in every
    // method (the user interface only stores the zone addresses it is given); compute's
    // buffers are separate objects, and so are the arrays of buffer pointers.
    int           W = lay.fWords;
    map<int, int> dsp_only;
    if (W > 0) {
        dsp_only[0] = W;
    }
    string compute_facts;
    {
        // ring buffers: arrays compute indexes only modulo their power-of-two size
        set<string> rings;
        for (auto& m : scan.fMasked) {
            if (m.second && lay.stride(m.first) == 1) {  // not interleaved (sir_lanes.hh)
                auto* a = dynamic_cast<ArrayTyped*>(lay.fType[m.first]);
                compute_facts += " ring %0 " + to_string(lay.fOffset[m.first]) + " " +
                                 to_string(a->fSize) + " " + to_string(lay.guard(m.first));
                rings.insert(m.first);
            }
        }
        // read-only runs: fields compute never writes (constants, sample rate, controls)
        int lo = -1, hi = -1;
        auto flush = [&]() {
            if (lo >= 0 && hi > lo) {
                compute_facts += " ronly %0 " + to_string(lo) + " " + to_string(hi - lo);
            }
            lo = hi = -1;
        };
        for (auto& f : lay.fOrder) {
            int off = lay.fOffset[f], w = sirWords(lay.fType[f]);
            if (scan.fStored.count(f) || rings.count(f) || lay.stride(f) != 1) {
                flush();
                continue;
            }
            if (lo < 0) {
                lo = off;
            }
            hi = off + w;
        }
        flush();
    }
    compute_facts += range_facts + lane_facts;
    for (auto* f : funs) {
        const string& n = f->fName;
        if (n == "compute" + K) {
            map<int, int> na = dsp_only;
            if (fNumInputs > 0) {
                na[2] = fNumInputs;
            }
            if (fNumOutputs > 0) {
                na[3] = fNumOutputs;
            }
            producer.function(f, true, compute_facts, na);
        } else if (n == "buildUserInterface" + K) {
            producer.function(f, true);
        } else if (n == "classInit" + K) {
            producer.function(f, true, " init");
        } else if (n == "getNumInputs" + K || n == "getNumOutputs" + K ||
                   n == "getSampleRate" + K) {
            producer.function(f, true, "", dsp_only);
        } else {
            // instanceConstants, instanceResetUserInterface, instanceClear, instanceInit, init
            producer.function(f, true, " init", dsp_only);
        }
    }

    // Header: what a harness needs to know, and the metadata for licence checks.
    SirLayout& l = gModule->fLayouts[K];
    gModule->fHeader.push_back("Generated by Faust " + string(FAUSTVERSION) +
                               " -lang sir (tools/faust-sir, open-sharc-toolchain)");
    gModule->fHeader.push_back("faust-sir class " + K + " words " + to_string(l.fWords) +
                               " inputs " + to_string(fNumInputs) + " outputs " +
                               to_string(fNumOutputs));
    for (auto& m : meta) {
        auto esc = [](const string& s) {
            string r;
            for (char c : s) {
                if (c == '"' || c == '\\') r += '\\';
                if (c == '\n') {
                    r += "\\n";
                    continue;
                }
                r += c;
            }
            return r;
        };
        gModule->fHeader.push_back("faust-sir declare(\"" + esc(m.first) + "\", \"" +
                                   esc(m.second) + "\")");
    }
    *fOut << gModule->text();
}
