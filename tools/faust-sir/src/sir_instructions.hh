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

#ifndef _SIR_INSTRUCTIONS_H
#define _SIR_INSTRUCTIONS_H

// FIR -> SIR text (crates/sir/src/text.rs in open-sharc-toolchain).
//
// The translation mirrors Faust's C backend (c_instructions.hh) operation for operation, so
// that sharc-cc compiles the result to the same values as Faust's C output: binary32
// arithmetic in Faust's order, C conversions, the same libm calls by their C names. Local
// variables and function arguments live in stack slots (sharc-cc's mem2reg makes SSA of
// them, as it does for cfront's output); conditionals of `select2` are branches, as C's `?:`.

#include <cstdint>
#include <cstring>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>

#include "exception.hh"
#include "instructions.hh"

// A SIR value: its number and type text ("" for none).
struct SirVal {
    int         id = -1;
    std::string ty;
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    bool        ok() const { return id >= 0; }
};

// Word layout of a struct (the DSP class or a table sub-container).
struct SirLayout {
    std::string                         fName;
    std::map<std::string, int>          fOffset;
    std::map<std::string, Typed*>       fType;
    std::vector<std::string>            fOrder;
    int                                 fWords = 0;
    // Fields of interleaved lane pairs (sir_lanes.hh): word i at fOffset + 2 i; absent: 1.
    std::map<std::string, int>          fStride;
    // Ring buffers with guard words (mirrored lines, `ring %0 OFF LEN GUARD`): the GUARD words
    // after the line repeat its first GUARD words, and one scratch word follows them (the
    // mirror store of a word past the guard lands there). Absent: none.
    std::map<std::string, int>          fGuard;
    // TRLC-LINKS: REQ-TC-176
    int stride(const std::string& f) const
    {
        auto it = fStride.find(f);
        return it == fStride.end() ? 1 : it->second;
    }
    // TRLC-LINKS: REQ-TC-363
    int guard(const std::string& f) const
    {
        auto it = fGuard.find(f);
        return it == fGuard.end() ? 0 : it->second;
    }
    // Words field `f` occupies: its type's, and its guard and scratch words.
    int words(const std::string& f) const;
    // Offsets of the fields in `fOrder`, one after the other.
    void place();
};

// What a FIR name refers to inside a function.
struct SirVar {
    enum Kind { kSlot, kField, kGlobal } fKind = kSlot;
    Typed*      fType   = nullptr;
    int         fSlot   = -1;  // kSlot: value holding the slot address
    int         fOffset = 0;   // kField: word offset in the struct
    std::string fSym;          // kGlobal: symbol
};

// Module under construction.
struct SirModule {
    std::vector<std::string>                  fHeader;   // comment lines
    std::vector<std::string>                  fGlobals;  // `global` lines
    std::map<std::string, std::string>        fExterns;  // name -> `extern` line
    std::vector<std::string>                  fFuncs;    // function texts
    std::set<std::string>                     fDefined;  // defined function symbols
    std::set<std::string>                     fHelpers;  // global functions already written
    std::map<std::string, FunTyped*>          fFunTypes; // FIR name -> type, for calls
    std::map<std::string, std::string>        fStrings;  // literal -> symbol
    std::map<std::string, SirLayout>          fLayouts;  // struct name -> layout
    std::map<std::string, SirVar>             fGlobalVars;

    std::string str(const std::string& s);
    std::string text() const;
};

// Text of a FIR scalar type in SIR (empty for void).
std::string sirType(Typed::VarType t);
std::string sirType(Typed* t);
// Words a FIR type occupies in memory.
int sirWords(Typed* t);
// The element type of an array or pointer type (nullptr if none).
Typed* sirElem(Typed* t);
// True for an array type with storage (size > 0).
bool sirIsArray(Typed* t);
// The SIR symbol of a C name (cfront prefixes C names with `_`).
// TRLC-LINKS: REQ-TC-055, REQ-TC-151
inline std::string sirSym(const std::string& c) { return "_" + c; }

class SirInstVisitor : public InstVisitor {
   private:
    struct Block {
        std::vector<std::string> fParams;  // "%n: ty"
        std::vector<std::string> fLines;
        std::string              fTerm;
    };

    SirModule*                     fModule;
    SirLayout*                     fStruct = nullptr;  // layout `dsp` points to
    std::vector<Block>             fBlocks;
    std::vector<std::string>       fSlots;  // slot instructions of the entry block
    int                            fCur    = 0;
    int                            fNext   = 0;
    SirVal                         fVal;            // result of the last expression visited
    std::vector<std::map<std::string, SirVar>> fScopes;
    std::string                    fRetType;
    std::map<std::string, std::string> fSubNews;  // "newX" -> struct X (sub-containers)

    // Emission helpers.
    SirVal      def(const std::string& ty, const std::string& text);
    void        line(const std::string& text);
    int         newBlock();
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    void        setBlock(int b) { fCur = b; }
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    bool        terminated() const { return !fBlocks[fCur].fTerm.empty(); }
    void        term(const std::string& t);
    SirVal      param(int b, const std::string& ty);
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    std::string v(const SirVal& x) const { return "%" + std::to_string(x.id); }
    SirVal      slot(int words);

    SirVal ci(int32_t n);
    SirVal cl(int64_t n);
    SirVal cf(float f);
    SirVal cd(double d);

    // Value conversions.
    SirVal asInt(const SirVal& x);            // i1 -> i32 (C's int of a comparison)
    SirVal asCond(const SirVal& x);           // any scalar -> i1 (C truth value)
    SirVal convert(const SirVal& x, const std::string& ty);
    SirVal eval(ValueInst* inst);

    // Variables and addresses.
    SirVar* lookup(const std::string& name);
    void    declare(const std::string& name, const SirVar& var);
    SirVal  dspPtr();
    // Address of a variable or element, and its element type.
    SirVal  address(Address* a, Typed** ty);
    SirVal  varBase(const std::string& name, SirVar* var);
    SirVal  load(Address* a);
    void    store(Address* a, const SirVal& x);
    // The guard word of a store into a mirrored ring (SirLayout::fGuard): in compute at
    // each store; elsewhere (initialisation, clearing) once before each return
    // ([remirror]), as only compute reads the guard words.
    void    mirror(Address* a, const SirVal& y);
    void    remirror();
    bool                  fMirrorEach = true;
    std::set<std::string> fToMirror;
    SirVal  fIndex;  // the last non-constant index `address` used

    SirVal binop(int opcode, SirVal a, SirVal b);
    SirVal call(const std::string& name, std::vector<SirVal> args);
    void   uiCall(int field, std::vector<SirVal> args);
    SirVal uiArg();
    SirVal zoneAddr(const std::string& zone);

    void genBlock(BlockInst* b);
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    void branchTo(int b) { if (!terminated()) term("br bb" + std::to_string(b) + "()"); }

   public:
    using InstVisitor::visit;

    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    explicit SirInstVisitor(SirModule* m) : fModule(m) {}
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    virtual ~SirInstVisitor() {}

    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    void setStruct(SirLayout* l) { fStruct = l; }
    // `if` statements of event regions (sir_event.hh): their branch gets `cbr.pN`.
    std::set<IfInst*> fRare;
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    void addSubContainer(const std::string& klass) { fSubNews["new" + klass] = klass; }

    // Emits a function (with `export` when exported, `noalias N` on the parameters in
    // `noalias`, by index, and the further attribute text `attrs`).
    void function(DeclareFunInst* inst, bool exported, const std::string& attrs = "",
                  const std::map<int, int>& noalias = std::map<int, int>());

    // Expressions.
    virtual void visit(LoadVarInst* inst);
    virtual void visit(LoadVarAddressInst* inst);
    virtual void visit(TeeVarInst* inst);
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    virtual void visit(FloatNumInst* inst) { fVal = cf(inst->fNum); }
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    virtual void visit(DoubleNumInst* inst) { fVal = cd(inst->fNum); }
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    virtual void visit(Int32NumInst* inst) { fVal = ci(inst->fNum); }
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    virtual void visit(Int64NumInst* inst) { fVal = cl(inst->fNum); }
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    virtual void visit(BoolNumInst* inst) { fVal = ci(inst->fNum ? 1 : 0); }
    virtual void visit(MinusInst* inst);
    SirVal cParse(const std::vector<ValueInst*>& units, const std::vector<int>& ops, size_t& k,
                  int min);
    virtual void visit(BinopInst* inst);
    virtual void visit(::CastInst* inst);
    virtual void visit(BitcastInst* inst);
    virtual void visit(FunCallInst* inst);
    virtual void visit(Select2Inst* inst);

    // Statements.
    virtual void visit(DeclareVarInst* inst);
    virtual void visit(StoreVarInst* inst);
    virtual void visit(DropInst* inst);
    virtual void visit(RetInst* inst);
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    virtual void visit(BlockInst* inst) { genBlock(inst); }
    virtual void visit(IfInst* inst);
    virtual void visit(ControlInst* inst);
    virtual void visit(SwitchInst* inst);
    virtual void visit(ForLoopInst* inst);
    virtual void visit(SimpleForLoopInst* inst);
    virtual void visit(WhileLoopInst* inst);
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    virtual void visit(LabelInst* inst) {}
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    virtual void visit(NullStatementInst* inst) {}
    // TRLC-LINKS: REQ-TC-055, REQ-TC-151
    virtual void visit(DeclareFunInst* inst) {}  // collected by the container

    // User interface.
    virtual void visit(AddMetaDeclareInst* inst);
    virtual void visit(OpenboxInst* inst);
    virtual void visit(CloseboxInst* inst);
    virtual void visit(AddButtonInst* inst);
    virtual void visit(AddSliderInst* inst);
    virtual void visit(AddBargraphInst* inst);
    virtual void visit(AddSoundfileInst* inst);

    // Unsupported FIR (vector mode, soundfiles, iterators).
    // TRLC-LINKS: REQ-TC-476
    virtual void visit(ShiftArrayVarInst* inst) { unsupported("ShiftArrayVarInst"); }
    // TRLC-LINKS: REQ-TC-476
    virtual void visit(IteratorForLoopInst* inst) { unsupported("IteratorForLoopInst"); }
    // TRLC-LINKS: REQ-TC-476
    virtual void visit(FixedPointNumInst* inst) { unsupported("fixed point"); }
    // TRLC-LINKS: REQ-TC-476
    virtual void visit(QuadNumInst* inst) { unsupported("quad"); }

    // TRLC-LINKS: REQ-TC-476
    [[noreturn]] static void unsupported(const std::string& what)
    {
        throw faustexception("ERROR : -lang sir does not support " + what + "\n");
    }

    // Emits a metadata function from gMetaDataSet (as the C backend's produceMetadata).
    void metadata(const std::string& name, const std::vector<std::pair<std::string, std::string>>& kv);
};

// What a function does with the struct fields: the fields it stores, and for each array field
// whether every indexed access masks the index with (size - 1), the ring buffers Faust makes of
// its delay lines (`fVec0[(IOTA0 - k) & 1023]`).
//
// For the guard words of mirrored lines it also measures, per ring field, the largest span of
// the constants of loads whose indexes differ only by a constant (`(IOTA0 - ((i + k) & m)) & m`
// for k = -1..2 spans 3): crates/sir's `delay_taps` reads such a group from one anchor when
// the guard covers the span.
struct SirAccessScan : public DispatchVisitor {
    using DispatchVisitor::visit;
    std::set<std::string>       fStored;
    std::set<std::string>       fStoredGlobals;
    std::map<std::string, bool> fMasked;  // array field -> all accesses masked so far
    std::map<std::string, int>  fSpan;    // ring field -> largest span of a load group
    SirLayout*                  fStruct;
    // field -> index terms -> the constants of its loads
    std::map<std::string, std::map<std::string, std::set<int64_t>>> fTaps;

    // TRLC-LINKS: REQ-TC-477, REQ-TC-363
    explicit SirAccessScan(SirLayout* l) : fStruct(l) {}

    virtual void visit(StoreVarInst* inst);
    virtual void visit(IndexedAddress* inst);
    virtual void visit(LoadVarInst* inst);

    // The guard words of each ring field: its largest load span, at most `cap` and below
    // its length; none when its groups save fewer than kMinSaved tap computations (a mirror
    // store costs about what three taps save: two lone pairs per line run slower, shimmer).
    static const int kMinSaved = 3;
    std::map<std::string, int> guards(int cap) const;
};

#endif
