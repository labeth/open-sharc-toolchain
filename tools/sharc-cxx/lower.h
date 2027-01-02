// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
// Lowers Clang's LLVM IR to the C of sharc-cc. The rules of the whole lowering:
//
// - Every pointer is a word address in an `unsigned`, but one that LLVM computes is an
//   `unsigned *`, in which sharc-cc sees the steps of a loop. Every object is whole words, so a byte
//   offset of LLVM is a word offset times four. Only a bit-field is addressed inside a word.
// - An integer of N bits is an `unsigned` (up to 32) or `unsigned long long` (up to 64) whose
//   bits above N are zero.
// - Memory is read and written through casts. sharc-cc assumes nothing from the type of an
//   access, so an object may be declared as an array of `unsigned`.
#pragma once
#include "compat.h"
#include <llvm/ADT/DenseMap.h>
#include <llvm/ADT/DenseSet.h>
#include <llvm/ADT/StringSet.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Operator.h>
#include <llvm/Support/raw_ostream.h>
#include <string>
#include <vector>

namespace llvm {
class Loop;
}

namespace sharc {
constexpr int64_t wordBytes = 4;

// Ends with a message that names the function and the instruction.
[[noreturn]] void unsupported(const llvm::Value *v, llvm::StringRef why = "");

// Is this one of the functions that the plugin puts around address casts? They give their argument.
bool isMarker(const llvm::Function &f);

// What the rest of the tool expects of a module: linked, with its static constructors called
// and no pointer used as an integer behind the source's back.
void prepare(llvm::Module &m);

class Lower {
    llvm::Module &m;
    const llvm::DataLayout &dl;
    llvm::raw_ostream &out;
    llvm::DenseMap<const llvm::Value *, std::string> names;
    llvm::StringSet<> globalNames;
    llvm::DenseSet<const llvm::Value *> counters; // these are an `int` in C

    // A word in memory as a C lvalue, and the byte in it where a bit-field starts.
    struct Place {
        std::string word;
        unsigned byte;
    };
    // The variable part of an address: whole words, and bytes that are whole words only together.
    struct Index {
        std::string words, bytes;
    };
    // One word of an initializer: bits, or the address of an object.
    struct Word {
        uint32_t bits = 0;
        std::string address;
    };

    // values.cpp
    void nameGlobals();
    std::string name(const llvm::Value *v);
    std::string type(llvm::Type *t, bool isSigned = false) const;
    std::string localType(const llvm::Value &v) const;
    std::string local(llvm::Value *v, const llvm::Value &like);
    std::string masked(llvm::Type *t, const std::string &text) const;
    std::string asSigned(llvm::Value *v);
    std::string asWord(llvm::Value *index);
    std::string val(llvm::Value *v);
    std::string constantFloat(const llvm::ConstantFP &f) const;
    std::string constantAddress(llvm::ConstantExpr &c);
    void addTerm(Index &at, llvm::Value *index, int64_t bytes);
    std::string pointerTo(llvm::Value *v);
    std::string step(llvm::GEPOperator &g);
    void fill(std::vector<Word> &words, uint64_t offset, llvm::Constant *c);
    void fillInteger(std::vector<Word> &words, uint64_t offset, const llvm::APInt &value);
    void initializer(llvm::Constant *c);

    // instructions.cpp
    std::string compare(llvm::CmpInst &i);
    std::string binary(llvm::BinaryOperator &i);
    std::string convert(llvm::CastInst &i);
    Place place(llvm::Value *pointer, llvm::Instruction &access);
    bool isNarrow(llvm::Type *t) const;
    std::string load(llvm::LoadInst &i);
    std::string store(llvm::StoreInst &i);
    std::string overflow(llvm::ExtractValueInst &i);
    std::string fillBytes(llvm::MemSetInst &i, uint64_t length);
    std::string memory(llvm::MemIntrinsic &i);
    std::string intrinsic(llvm::CallInst &c);
    std::string arguments(llvm::CallInst &c);
    std::string call(llvm::CallInst &c);
    std::string inlineAsm(llvm::CallInst &c);
    std::string expression(llvm::Instruction &i);

    // loops.cpp
    void countLoop(const llvm::Loop &loop);
    void countLoops(llvm::Function &f);

    // functions.cpp
    void section(const llvm::GlobalObject &g);
    void signature(llvm::Function &f);
    void declareLocal(llvm::Instruction &i);
    void copyArguments(llvm::CallInst &c);
    void edge(llvm::BasicBlock &from, llvm::BasicBlock &to);
    void branch(llvm::Instruction &i);
    void switches(llvm::SwitchInst &s);
    void statement(llvm::Instruction &i);
    void function(llvm::Function &f);
    void variable(llvm::GlobalVariable &g, bool define);

  public:
    // TRLC-LINKS: REQ-TC-1641
    Lower(llvm::Module &m, llvm::raw_ostream &out) : m(m), dl(m.getDataLayout()), out(out) {}
    void emit();
};
} // namespace sharc
