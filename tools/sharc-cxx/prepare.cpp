// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
// Changes of a linked module before it becomes C.
#include "lower.h"
#include <llvm/Analysis/ValueTracking.h>
#include <llvm/Demangle/Demangle.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/InstIterator.h>
#include <llvm/IR/PassManager.h>
#include <llvm/Transforms/IPO/GlobalDCE.h>

using namespace llvm;

namespace sharc {
namespace {
constexpr const char *runConstructors = "sharc_run_constructors";

// A function of a header or a template is in every object that uses it. Each object keeps its
// own copy: the linker takes a name only once.
// TRLC-LINKS: REQ-TC-1641
void keepLocally(Module &m) {
    for (auto &g : m.global_objects()) {
        auto *v = dyn_cast<GlobalVariable>(&g);
        if (g.hasLinkOnceLinkage() && (!v || v->isConstant())) {
            g.setLinkage(GlobalValue::InternalLinkage);
            g.setComdat(nullptr);
        }
    }
}

// The C of sharc-cc has no second names. Calls go to the function itself, others through a
// function that calls it.
// TRLC-LINKS: REQ-TC-1641
void resolveAliases(Module &m) {
    for (auto &a : make_early_inc_range(m.aliases())) {
        auto *f = dyn_cast<Function>(a.getAliaseeObject());
        if (!f || a.getAliasee() != f)
            unsupported(&a, "a second name of an object");
        a.replaceAllUsesWith(f);
        if (!a.hasLocalLinkage() && !a.hasLinkOnceLinkage()) {
            auto *second = Function::Create(f->getFunctionType(), GlobalValue::ExternalLinkage, "", &m);
            second->takeName(&a);
            SmallVector<Value *> arguments;
            for (auto &argument : second->args())
                arguments.push_back(&argument);
            IRBuilder<> b(BasicBlock::Create(m.getContext(), "", second));
            auto *result = b.CreateCall(f, arguments);
            f->getReturnType()->isVoidTy() ? b.CreateRetVoid() : b.CreateRet(result);
        }
        a.eraseFromParent();
    }
}

// The driver spells #pragma interrupt_complete as an annotation.
// TRLC-LINKS: REQ-TC-1641
void markInterrupts(Module &m) {
    auto *annotations = m.getNamedGlobal("llvm.global.annotations");
    if (!annotations)
        return;
    for (auto &entry : annotations->getInitializer()->operands()) {
        auto *record = cast<ConstantStruct>(entry.get());
        auto *f = dyn_cast<Function>(record->getOperand(0));
        StringRef tag;
        if (!f || !getConstantStringInfo(record->getOperand(1), tag) || tag != "sharc.interrupt")
            continue; // the program's own annotations mean nothing here
        if (!f->arg_empty() || !f->getReturnType()->isVoidTy())
            unsupported(f, "an interrupt handler takes nothing and returns nothing");
        f->addFnAttr(tag);
    }
    annotations->eraseFromParent();
}

// The address that a static initializer stores, as a constant, if it is one.
// TRLC-LINKS: REQ-TC-1641
Constant *constantAddress(Value *v) {
    auto *c = dyn_cast<CallInst>(v);
    auto *f = c ? c->getCalledFunction() : nullptr;
    auto *from = f && isMarker(*f) ? dyn_cast<Constant>(c->getArgOperand(0)) : nullptr;
    if (!from)
        return nullptr;
    if (from->getType()->isPointerTy())
        return ConstantExpr::getPtrToInt(from, c->getType());
    // LLVM's constant addresses count bytes (values.cpp).
    auto *word = dyn_cast<ConstantInt>(from);
    if (!word || word->getZExtValue() >> 30)
        return nullptr;
    return ConstantExpr::getIntToPtr(ConstantInt::get(word->getType(), word->getZExtValue() * wordBytes), c->getType());
}

// Clang says so after the initialization of a constant.
// TRLC-LINKS: REQ-TC-1641
bool isInvariantStart(const Value *v) {
    auto *i = dyn_cast<IntrinsicInst>(v);
    return i && i->getIntrinsicID() == Intrinsic::invariant_start;
}

// `T *const registers = (T *)0x1234` runs as code only because of the marker around the cast.
// It has its initializer again; read it as the constant that it is.
// TRLC-LINKS: REQ-TC-1641
void readAsConstant(GlobalVariable &g) {
    bool onlyRead = all_of(g.users(), [](User *u) {
        auto *load = dyn_cast<LoadInst>(u);
        return load ? load->isSimple() : isInvariantStart(u);
    });
    if (!g.hasLocalLinkage() || !onlyRead || !g.getValueType()->isPointerTy())
        return;
    while (!g.use_empty()) {
        auto *use = cast<Instruction>(g.user_back());
        if (isa<LoadInst>(use))
            use->replaceAllUsesWith(g.getInitializer());
        use->eraseFromParent();
    }
}

// Takes constants out of a static constructor. True if nothing is left of it.
// TRLC-LINKS: REQ-TC-1641
bool foldConstructor(Function &f, std::vector<GlobalVariable *> &folded) {
    for (auto &i : make_early_inc_range(f.getEntryBlock())) {
        auto *c = dyn_cast<CallInst>(&i);
        auto *called = c ? c->getCalledFunction() : nullptr;
        if (called && (isMarker(*called) || isInvariantStart(c)))
            continue;
        auto *store = dyn_cast<StoreInst>(&i);
        auto *g = store && store->isSimple() ? dyn_cast<GlobalVariable>(store->getPointerOperand()) : nullptr;
        auto *address = g ? constantAddress(store->getValueOperand()) : nullptr;
        if (!address || !g->hasInitializer() || !g->getInitializer()->isNullValue() ||
            address->getType() != g->getValueType())
            return isa<ReturnInst>(i);
        g->setInitializer(address);
        folded.push_back(g);
        store->eraseFromParent();
    }
    return false;
}

// The constructors of the module's static objects that are more than constants, in order.
// TRLC-LINKS: REQ-TC-1641
std::vector<Function *> constructors(Module &m) {
    std::vector<std::pair<uint64_t, Function *>> found;
    std::vector<GlobalVariable *> folded;
    if (auto *list = m.getNamedGlobal("llvm.global_ctors")) {
        for (auto &entry : list->getInitializer()->operands()) {
            auto *record = cast<ConstantStruct>(entry.get());
            auto *f = cast<Function>(record->getOperand(1));
            if (!foldConstructor(*f, folded))
                found.emplace_back(cast<ConstantInt>(record->getOperand(0))->getZExtValue(), f);
        }
        list->eraseFromParent();
    }
    for (auto *g : folded)
        readAsConstant(*g);
    llvm::stable_sort(found, less_first());
    std::vector<Function *> order;
    for (auto &[priority, f] : found)
        order.push_back(f);
    return order;
}

// The C start-up code knows no constructors: main() runs them first. If main() is in C, the
// program says where by calling sharc_run_constructors() (include/sharc_cxx.h).
// TRLC-LINKS: REQ-TC-1641
void callConstructors(Module &m) {
    auto order = constructors(m);
    auto *main = m.getFunction("main"), *run = m.getFunction(runConstructors);
    Instruction *at = nullptr;
    if (run) {
        run->setMemoryEffects(MemoryEffects::unknown());
        at = ReturnInst::Create(m.getContext(), BasicBlock::Create(m.getContext(), "", run));
    } else if (main && !main->isDeclaration())
        at = &*main->getEntryBlock().getFirstNonPHIOrDbgOrAlloca();
    else if (!order.empty())
        unsupported(order[0], "a static object needs its constructor to run, and main() is not in these files: "
                              "compile all C++ files together or with -c -emit-llvm, or, with a main() in C, call "
                              "sharc_run_constructors() of sharc_cxx.h");
    for (auto *f : order)
        IRBuilder<>(at).CreateCall(f);
}

// LLVM turns a pointer into an integer when it copies an object as plain memory. That value is
// the word address. An integer that LLVM calculates with counts bytes. Both at once cannot be
// told apart, so arithmetic on such a value has no lowering.
// TRLC-LINKS: REQ-TC-1641
bool onlyMoves(const Use &u) {
    auto *user = u.getUser();
    if (auto *cmp = dyn_cast<ICmpInst>(user))
        return cmp->isEquality();
    return isa<StoreInst, PHINode, SelectInst, ReturnInst, CallBase, IntToPtrInst, FreezeInst>(user);
}

// TRLC-LINKS: REQ-TC-1641
bool isAddressValue(const Value *v) {
    if (auto *c = dyn_cast<ConstantExpr>(v))
        return c->getOpcode() == Instruction::PtrToInt;
    return isa<PtrToIntInst>(v);
}

// TRLC-LINKS: REQ-TC-1641
void refuseAddressArithmetic(Module &m) {
    constexpr const char *why = "arithmetic on the bits of a pointer; cast it with uintptr_t, not through memory";
    for (auto &f : m)
        for (auto &i : instructions(f)) {
            for (auto &u : i.operands())
                if (isAddressValue(u) && !onlyMoves(u))
                    unsupported(&i, why);
            if (isa<IntToPtrInst>(i) && isa<BinaryOperator>(i.getOperand(0)))
                unsupported(&i, why);
        }
}

// TRLC-LINKS: REQ-TC-1641
void removeUnused(Module &m) {
    ModuleAnalysisManager analyses;
    GlobalDCEPass().run(m, analyses);
}

// TRLC-LINKS: REQ-TC-1641
void definePureCall(Module &m) {
    for (auto *name : {"__cxa_pure_virtual", "__cxa_deleted_virtual"})
        if (auto *f = m.getFunction(name); f && f->isDeclaration()) {
            auto *block = BasicBlock::Create(m.getContext(), "", f);
            new UnreachableInst(m.getContext(), block);
            f->setLinkage(GlobalValue::InternalLinkage);
        }
}
} // namespace

// TRLC-LINKS: REQ-TC-1641
void prepare(Module &m) {
    if (!m.getModuleInlineAsm().empty())
        unsupported(UndefValue::get(Type::getInt32Ty(m.getContext())), "asm outside a function");
    if (auto *destructors = m.getNamedGlobal("llvm.global_dtors"))
        unsupported(destructors, "a function that runs at the program's end");
    keepLocally(m);
    resolveAliases(m);
    markInterrupts(m);
    for (auto *list : {"llvm.used", "llvm.compiler.used"})
        if (auto *g = m.getNamedGlobal(list))
            g->eraseFromParent();
    callConstructors(m);
    definePureCall(m);
    removeUnused(m);
    refuseAddressArithmetic(m);
}
} // namespace sharc
