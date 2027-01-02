// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
// The few places where LLVM 18 to 23 differ for this tool.
#pragma once
#include <llvm/Config/llvm-config.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/PassManager.h>
#if __has_include(<llvm/Plugins/PassPlugin.h>)
#include <llvm/Plugins/PassPlugin.h>
#else
#include <llvm/Passes/PassPlugin.h>
#endif

#if LLVM_VERSION_MAJOR < 18 || LLVM_VERSION_MAJOR > 23
#error "sharc-cxx needs LLVM 18, 19, 20, 21, 22 or 23 (see tools/sharc-cxx/README.md)"
#endif

namespace sharc {
#if LLVM_VERSION_MAJOR >= 23
// TRLC-LINKS: REQ-TC-1641
inline bool isBranch(const llvm::Instruction &i) { return llvm::isa<llvm::CondBrInst, llvm::UncondBrInst>(i); }
// The condition of a two-way branch, null for a plain jump.
// TRLC-LINKS: REQ-TC-1641
inline llvm::Value *branchCondition(const llvm::Instruction &i) {
    auto *b = llvm::dyn_cast<llvm::CondBrInst>(&i);
    return b ? b->getCondition() : nullptr;
}
#else
// TRLC-LINKS: REQ-TC-1641
inline bool isBranch(const llvm::Instruction &i) { return llvm::isa<llvm::BranchInst>(i); }
// TRLC-LINKS: REQ-TC-1641
inline llvm::Value *branchCondition(const llvm::Instruction &i) {
    auto *b = llvm::cast<llvm::BranchInst>(&i);
    return b->isConditional() ? b->getCondition() : nullptr;
}
#endif

// A pass that also runs at -O0.
template <class Pass> struct RequiredPass : llvm::PassInfoMixin<Pass> {
    // TRLC-LINKS: REQ-TC-1641
    static bool isRequired() { return true; }
};
} // namespace sharc
