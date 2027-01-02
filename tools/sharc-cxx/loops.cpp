// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
// Loops that count, in the form that sharc-cc gives to the loop hardware.
#include "lower.h"
#include <llvm/Analysis/LoopInfo.h>
#include <llvm/IR/Dominators.h>
#include <llvm/IR/PatternMatch.h>

using namespace llvm;

namespace sharc {
namespace {
// The instruction `i + step` that ends each round of a loop, or null. A step other than 1 must
// not wrap: then `i < n` still ends the loop.
// TRLC-LINKS: REQ-TC-1641
BinaryOperator *increment(const Loop &loop, PHINode &i) {
    auto *latch = loop.getLoopLatch();
    auto *next = latch && i.getParent() == loop.getHeader() ? dyn_cast<BinaryOperator>(i.getIncomingValueForBlock(latch)) : nullptr;
    if (!next || next->getOpcode() != Instruction::Add || !i.getType()->isIntegerTy(32))
        return nullptr;
    if (next->getOperand(0) != &i)
        next->swapOperands();
    auto *step = dyn_cast<ConstantInt>(next->getOperand(1));
    bool known = (step && step->isOne()) || (next->hasNoSignedWrap() && loop.isLoopInvariant(next->getOperand(1)));
    return known && next->getOperand(0) == &i ? next : nullptr;
}

// Turns the test of a header into "another round if $0 < $1".
// TRLC-LINKS: REQ-TC-1641
void normalize(const Loop &loop, Instruction &branch, CmpInst &test) {
    if (!loop.contains(branch.getSuccessor(0))) {
        auto *exit = branch.getSuccessor(0);
        branch.setSuccessor(0, branch.getSuccessor(1));
        branch.setSuccessor(1, exit);
        test.setPredicate(test.getInversePredicate());
    }
    if (!isa<PHINode>(test.getOperand(0)))
        test.swapOperands();
}

// A counter by 1 that must not wrap reaches its end from below, so `!=` means `<`.
// TRLC-LINKS: REQ-TC-1641
void orderByFlags(CmpInst &test, const BinaryOperator &next) {
    if (test.getPredicate() != CmpInst::ICMP_NE || !match(next.getOperand(1), PatternMatch::m_One()))
        return;
    if (next.hasNoSignedWrap())
        test.setPredicate(CmpInst::ICMP_SLT);
    else if (next.hasNoUnsignedWrap())
        test.setPredicate(CmpInst::ICMP_ULT);
}
} // namespace

// Signed counters become an `int` in C: sharc-cc does not look through a conversion.
// TRLC-LINKS: REQ-TC-1641
void Lower::countLoop(const Loop &loop) {
    auto *branch = loop.getHeader()->getTerminator();
    auto *condition = isBranch(*branch) ? branchCondition(*branch) : nullptr;
    auto *test = dyn_cast_or_null<ICmpInst>(condition);
    if (!test || !test->hasOneUse() || !loop.isLoopExiting(loop.getHeader()))
        return;
    normalize(loop, *branch, *test);
    auto *i = dyn_cast<PHINode>(test->getOperand(0));
    auto *next = i ? increment(loop, *i) : nullptr;
    if (!next)
        return;
    orderByFlags(*test, *next);
    if (test->getPredicate() == CmpInst::ICMP_SLT) {
        counters.insert(i);
        counters.insert(next);
    }
}

// TRLC-LINKS: REQ-TC-1641
void Lower::countLoops(Function &f) {
    DominatorTree tree(f);
    LoopInfo loops(tree);
    for (auto *loop : loops.getLoopsInPreorder())
        countLoop(*loop);
}
} // namespace sharc
