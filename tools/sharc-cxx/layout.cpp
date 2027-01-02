// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
// Clang plugin: the data model of the SHARC on Clang's i386 carrier. Clang counts bytes of 8
// bits; a SHARC word is four of them, and every object is a whole number of words.
//
// Two units meet here. In LLVM IR an address difference counts bytes, in the program it counts
// words. Casts between pointers and integers and differences of pointers, as the source wrote
// them, therefore become calls of marker functions that LLVM cannot look through and
// sharc-lower turns into plain moves.
#include "compat.h"
#include <clang/AST/ASTMutationListener.h>
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/Basic/Builtins.h>
#include <clang/Basic/TargetInfo.h>
#include <clang/Frontend/CompilerInstance.h>
#include <clang/Frontend/FrontendPluginRegistry.h>
#include <clang/Lex/Preprocessor.h>
#include <llvm/Demangle/Demangle.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/InstIterator.h>
#include <llvm/Passes/PassBuilder.h>
#include <map>

namespace {
constexpr unsigned wordBits = 32, wordBytes = 4;

// The driver feeds Clang one preprocessed file. Look up the mode at the definition, not at the
// most recently lexed token (which can be lookahead).
enum class Mode { Default, Space, Speed };
using Modes = std::map<unsigned, Mode>;
class Optimize : public clang::PragmaHandler {
    Modes &modes;
    Mode mode;

  public:
    // TRLC-LINKS: REQ-TC-1641
    Optimize(llvm::StringRef name, Modes &modes, Mode mode) : PragmaHandler(name), modes(modes), mode(mode) {}
    // TRLC-LINKS: REQ-TC-1641
    void HandlePragma(clang::Preprocessor &pp, clang::PragmaIntroducer intro, clang::Token &) override {
        modes[pp.getSourceManager().getFileOffset(intro.Loc)] = mode;
    }
};

// An empty class is one byte to Clang. Give every class whole words, before its first use.
class WholeWords : public clang::ASTMutationListener {
    // TRLC-LINKS: REQ-TC-1641
    void CompletedTagDefinition(const clang::TagDecl *tag) override {
        auto *r = const_cast<clang::CXXRecordDecl *>(llvm::dyn_cast<clang::CXXRecordDecl>(tag));
        if (!r || r->isDependentContext())
            return;
        auto &ctx = r->getASTContext();
        auto *bytes = clang::IntegerLiteral::Create(ctx, llvm::APInt(32, wordBytes), ctx.UnsignedIntTy, r->getLocation());
        r->addAttr(clang::AlignedAttr::CreateImplicit(ctx, true, bytes, r->getSourceRange()));
    }
};

class WordModel : public clang::ASTConsumer, public clang::RecursiveASTVisitor<WordModel> {
    clang::ASTContext &ctx;
    clang::DiagnosticsEngine &diags;
    Modes modes;
    llvm::StringMap<clang::FunctionDecl *> markers;
    WholeWords wholeWords;
    // Bodies that a later constant expression may still evaluate: changed after the last one.
    std::vector<clang::Decl *> evaluated;

    // TRLC-LINKS: REQ-TC-1641
    clang::Expr *mark(llvm::StringRef name, clang::Expr *arg) {
        auto *f = markers.lookup(name);
        auto loc = arg->getExprLoc();
        auto *ref = new (ctx) clang::DeclRefExpr(ctx, f, false, f->getType(), clang::VK_LValue, loc);
        auto *fn = clang::ImplicitCastExpr::Create(ctx, ctx.getPointerType(f->getType()),
                                                   clang::CK_FunctionToPointerDecay, ref, nullptr, clang::VK_PRValue, {});
        return clang::CallExpr::Create(ctx, fn, {arg}, f->getReturnType(), clang::VK_PRValue, loc, {});
    }
    // TRLC-LINKS: REQ-TC-1641
    clang::Expr *convert(clang::Expr *e, clang::QualType type) {
        return clang::ImplicitCastExpr::Create(ctx, type, clang::CK_IntegralCast, e, nullptr, clang::VK_PRValue, {});
    }
    // TRLC-LINKS: REQ-TC-1641
    bool refuse(clang::SourceLocation loc, llvm::StringRef what) {
        diags.Report(loc, diags.getCustomDiagID(clang::DiagnosticsEngine::Error, "sharc-cxx: %0")) << what;
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool isSubWord(clang::QualType ty) const {
        ty = ty.getNonReferenceType();
        if (ty->isDependentType() || ty->isIncompleteType() || ty->isUndeducedType() || ty->isFunctionType())
            return false;
        auto info = ctx.getTypeInfo(ty);
        return info.Width % wordBits || info.Align % wordBits;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool checkWords(clang::SourceLocation loc, clang::QualType ty) {
        if (isSubWord(ty))
            refuse(loc, "sub-word layout for '" + ty.getAsString() + "' is unsupported");
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    void setMode(clang::FunctionDecl *f) {
        auto &sm = ctx.getSourceManager();
        auto it = modes.upper_bound(sm.getFileOffset(f->getBeginLoc()));
        // A pragma inside a body cannot change the next definition.
        it = modes.erase(it, modes.upper_bound(sm.getFileOffset(f->getEndLoc())));
        if (it == modes.begin())
            return;
        Mode mode = std::prev(it)->second;
        if (mode == Mode::Space)
            f->addAttr(clang::MinSizeAttr::CreateImplicit(ctx));
        if (mode == Mode::Speed)
            f->addAttr(clang::HotAttr::CreateImplicit(ctx));
    }

  public:
    // TRLC-LINKS: REQ-TC-1641
    explicit WordModel(clang::CompilerInstance &ci) : ctx(ci.getASTContext()), diags(ci.getDiagnostics()) {
        auto &pp = ci.getPreprocessor();
        pp.AddPragmaHandler(new Optimize("optimize_for_space", modes, Mode::Space));
        pp.AddPragmaHandler(new Optimize("optimize_for_speed", modes, Mode::Speed));
        pp.AddPragmaHandler(new Optimize("optimize_as_cmd_line", modes, Mode::Default));
    }
    // TRLC-LINKS: REQ-TC-1641
    clang::ASTMutationListener *GetASTMutationListener() override { return &wholeWords; }
    // TRLC-LINKS: REQ-TC-1641
    bool shouldVisitTemplateInstantiations() const { return true; }
    // TRLC-LINKS: REQ-TC-1641
    bool HandleTopLevelDecl(clang::DeclGroupRef group) override {
        for (auto *decl : group) {
            auto *f = llvm::dyn_cast<clang::FunctionDecl>(decl);
            if (f && f->isConstexpr())
                evaluated.push_back(decl);
            else
                TraverseDecl(decl);
        }
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    void HandleCXXStaticMemberVarInstantiation(clang::VarDecl *v) override { TraverseDecl(v); }
    // TRLC-LINKS: REQ-TC-1641
    void HandleTranslationUnit(clang::ASTContext &) override {
        for (auto *decl : evaluated)
            TraverseDecl(decl);
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitCXXRecordDecl(clang::CXXRecordDecl *r) {
        if (r->isThisDeclarationADefinition() && r->getNumVBases())
            refuse(r->getLocation(), "virtual base classes are unsupported");
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitFunctionDecl(clang::FunctionDecl *f) {
        if (f->getIdentifier() && f->getName().starts_with("__sharc_"))
            markers[f->getName()] = f;
        if (f->isVariadic() && f->doesThisDeclarationHaveABody())
            refuse(f->getLocation(), "a function with variable arguments can be called but not defined in C++");
        if (!modes.empty() && f->doesThisDeclarationHaveABody() && !f->isImplicit())
            setMode(f);
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitVarDecl(clang::VarDecl *v) {
        if (v->getTLSKind() != clang::VarDecl::TLS_None)
            refuse(v->getLocation(), "thread-local storage is unsupported");
        if (v->getType()->isMemberFunctionPointerType())
            refuse(v->getLocation(), "pointers to member functions are unsupported");
        return checkWords(v->getLocation(), v->getType());
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitFieldDecl(clang::FieldDecl *f) {
        return f->isBitField() ? true : checkWords(f->getLocation(), f->getType());
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitFileScopeAsmDecl(clang::FileScopeAsmDecl *a) {
        return refuse(a->getLocation(), "asm outside a function is unsupported, put it in a .s file");
    }
    // The condition and the message of a static_assert are not in the program.
    // TRLC-LINKS: REQ-TC-1641
    bool TraverseStaticAssertDecl(clang::StaticAssertDecl *) { return true; }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitUnaryOperator(clang::UnaryOperator *op) {
        // The low bit of a function's address tells a virtual member to Clang; word addresses use it.
        if (op->getOpcode() == clang::UO_AddrOf && op->getType()->isMemberFunctionPointerType())
            refuse(op->getOperatorLoc(), "pointers to member functions are unsupported");
        return true;
    }
    // The argument of a builtin function that Clang takes as a number of bytes, or -1.
    // TRLC-LINKS: REQ-TC-1641
    static int builtinSize(unsigned id) {
        using namespace clang;
        switch (id) {
        case Builtin::BI__builtin_memcpy: case Builtin::BI__builtin_memcpy_inline:
        case Builtin::BI__builtin_memmove: case Builtin::BI__builtin_memset:
            return 2;
        case Builtin::BI__builtin_alloca:
            return 0;
        default:
            return -1;
        }
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitCallExpr(clang::CallExpr *e) {
        auto *fn = e->getDirectCallee();
        if (!fn || e->isValueDependent())
            return true;
        if (int size = builtinSize(fn->getBuiltinID()); size >= 0) {
            auto *words = convert(e->getArg(size), ctx.UnsignedIntTy);
            auto *four = clang::IntegerLiteral::Create(ctx, llvm::APInt(32, wordBytes), ctx.UnsignedIntTy, {});
            e->setArg(size, clang::BinaryOperator::Create(ctx, words, four, clang::BO_Mul, ctx.UnsignedIntTy,
                                                          clang::VK_PRValue, clang::OK_Ordinary, {}, {}));
            return true;
        }
        // An explicit call of an allocation function already passes words.
        auto op = fn->getOverloadedOperator();
        bool allocates = op == clang::OO_New || op == clang::OO_Array_New;
        bool releases = op == clang::OO_Delete || op == clang::OO_Array_Delete;
        unsigned size = releases ? 1 : 0;
        if ((allocates || releases) && e->getNumArgs() > size && e->getArg(size)->getType()->isUnsignedIntegerType())
            e->setArg(size, mark("__sharc_words", e->getArg(size)));
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitUnaryExprOrTypeTraitExpr(clang::UnaryExprOrTypeTraitExpr *e) {
        return checkWords(e->getExprLoc(), e->getTypeOfArgument());
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitCastExpr(clang::CastExpr *e) {
        if (e->isValueDependent())
            return true;
        if (e->getCastKind() == clang::CK_IntegralToPointer) {
            e->setSubExpr(mark("__sharc_pointer", convert(e->getSubExpr(), ctx.UnsignedIntTy)));
            e->setCastKind(clang::CK_BitCast);
        } else if (e->getCastKind() == clang::CK_PointerToIntegral) {
            e->setSubExpr(mark("__sharc_address", e->getSubExpr()));
            e->setCastKind(clang::CK_IntegralCast);
        }
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitBinaryOperator(clang::BinaryOperator *op) {
        if (op->getOpcode() != clang::BO_Sub || op->isValueDependent() ||
            !op->getLHS()->getType()->isPointerType() || !op->getRHS()->getType()->isPointerType())
            return true;
        auto loc = op->getOperatorLoc();
        auto bits = ctx.getTypeSize(op->getLHS()->getType()->getPointeeType());
        if (!bits || bits % wordBits)
            return refuse(loc, "pointer difference requires whole-word elements");
        // A constant expression already counts elements.
        if (op->isCXX11ConstantExpr(ctx))
            return true;
        op->setLHS(convert(mark("__sharc_address", op->getLHS()), ctx.IntTy));
        op->setRHS(convert(mark("__sharc_address", op->getRHS()), ctx.IntTy));
        if (bits != wordBits) {
            op->setLHS(clang::BinaryOperator::Create(ctx, op->getLHS(), op->getRHS(), clang::BO_Sub, ctx.IntTy,
                                                     clang::VK_PRValue, clang::OK_Ordinary, loc, {}));
            op->setOpcode(clang::BO_Div);
            op->setRHS(clang::IntegerLiteral::Create(ctx, llvm::APInt(32, bits / wordBits), ctx.IntTy, loc));
        }
        return true;
    }
    // TRLC-LINKS: REQ-TC-1641
    bool TraverseGCCAsmStmt(clang::GCCAsmStmt *s) {
        // Only operands are C++ expressions. The template and constraints aren't string objects in
        // target memory.
        return llvm::all_of(s->children(), [this](clang::Stmt *operand) { return TraverseStmt(operand); });
    }
    // TRLC-LINKS: REQ-TC-1641
    bool VisitStringLiteral(clang::StringLiteral *s) {
        if (s->getCharByteWidth() != wordBytes)
            refuse(s->getBeginLoc(), "this string would be packed into bytes");
        return true;
    }
};

// The width of short is not for a plugin to choose: Clang 18 has it fixed, and the later ones look
// for an int of 32 bits by its width and would find short. But the table of computed layouts comes
// first, so an entry there decides. The table is private; an explicit instantiation may name it
// ([temp.spec]/6).
auto &computedLayouts(clang::ASTContext &);
template <auto member> struct Access {
    // TRLC-LINKS: REQ-TC-1641
    friend auto &computedLayouts(clang::ASTContext &ctx) { return ctx.*member; }
};
template struct Access<&clang::ASTContext::MemoizedTypeInfo>;
// TRLC-LINKS: REQ-TC-1641
void widenShort(clang::ASTContext &ctx) {
    for (auto ty : {ctx.ShortTy, ctx.UnsignedShortTy})
        computedLayouts(ctx)[ty.getTypePtr()] = {wordBits, wordBits, clang::AlignRequirementKind::None};
}

class Layout : public clang::PluginASTAction {
    // TRLC-LINKS: REQ-TC-1641
    ActionType getActionType() override { return AddBeforeMainAction; }
    // TRLC-LINKS: REQ-TC-1641
    bool ParseArgs(const clang::CompilerInstance &, const std::vector<std::string> &) override { return true; }
    // TRLC-LINKS: REQ-TC-1641
    std::unique_ptr<clang::ASTConsumer> CreateASTConsumer(clang::CompilerInstance &ci, llvm::StringRef) override {
        auto &t = ci.getTarget();
        t.BoolWidth = t.BoolAlign = wordBits;
        t.DoubleWidth = t.DoubleAlign = t.LongDoubleWidth = t.LongDoubleAlign = wordBits;
        t.DoubleFormat = t.LongDoubleFormat = t.FloatFormat;
        widenShort(ci.getASTContext());
        return std::make_unique<WordModel>(ci);
    }
};
clang::FrontendPluginRegistry::Add<Layout> plugin("sharc-layout", "SHARC scalar layout");

// A new expression passes bytes to its allocation function, the program's own calls pass words.
// Convert before inlining loses the difference. The same for the size that delete passes.
struct AllocationWords : sharc::RequiredPass<AllocationWords> {
    // The operand that holds a size, or -1.
    // TRLC-LINKS: REQ-TC-1641
    static int sizeOperand(const llvm::Function &f) {
        llvm::ItaniumPartialDemangler d;
        auto name = f.getName().str();
        if (!llvm::StringRef(name).starts_with("_Z") || d.partialDemangle(name.c_str()) || !d.isFunction())
            return -1;
        size_t n = 0;
        char *text = d.getFunctionBaseName(nullptr, &n);
        llvm::StringRef base(text ? text : "");
        int operand = base.starts_with("operator new") ? 0 : base.starts_with("operator delete") ? 1 : -1;
        std::free(text);
        bool sized = operand >= 0 && f.arg_size() > unsigned(operand) && f.getArg(operand)->getType()->isIntegerTy(32);
        return sized ? operand : -1;
    }
    // TRLC-LINKS: REQ-TC-1641
    static void convert(llvm::CallBase &call, int operand) {
        auto *size = call.getArgOperand(operand);
        auto *marked = llvm::dyn_cast<llvm::CallInst>(size);
        if (marked && marked->getCalledFunction() && marked->getCalledFunction()->getName() == "__sharc_words") {
            call.setArgOperand(operand, marked->getArgOperand(0));
            return;
        }
        llvm::IRBuilder<> b(&call);
        call.setArgOperand(operand, b.CreateLShr(b.CreateAdd(size, b.getInt32(wordBytes - 1)), 2));
    }
    // LLVM knows these functions: it would take the words for the bytes of the new object and drop
    // every access behind them.
    // TRLC-LINKS: REQ-TC-1641
    template <class F> static void forgetSize(F &f) {
        for (auto kind : {llvm::Attribute::AllocSize, llvm::Attribute::AllocKind, llvm::Attribute::Builtin})
            f.removeFnAttr(kind);
        f.removeFnAttr("alloc-family");
        f.addFnAttr(llvm::Attribute::NoBuiltin);
        f.removeRetAttr(llvm::Attribute::Dereferenceable);
    }
    // TRLC-LINKS: REQ-TC-1641
    llvm::PreservedAnalyses run(llvm::Module &m, llvm::ModuleAnalysisManager &) {
        for (auto &f : m) {
            int operand = sizeOperand(f);
            if (operand < 0)
                continue;
            forgetSize(f);
            for (auto *user : f.users())
                if (auto *call = llvm::dyn_cast<llvm::CallBase>(user); call && call->getCalledFunction() == &f) {
                    convert(*call, operand);
                    forgetSize(*call);
                }
        }
        return llvm::PreservedAnalyses::none();
    }
};

// source.py gives char another type. Like char, these types may access every object
// ([basic.lval]/11), which Clang does not know of them.
struct CharacterAccess : sharc::RequiredPass<CharacterAccess> {
    // TRLC-LINKS: REQ-TC-1641
    static bool isCharacter(const llvm::MDNode &tag) {
        auto *type = llvm::dyn_cast<llvm::MDNode>(tag.getOperand(1));
        auto *name = type && type->getNumOperands() ? llvm::dyn_cast<llvm::MDString>(type->getOperand(0)) : nullptr;
        return name && llvm::is_contained({"wchar_t", "char32_t", "_BitInt(32)"}, name->getString());
    }
    // TRLC-LINKS: REQ-TC-1641
    llvm::PreservedAnalyses run(llvm::Function &f, llvm::FunctionAnalysisManager &) {
        for (auto &i : llvm::instructions(f)) {
            auto *tag = i.getMetadata(llvm::LLVMContext::MD_tbaa);
            if (tag && isCharacter(*tag))
                i.setMetadata(llvm::LLVMContext::MD_tbaa, nullptr);
            i.setMetadata(llvm::LLVMContext::MD_tbaa_struct, nullptr);
        }
        return llvm::PreservedAnalyses::none();
    }
};
} // namespace

// TRLC-LINKS: REQ-TC-1641
extern "C" LLVM_ATTRIBUTE_WEAK llvm::PassPluginLibraryInfo llvmGetPassPluginInfo() {
    return {LLVM_PLUGIN_API_VERSION, "sharc-layout", LLVM_VERSION_STRING, [](llvm::PassBuilder &pb) {
                pb.registerPipelineStartEPCallback(
                    [](llvm::ModulePassManager &pm, llvm::OptimizationLevel) {
                        pm.addPass(AllocationWords());
                        pm.addPass(llvm::createModuleToFunctionPassAdaptor(CharacterAccess()));
                    });
            }};
}
