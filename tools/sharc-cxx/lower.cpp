// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
// sharc-lower: links Clang's LLVM IR and writes it as C for sharc-cc to standard output.
#include "lower.h"
#include <llvm/Bitcode/BitcodeWriter.h>
#include <llvm/IRReader/IRReader.h>
#include <llvm/Linker/Linker.h>
#include <llvm/Passes/PassBuilder.h>
#include <llvm/Support/CommandLine.h>
#include <llvm/Support/SourceMgr.h>

using namespace llvm;

namespace {
enum class Output { C, Text, Bitcode };
cl::list<std::string> inputs(cl::Positional, cl::OneOrMore, cl::desc("files of LLVM IR"));
cl::opt<std::string> library("library", cl::desc("more LLVM IR, of which only what is needed is linked"));
cl::opt<bool> wholeProgram("whole-program", cl::desc("only main() is called from outside"));
cl::opt<Output> output("output", cl::desc("what to write"), cl::init(Output::C),
                       cl::values(clEnumValN(Output::C, "c", "C"), clEnumValN(Output::Text, "ll", "LLVM IR as text"),
                                  clEnumValN(Output::Bitcode, "bc", "LLVM bitcode")));

// TRLC-LINKS: REQ-TC-1641
std::unique_ptr<Module> parse(const std::string &path, LLVMContext &ctx) {
    SMDiagnostic error;
    auto m = parseIRFile(path, error, ctx);
    if (!m) {
        error.print("sharc-cxx", errs());
        exit(1);
    }
    return m;
}

// TRLC-LINKS: REQ-TC-1641
std::unique_ptr<Module> link(LLVMContext &ctx) {
    auto m = std::make_unique<Module>("program", ctx);
    Linker linker(*m);
    for (auto &path : inputs)
        if (linker.linkInModule(parse(path, ctx)))
            exit(1);
    if (!library.empty() && linker.linkInModule(parse(library, ctx), Linker::Flags::LinkOnlyNeeded))
        exit(1);
    return m;
}

// TRLC-LINKS: REQ-TC-1641
void specialize(Module &m) {
    LoopAnalysisManager loops;
    FunctionAnalysisManager functions;
    CGSCCAnalysisManager scc;
    ModuleAnalysisManager modules;
    PassBuilder builder;
    builder.registerLoopAnalyses(loops);
    builder.registerFunctionAnalyses(functions);
    builder.registerCGSCCAnalyses(scc);
    builder.registerModuleAnalyses(modules);
    builder.crossRegisterProxies(loops, functions, scc, modules);
    for (auto &g : m.global_values())
        if (!g.isDeclaration() && g.getName() != "main" && !g.getName().starts_with("llvm."))
            g.setLinkage(GlobalValue::InternalLinkage);
    ModulePassManager passes;
    cantFail(builder.parsePassPipeline(passes, "globaldce,ipsccp,globalopt,function(simplifycfg),globaldce,"
                                               "ipsccp,function(simplifycfg),globaldce"));
    passes.run(m, modules);
}
} // namespace

// TRLC-LINKS: REQ-TC-1641
int main(int argc, char **argv) {
    cl::ParseCommandLineOptions(argc, argv, "LLVM IR of sharc-cxx to C\n");
    LLVMContext ctx;
    auto m = link(ctx);
    if (wholeProgram)
        specialize(*m);
    if (output == Output::Text)
        m->print(outs(), nullptr);
    else if (output == Output::Bitcode)
        WriteBitcodeToFile(*m, outs());
    else {
        sharc::prepare(*m);
        sharc::Lower(*m, outs()).emit();
    }
}
