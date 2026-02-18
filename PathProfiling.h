#include "llvm/IR/Function.h"
#include "llvm/IR/PassManager.h"

using namespace llvm;

class PathProfiling : public PassInfoMixin<PathProfiling> {
public:
  static bool isRequired() { return true; }

  PreservedAnalyses run(Module &, ModuleAnalysisManager &);
};
