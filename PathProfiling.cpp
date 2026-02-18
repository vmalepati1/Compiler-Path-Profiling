#include "PathProfiling.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/Function.h"
#include "llvm/IR/BasicBlock.h"
#include <llvm/IR/Analysis.h>
#include "llvm/IR/IRBuilder.h"
#include "llvm/IR/Instructions.h"
#include "llvm/IR/Dominators.h"
#include "llvm/IR/CFG.h"

#include "llvm/ADT/DenseMap.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/SmallVector.h"

#include "llvm/Transforms/Utils/UnifyFunctionExitNodes.h"
#include "llvm/Transforms/Utils/BasicBlockUtils.h"

#include <vector>
#include <string>
#include <unordered_set>

using namespace llvm;

struct Edge {
  BasicBlock *from, *to;
  int value;
  int increment;
  bool isInSpanningTree;
  bool isDummy;
  bool isEdgeFromExitToEntry;

  enum class InstrType {
    NONE,
    INIT_ZERO,      // r = 0
    INIT_INC,       // r = Inc(e)
    UPDATE,         // r += Inc(e)
    COUNT_IMM,      // count[Inc(e)]++
    COUNT_ADD,      // count[r + Inc(e)]++
    COUNT_REG       // count[r]++
  };

  InstrType instrType = InstrType::NONE;

  Edge(BasicBlock *f, BasicBlock *t, int v, int i, bool st, bool d, bool ee)
    : from(f), to(t), value(v), increment(i), isInSpanningTree(st), isDummy(d), isEdgeFromExitToEntry(ee) {
  }
};

struct DAG {
  DenseMap<BasicBlock *, int> numPaths;
  SmallVector<Edge> edges;
  DenseSet<unsigned int> spanningTree;
  BasicBlock *entry, *exit;
};

struct RuntimeFunctions {
    FunctionCallee logPath;
    FunctionCallee logEntry;
    FunctionCallee logExit;
};

RuntimeFunctions getRuntimeFunctions(Module *M) {
    LLVMContext &Ctx = M->getContext();
    Type *VoidTy = Type::getVoidTy(Ctx);
    Type *Int32Ty = Type::getInt32Ty(Ctx);
    Type *Int8PtrTy = PointerType::getUnqual(Ctx);

    return {
        M->getOrInsertFunction("log_path", VoidTy, Int32Ty),
        M->getOrInsertFunction("log_entry", VoidTy, Int8PtrTy),
        M->getOrInsertFunction("log_exit", VoidTy, Int8PtrTy)
    };
}

void instrumentBackedges(DAG &dag, Function &F, AllocaInst *pathReg, 
                        RuntimeFunctions &RF);
                        
void instrumentCalls(DAG &dag, Function &F, AllocaInst *pathReg,
                    RuntimeFunctions &RF);

void splitCallBlocks(Function &F) {
  std::vector<CallInst*> callsToSplit;
  
  // Find all call instructions that need splitting
  for (BasicBlock &BB : F) {
    for (Instruction &I : BB) {
      if (CallInst *CI = dyn_cast<CallInst>(&I)) {
        // Skip declarations
        Function *Callee = CI->getCalledFunction();
        if (Callee && (Callee->isIntrinsic() || Callee->isDeclaration())) {
          continue;
        }

        callsToSplit.push_back(CI);
      }
    }
  }
  
  // Split each block after the call instruction
  for (CallInst *CI : callsToSplit) {
    BasicBlock *BB = CI->getParent();
    
    // Split the block after the call
    // BB becomes instructiosn until call
    // NewBB becomes instructions after call
    BasicBlock::iterator SplitPoint = CI->getIterator();
    ++SplitPoint; // Move past the call instruction
    
    BasicBlock *NewBB = BB->splitBasicBlock(
      SplitPoint,
      BB->getName() + ".after_call"
    );
  }
}

void buildDAGWithCalls(Function &F, DAG &dag, DominatorTree &dt) {
  DenseSet<BasicBlock*> blocksEndingWithCall;
  
  // Find blocks ending with calls so that way we can exclude edges between
  // blocks that have been split
  for (BasicBlock &BB : F) {
    Instruction *MaybeCall = BB.getTerminator()->getPrevNode();
    if (!MaybeCall) continue;
    
    if (CallInst *CI = dyn_cast<CallInst>(MaybeCall)) {
      Function *Callee = CI->getCalledFunction();
      // Skip declarations
      if (Callee && (Callee->isIntrinsic() || Callee->isDeclaration())) {
        continue;
      }

      blocksEndingWithCall.insert(&BB);
    }
  }
  
  // Add regular CFG edges
  for (BasicBlock &BB : F) {
    for (BasicBlock *Succ : successors(&BB)) {
      if (Succ->getParent() != &F) continue;
      
      // Check if this is a backedge
      if (dt.dominates(Succ, &BB)) {
        // This is a backedge so add dummy edges
        dag.edges.emplace_back(dag.entry, Succ, 0, 0, false, true, false);
        dag.edges.emplace_back(&BB, dag.exit, 0, 0, false, true, false);
      } else if (blocksEndingWithCall.count(&BB)) {
        // Skip edges that cross a call boundary (C1 -> C2)
      } else {
        dag.edges.emplace_back(&BB, Succ, 0, 0, false, false, false);
      }
    }
  }
  
  // Add dummy edges for calls
  for (BasicBlock *BB : blocksEndingWithCall) {
    // Add BB -> exit since path terminates at call
    dag.edges.emplace_back(BB, dag.exit, 0, 0, false, true, false);
    
    // Add ENTRY -> Succ (new path starts after call)
    if (BB->getTerminator()->getNumSuccessors() >= 1) {
      BasicBlock *Succ = BB->getTerminator()->getSuccessor(0);
      dag.edges.emplace_back(dag.entry, Succ, 0, 0, false, true, false);
    }
  }
  
  // Add EXIT -> ENTRY dummy edge
  dag.edges.emplace_back(dag.exit, dag.entry, 0, 0, false, true, true);
}

void dfsVisit(BasicBlock *v, DAG &dag, DenseSet<BasicBlock *> &visited, 
              SmallVector<BasicBlock *> &order) {
  if (visited.count(v)) return;
  visited.insert(v);
  
  for (Edge &e : dag.edges) {
    if (e.from == v) {
      dfsVisit(e.to, dag, visited, order);
    }
  }
  
  order.push_back(v);
}

SmallVector<BasicBlock *> getReverseTopOrder(DAG &dag) {
  SmallVector<BasicBlock *> order;
  DenseSet<BasicBlock *> visited;
  dfsVisit(dag.entry, dag, visited, order);
  return order;
}

void computeEdgeValues(DAG &dag) {
  SmallVector<BasicBlock *> reverseTopOrder = getReverseTopOrder(dag);
  
  for (BasicBlock *v : reverseTopOrder) {
    int children = 0;
    for (Edge &e : dag.edges) {
      if (e.from == v && !e.isEdgeFromExitToEntry) {
        children++;
        break;
      }
    }
    
    if (children <= 0) {
      dag.numPaths[v] = 1;
    } else {
      dag.numPaths[v] = 0;
      for (Edge &e : dag.edges) {
        if (e.from == v && !e.isEdgeFromExitToEntry) {
          e.value = dag.numPaths[v];
          BasicBlock *w = e.to;
          dag.numPaths[v] = dag.numPaths[v] + dag.numPaths[w];
        }
      }
    }
  }
}

void dfsSpanningTree(BasicBlock *v, DAG &dag, DenseSet<BasicBlock *> &visited) {
  visited.insert(v);
  unsigned int i = 0;
  
  for (Edge &e : dag.edges) {
    if (e.from == v && !visited.count(e.to)) {
      dag.spanningTree.insert(i);
      e.isInSpanningTree = true;
      dfsSpanningTree(e.to, dag, visited);
    }
    i++;
  }
}

void buildSpanningTree(DAG &dag) {
  DenseSet<BasicBlock *> visited;
  dfsSpanningTree(dag.entry, dag, visited);
}

int incrementsDir(Edge *e, Edge *f) {
  if (e == NULL) {
    return 1;
  } else if (e->from == f->to || e->to == f->from) {
    return 1;
  } else {
    return -1;
  }
}

void incrementsDFS(DAG &dag, int value, BasicBlock *v, Edge *e) {
  for (unsigned int idx : dag.spanningTree) {
    Edge *f = &dag.edges[idx];
    if (f != e && f->to == v) {
      incrementsDFS(dag, incrementsDir(e, f) * value + f->value, f->from, f);
    }
  }
  
  for (unsigned int idx : dag.spanningTree) {
    Edge *f = &dag.edges[idx];
    if (f != e && f->from == v) {
      incrementsDFS(dag, incrementsDir(e, f) * value + f->value, f->to, f);
    }
  }
  
  for (Edge &f : dag.edges) {
    if (!f.isInSpanningTree) {
      if (f.from == v || f.to == v) {
        f.increment = f.increment + incrementsDir(e, &f) * value;
      }
    }
  }
}

void computeIncrements(DAG &dag) {
  for (Edge &e : dag.edges) {
    if (!e.isInSpanningTree) {
      e.increment = 0;
    }
  }
  
  incrementsDFS(dag, 0, dag.entry, NULL);
  
  for (Edge &e : dag.edges) {
    if (!e.isInSpanningTree) {
      e.increment = e.increment + e.value;
    }
  }
}

void computeInstrumentation(DAG &dag) {
  std::vector<BasicBlock *> WS;
  std::unordered_set<BasicBlock *> visited;
  
  // Register initialization
  WS.push_back(dag.entry);
  visited.insert(dag.entry);
  
  while (!WS.empty()) {
    BasicBlock *v = WS.back();
    WS.pop_back();
    
    for (Edge &e : dag.edges) {
      if (e.from == v) {
        BasicBlock *w = e.to;
        
        if (!e.isInSpanningTree) {
          e.instrType = Edge::InstrType::INIT_INC;
        } else {
          int numIncomingW = 0;
          for (Edge &ei : dag.edges) {
            if (ei.to == w) {
              numIncomingW++;
            }
          }
          
          if (numIncomingW <= 1) {
            if (!visited.count(w)) {
              WS.push_back(w);
              visited.insert(w);
            }
          } else {
            e.instrType = Edge::InstrType::INIT_ZERO;
          }
        }
      }
    }
  }
  
  // Memory increment
  WS.clear();
  visited.clear();
  
  WS.push_back(dag.exit);
  visited.insert(dag.exit);
  
  while (!WS.empty()) {
    BasicBlock *w = WS.back();
    WS.pop_back();
    
    for (Edge &e : dag.edges) {
      if (e.to == w) {
        BasicBlock *v = e.from;
        
        if (!e.isInSpanningTree) {
          if (e.instrType == Edge::InstrType::INIT_INC) {
            e.instrType = Edge::InstrType::COUNT_IMM;
          } else {
            e.instrType = Edge::InstrType::COUNT_ADD;
          }
        } else {
          int numOutgoingV = 0;
          for (Edge &ei : dag.edges) {
            if (ei.from == v) {
              numOutgoingV++;
            }
          }
          
          if (numOutgoingV <= 1) {
            if (!visited.count(v)) {
              WS.push_back(v);
              visited.insert(v);
            }
          } else {
            e.instrType = Edge::InstrType::COUNT_REG;
          }
        }
      }
    }
  }
  
  // Register increment
  for (Edge &e : dag.edges) {
    if (!e.isInSpanningTree) {
      if (e.instrType == Edge::InstrType::NONE) {
        e.instrType = Edge::InstrType::UPDATE;
      }
    }
  }
}

// FunctionCallee getPrintfFunction(Module *M) {
//   LLVMContext &Ctx = M->getContext();
  
//   // Check if printf already exists
//   if (Function *F = M->getFunction("printf")) {
//     return F;
//   }
  
//   // Create printf declaration
//   FunctionType *printfType = FunctionType::get(
//     Type::getInt32Ty(Ctx),
//     {PointerType::getUnqual(Ctx)},
//     true  // varargs
//   );
  
//   return M->getOrInsertFunction("printf", printfType);
// }

Instruction *getInsertionPoint(Edge &e, DAG &dag) {
  BasicBlock *from = e.from;
  BasicBlock *to = e.to;
  
  if (from->getTerminator()->getNumSuccessors() == 1) {
    return from->getTerminator();
  }
  
  if (to->getSinglePredecessor() == from) {
    return &to->front();
  }
  
  BasicBlock *splitBlock = SplitEdge(from, to);
  return &splitBlock->front();
}

void instrumentEdge(Edge &e, IRBuilder<> &Builder, AllocaInst *pathReg, 
                   RuntimeFunctions &RF, LLVMContext &Ctx) {
  switch (e.instrType) {
    case Edge::InstrType::INIT_ZERO:
      Builder.CreateStore(
        ConstantInt::get(Type::getInt32Ty(Ctx), 0),
        pathReg
      );
      break;
      
    case Edge::InstrType::INIT_INC:
      Builder.CreateStore(
        ConstantInt::get(Type::getInt32Ty(Ctx), e.increment),
        pathReg
      );
      break;
      
    case Edge::InstrType::UPDATE: {
      Value *current = Builder.CreateLoad(Type::getInt32Ty(Ctx), pathReg);
      Value *updated = Builder.CreateAdd(
        current,
        ConstantInt::get(Type::getInt32Ty(Ctx), e.increment)
      );
      Builder.CreateStore(updated, pathReg);
      break;
    }
      
    case Edge::InstrType::COUNT_IMM:
      Builder.CreateCall(RF.logPath, {
          ConstantInt::get(Type::getInt32Ty(Ctx), e.increment)
      });
      break;
      
    case Edge::InstrType::COUNT_ADD: {
      Value *current = Builder.CreateLoad(Type::getInt32Ty(Ctx), pathReg);
      Value *pathID = Builder.CreateAdd(
        current,
        ConstantInt::get(Type::getInt32Ty(Ctx), e.increment)
      );
      Builder.CreateCall(RF.logPath, {pathID});
      break;
    }
      
    case Edge::InstrType::COUNT_REG: {
      Value *pathID = Builder.CreateLoad(Type::getInt32Ty(Ctx), pathReg);
      Builder.CreateCall(RF.logPath, {pathID});
      break;
    }
      
    default:
      break;
  }
}

void insertInstrumentation(DAG &dag, Function &F, RuntimeFunctions &RF) {
  LLVMContext &Ctx = F.getContext();
  
  // Create path register
  IRBuilder<> AllocaBuilder(&F.getEntryBlock().front());
  AllocaInst *pathReg = AllocaBuilder.CreateAlloca(
    Type::getInt32Ty(Ctx),
    nullptr,
    "path.reg"
  );

  AllocaBuilder.CreateStore(
    ConstantInt::get(Type::getInt32Ty(Ctx), 0),
    pathReg
  );
  
  // FunctionCallee printfFunc = getPrintfFunction(F.getParent());
  
  Instruction *afterInit = AllocaBuilder.GetInsertPoint()->getNextNode();
  if (!afterInit) {
    // If there's no next instruction, insert at the end of entry block
    afterInit = &*AllocaBuilder.GetInsertPoint();
  }
  
  IRBuilder<> EntryBuilder(afterInit);
  Value *funcNamePtr = EntryBuilder.CreateGlobalString(F.getName());
  EntryBuilder.CreateCall(RF.logEntry, {funcNamePtr});

  // Instrument regular edges (skip dummy edges)
  for (Edge &e : dag.edges) {
    if (e.instrType == Edge::InstrType::NONE) continue;
    
    // Handle EXIT -> ENTRY dummy edge specially
    if (e.isDummy && e.from == dag.exit && e.to == dag.entry) {
      Instruction *insertPoint = dag.exit->getTerminator();
      IRBuilder<> Builder(insertPoint);
      instrumentEdge(e, Builder, pathReg, RF, Ctx);
      continue;
    }
    
    // Skip other dummy edges (they're handled by backedges/calls)
    if (e.isDummy) continue;
    
    // Regular edge
    Instruction *insertPoint = getInsertionPoint(e, dag);
    if (!insertPoint) continue;
    
    IRBuilder<> Builder(insertPoint);
    instrumentEdge(e, Builder, pathReg, RF, Ctx);
  }

  IRBuilder<> ExitBuilder(dag.exit->getTerminator());
  ExitBuilder.CreateCall(RF.logExit, {funcNamePtr});
    
  // Instrument backedges and calls
  instrumentBackedges(dag, F, pathReg, RF);
  instrumentCalls(dag, F, pathReg, RF);
}

Instruction* getBackedgeInsertionPoint(BasicBlock *from, BasicBlock *to) {
  Instruction *TI = from->getTerminator();
  
  if (BranchInst *BI = dyn_cast<BranchInst>(TI)) {
    if (BI->isUnconditional()) {
      return TI;
    }
  }

  if (TI->getNumSuccessors() == 1) {
    return TI;
  }
  
  BasicBlock *splitBlock = SplitEdge(from, to);
  return &splitBlock->front();
}

void instrumentBackedges(DAG &dag, Function &F, AllocaInst *pathReg, 
                        RuntimeFunctions &RF) {
  LLVMContext &Ctx = F.getContext();
  DominatorTree dt(F);
  
  for (BasicBlock &BB : F) {
    for (BasicBlock *Succ : successors(&BB)) {
      if (Succ->getParent() != &F) continue;
      
      if (dt.dominates(Succ, &BB)) {
        // Found backedge: BB -> Succ
        
        Edge *dummyToExit = nullptr;
        Edge *dummyFromEntry = nullptr;
        
        for (Edge &e : dag.edges) {
          if (e.isDummy && e.from == &BB && e.to == dag.exit) {
            dummyToExit = &e;
          }
          if (e.isDummy && e.from == dag.entry && e.to == Succ) {
            dummyFromEntry = &e;
          }
        }
        
        Instruction *insertPoint = getBackedgeInsertionPoint(&BB, Succ);
        if (!insertPoint) continue;
        
        IRBuilder<> Builder(insertPoint);
        
        // Apply instrumentation from BB -> EXIT
        // Just do r += e.increment
        if (dummyToExit) {
          Value *current = Builder.CreateLoad(Type::getInt32Ty(Ctx), pathReg);
          Value *pathID = Builder.CreateAdd(
            current,
            ConstantInt::get(Type::getInt32Ty(Ctx), dummyToExit->increment)
          );

          Builder.CreateStore(pathID, pathReg);

          // Print path ID
          pathID = Builder.CreateLoad(Type::getInt32Ty(Ctx), pathReg);
          Builder.CreateCall(RF.logPath, {pathID});
        }
        
        // Apply instrumentation from ENTRY -> Succ
        // Reset path register to dummy from entry increment
        if (dummyFromEntry) {
          Builder.CreateStore(
            ConstantInt::get(Type::getInt32Ty(Ctx), dummyFromEntry->increment),
            pathReg
          );
        }
      }
    }
  }
}

void instrumentCalls(DAG &dag, Function &F, AllocaInst *pathReg,
                    RuntimeFunctions &RF) {
  LLVMContext &Ctx = F.getContext();
  
  for (BasicBlock &BB : F) {
    // Check if block ends with a call (after splitting)
    Instruction *MaybeCall = BB.getTerminator()->getPrevNode();
    if (!MaybeCall) continue;
    
    if (CallInst *CI = dyn_cast<CallInst>(MaybeCall)) {
      // Skip declarations
      Function *Callee = CI->getCalledFunction();

      // printf("%s\n", Callee->getName());

      if (Callee && (Callee->isIntrinsic() || Callee->isDeclaration())) {
        continue;
      }
      
      // Find the successor (post-call block)
      if (BB.getTerminator()->getNumSuccessors() < 1) continue;
      BasicBlock *Succ = BB.getTerminator()->getSuccessor(0);
      
      // Find dummy edges
      Edge *dummyToExit = nullptr;
      Edge *dummyFromEntry = nullptr;
      
      for (Edge &e : dag.edges) {
        if (e.isDummy && e.from == &BB && e.to == dag.exit) {
          dummyToExit = &e;
        }
        if (e.isDummy && e.from == dag.entry && e.to == Succ) {
          dummyFromEntry = &e;
        }
      }
      
      // Insert before call
      IRBuilder<> BuilderBefore(CI);
      
      // Apply instrumentation from BB -> EXIT dummy
      if (dummyToExit) {
          Value *current = BuilderBefore.CreateLoad(Type::getInt32Ty(Ctx), pathReg);
          Value *pathID = BuilderBefore.CreateAdd(
            current,
            ConstantInt::get(Type::getInt32Ty(Ctx), dummyToExit->increment)
          );

          BuilderBefore.CreateStore(pathID, pathReg);

          pathID = BuilderBefore.CreateLoad(Type::getInt32Ty(Ctx), pathReg);
          BuilderBefore.CreateCall(RF.logPath, {pathID});
      }

      // After the call
      IRBuilder<> BuilderAfter(&Succ->front());
      
      // Apply instrumentation from ENTRY -> Succ dummy
      if (dummyFromEntry) {
        BuilderAfter.CreateStore(
          ConstantInt::get(Type::getInt32Ty(Ctx), dummyFromEntry->increment),
          pathReg
        );
      }
    }
  }
}

PreservedAnalyses PathProfiling::run(Module &M, ModuleAnalysisManager &MAM) {
  llvm::outs() << "Path Profiling\n";
  
  FunctionAnalysisManager &FAM =
    MAM.getResult<FunctionAnalysisManagerModuleProxy>(M).getManager();
  
  UnifyFunctionExitNodesPass UFENP;
  
  // Create runtime functions for logging path traces
  RuntimeFunctions RF = getRuntimeFunctions(&M);
  
  for (Function &F : M) {
    if (F.isDeclaration()) continue;
    
    // Split blocks containing calls
    splitCallBlocks(F);
    
    // Unify exits so there is only one exit block
    UFENP.run(F, FAM);
    
    // Get dominator tree
    DominatorTree &dt = FAM.getResult<DominatorTreeAnalysis>(F);
    
    // Build DAG
    DAG dag;
    dag.entry = &F.getEntryBlock();
    
    // Find exit block
    dag.exit = nullptr;
    for (BasicBlock &BB : F) {
      if (isa<ReturnInst>(BB.getTerminator())) {
        dag.exit = &BB;
        break;
      }
    }
    
    // Build DAG with backedges and call edges
    buildDAGWithCalls(F, dag, dt);
    
    // Run Ball-Larus algorithm
    computeEdgeValues(dag);
    buildSpanningTree(dag);
    computeIncrements(dag);
    computeInstrumentation(dag);
    
    // Insert instrumentation
    insertInstrumentation(dag, F, RF);
  }
  
  return PreservedAnalyses::none();
}