import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P507Model,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p507Parameter)
      (p507Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable {X D : Type}
    (k : SourceKernel.Contract (WholeReference.Input p507Parameter) X (WholeReference.Plan p507Parameter)
      (WholeReference.Value p507Parameter) D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p507Parameter)       (p507Candidate (SourceKernel.executable k indexedSheet)) :=
  checkedBridge (SourceKernel.executable k indexedSheet)
#print axioms checkedExecutable
