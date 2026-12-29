import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P484Model, ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p484Par)
    (p484Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable {X D : Type}
    (k : SourceKernel.Contract (WholeReference.Input p484Par) X (WholeReference.Plan p484Par)
      (WholeReference.Value p484Par) D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p484Par)     (p484Candidate (SourceKernel.executable k indexedSheet)) :=
  checkedBridge (SourceKernel.executable k indexedSheet)
#print axioms checkedExecutable
