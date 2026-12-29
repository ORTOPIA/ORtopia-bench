import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ literal : Bool, ∀ m : P495Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p495Parameter)
      (p495Candidate literal m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable (literal : Bool) {X D : Type}
    (k : SourceKernel.Contract (WholeReference.Input p495Parameter) X
    (WholeReference.Plan p495Parameter) (WholeReference.Value p495Parameter) D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p495Parameter)
      (p495Candidate literal (SourceKernel.executable k indexedSheet)) :=
  checkedBridge literal (SourceKernel.executable k indexedSheet)
#print axioms checkedExecutable
