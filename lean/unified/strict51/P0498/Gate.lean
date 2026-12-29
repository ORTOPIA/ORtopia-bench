import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ (p : Parameter) (m : Original498 p),
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p) (yourCandidate p m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable (p : Parameter) {X D : Type}
    (k : SourceKernel.Contract (WholeReference.Input p) X (WholeReference.Plan p)
      (WholeReference.Value p) D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p)
      (SourceKernel.executable k indexedSheet) :=
  checkedBridge p (SourceKernel.executable k indexedSheet)
#print axioms checkedExecutable
