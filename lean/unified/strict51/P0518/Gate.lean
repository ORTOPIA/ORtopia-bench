import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : PricingResidual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model prm) (pricingCandidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable {X D : Type}
    (k : SourceKernel.Contract (WholeReference.Input prm) X (WholeReference.Plan prm)
      (WholeReference.Value prm) D) :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model prm) (pricingCandidate (SourceKernel.executable k indexedSheet)) :=
  checkedBridge (SourceKernel.executable k indexedSheet)
#print axioms checkedExecutable
