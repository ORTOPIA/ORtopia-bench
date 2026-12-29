import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : PricingCompletion,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model 0)
      (pricingCandidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model 0) (fun i x v => i = p466Law → pricingRows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
