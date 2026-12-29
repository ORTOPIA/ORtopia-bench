import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : FreightModel460,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model freightP460)
      (freightCandidate460 m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model freightP460) (fun i x v => i = freightInput460 → freightSourceGraph460 x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
