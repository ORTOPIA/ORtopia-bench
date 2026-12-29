import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : Residual493,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model par493)
      (yourCandidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model par493) (fun i x v => i = data493 → manuscriptRows493 x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
