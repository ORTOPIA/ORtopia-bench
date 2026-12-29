import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P458Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p458Dim)
      (p458Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model p458Dim) (fun i x v => i = p458Data → p458FrozenRows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
