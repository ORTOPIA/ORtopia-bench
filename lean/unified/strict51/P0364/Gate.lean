import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P364Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p364Params)
      (p364Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model p364Params) (fun i x v => i = p364Input → p364FrozenRows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
