import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P497Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p497Par)
      (p497Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model p497Par) (fun i x v => i = p497Data → p497RootRows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
