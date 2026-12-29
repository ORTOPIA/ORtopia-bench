import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : Bus502Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model bus502Param)
      (bus502Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model bus502Param) (fun i x v => i = bus502Data → bus502SourceRows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
