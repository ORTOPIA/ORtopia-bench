import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P190Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p190Param)
      (p190Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model p190Param) (fun i x v => i = p190Data → p190OriginalRows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
