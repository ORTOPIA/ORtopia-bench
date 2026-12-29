import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P478Model,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p478Grid)
      (p478Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model p478Grid) (fun i x v => i = p478Data → p478SourceRows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
