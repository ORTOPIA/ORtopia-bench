import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P487Model,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p487Par)
      (p487Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model p487Par) (fun i x v => i = p487Data → p487AllRows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
