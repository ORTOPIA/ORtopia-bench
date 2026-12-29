import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : Rail158Model,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p158Param)
      (rail158Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model p158Param) (fun i x v => i = p158Input → rail158Rows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
