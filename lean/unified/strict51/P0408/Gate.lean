import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : Judge408,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model par408) (candidate408 m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model par408) (fun i x v => i = data408 → sourceRows408 x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
