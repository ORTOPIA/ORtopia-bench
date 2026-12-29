import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P448SheetModel,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model (p448Parameter true))
      (p448SheetCandidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model (p448Parameter true)) (fun i x v => i = (p448Data true 1) → p448SheetRows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
