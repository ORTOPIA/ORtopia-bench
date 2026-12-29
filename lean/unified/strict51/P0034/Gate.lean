import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : HydrogenResidual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model hydrogenSize)
      (yourCandidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model hydrogenSize) (fun i x v => i = hydrogenData → manuscriptBalance x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
