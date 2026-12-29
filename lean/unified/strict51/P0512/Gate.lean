import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P512Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p512Parameter)
      (p512Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model p512Parameter) (fun i x v => i = p512Data → p512SourceRows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
