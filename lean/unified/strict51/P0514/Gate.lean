import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P514Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p514Parameter)
      (p514Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model p514Parameter) (fun i x v => i = p514Input → p514SourceRows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
