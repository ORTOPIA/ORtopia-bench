import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P511Residual,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p511Parameter)
      (p511Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model p511Parameter) (fun i x v => i = p511Input → p511EndpointRows x v) := by
  exact Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
