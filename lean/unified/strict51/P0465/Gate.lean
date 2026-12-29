import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ m : P465Model,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model ()) (p465Candidate m) := strictResult
#print axioms checkedBridge
theorem checkedExecutable : Manuscript.Separated (WholeReference.model ())
    (fun i x v => i = p465Finite → p465OfflineProjection x v) :=
  Manuscript.lift _ _ checkedBridge
#print axioms checkedExecutable
