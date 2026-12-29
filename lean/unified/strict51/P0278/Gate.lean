import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ∀ a : P278ActionSpace,
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p278Size)
      (p278Candidate a) := strictResult
#print axioms checkedBridge
