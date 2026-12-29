import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p11Par)
      (p11Original false) := strictResult
#print axioms checkedBridge
