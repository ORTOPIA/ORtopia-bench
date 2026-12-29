import Bridge
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ¬ PlanGraph.Strict.AllFeasible (WholeReference.model freightSize353) (Rail353.translated (Rail353.allEligible freightSize353)) := strictResult
#print axioms checkedBridge
