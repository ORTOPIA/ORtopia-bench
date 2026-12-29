import Bridge
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ¬ PlanGraph.Strict.AllFeasible (WholeReference.model p087Size) (Strict087.candidate 0) := strictResult
#print axioms checkedBridge
