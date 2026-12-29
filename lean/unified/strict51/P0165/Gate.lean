import Bridge
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
theorem checkedBridge : ¬ PlanGraph.Strict.AllFeasible Grid165.gold (Grid165.submission Grid165.observe) := strictResult
#print axioms checkedBridge
