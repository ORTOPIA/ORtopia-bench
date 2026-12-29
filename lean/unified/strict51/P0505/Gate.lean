import Bridge
import Link
open WholeReference
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
open Workload505
theorem checkedBridge : ∀ (o : Workload505.StochasticOps) (r : Workload505.PolicyRules Queue505)
      (w : Workload505.Basis) {Ω X D : Type} [MeasurableSpace Ω]
      (k : Fixed505.Primitive Ω → Strict505.Contract (Fixed505.par o r w) X D),
    ¬ PlanGraph.Strict.AllFeasible
      (WholeReference.model (Fixed505.par o r w)) (Fixed505.literal k) := strictResult
#print axioms checkedBridge
