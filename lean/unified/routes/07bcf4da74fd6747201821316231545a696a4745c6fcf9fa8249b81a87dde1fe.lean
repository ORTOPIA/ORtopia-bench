import Proof

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open Feeder
theorem result (p : GParam) :
    PlanGraph.Equivalent (paper p) (answer p) ∧
      ∀ d, (paper p).accepts d → ∀ (x : GPlan p),
        ((paper p).feasible d x ↔ (answer p).feasible d x) ∧
        (paper p).value d x = (answer p).value d x := by
  refine ⟨?_,fun d h x => ⟨admissible d h x,equalCost d h x⟩⟩
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d h x hx
    exact ⟨x,(admissible d h x).mp hx,rfl,(equalCost d h x).symm⟩
  · intro d h x hx
    exact ⟨x,(admissible d h x).mpr hx,rfl,equalCost d h x⟩
end R15
end
#print axioms R15.result
#check R15.result
