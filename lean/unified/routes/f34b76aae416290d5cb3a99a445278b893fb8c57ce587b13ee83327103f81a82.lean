import Upgrade

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open Discount
/-- No restriction is imposed on the common value assigned at time zero. -/
theorem result (p : GParam) (w00 : ℝ) :
    PlanGraph.Equivalent (interpret w00 (gold p)) (interpret w00 (submitted p)) ∧
      (∀ d, (interpret w00 (gold p)).accepts d ↔ (gold p).accepts d) ∧
      ∀ d x, (gold p).value (realize w00 d) x =
        (submitted p).value (realize w00 d) x := by
  refine ⟨?_, domain w00, cost w00⟩
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    exact ⟨x,(Discount.feasible (realize w00 d) x).mp hx,rfl,(cost w00 d x).symm⟩
  · intro d _ x hx
    exact ⟨x,(Discount.feasible (realize w00 d) x).mpr hx,rfl,cost w00 d x⟩
end R15
end
#print axioms R15.result
#check R15.result
