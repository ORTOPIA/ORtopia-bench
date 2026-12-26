
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
-- Nonnegative value of time and generalized cost at zero wait suffice.
-- No sign restriction on each of the separate reliability terms is needed.
theorem graph (p : GParam) (d : GInput p) (h : (model p).accepts d)
    (hour : ∀ k, 0 ≤ d.timeValue k)
    (base : ∀ k l, 0 ≤ d.timeValue k * d.travel k l + d.reliabilityValue k * d.unreliable k l) :
    ∀ x v, PlanGraph.Reachable (model p) d x v ↔ PlanGraph.Reachable (_root_.submitted p) d x v :=
  (effective p).2 d ⟨h,hour,base⟩
end Domain36
end
#print axioms Domain36.graph
