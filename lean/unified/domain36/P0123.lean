
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
-- Use the original station indices. The run-time bound only needs to
-- hold on feasible timetables, not on every combination of stop flags.
theorem graph (p : GParam) (d : GInput p) (h : (model p).accepts d)
    (trips : ∀ u v t, d.directArc u v t = true → u < v)
    (clock : ∀ x, (model p).feasible d x → chronological x) :
    ∀ x v, PlanGraph.Reachable (model p) d x v ↔ PlanGraph.Reachable (_root_.submitted p) d x v := by
  intro y v
  rw [← (operational p).2 d ⟨h,trips⟩ y v]
  constructor
  · rintro ⟨x,hx,a,b⟩
    exact ⟨x,⟨hx,clock x hx⟩,a,b⟩
  · rintro ⟨x,hx,a,b⟩
    exact ⟨x,hx.1,a,b⟩
end Domain36
end
#print axioms Domain36.graph
