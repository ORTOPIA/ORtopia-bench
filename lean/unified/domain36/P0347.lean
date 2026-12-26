
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
-- Keep the given distance matrix. Never fill a declared diagonal in the check.
theorem graph (p : GParam) (d : GInput p)
    (threshold : 0 ≤ d.distanceLimit) (self : ∀ i, d.distance i i = 0) :
    ∀ x v, PlanGraph.Reachable (model p) d x v ↔ PlanGraph.Reachable (_root_.submitted p) d x v := by
  apply (ParcelService.criterion d).mpr
  intro x _ i z r _
  rw [self i]
  exact threshold

theorem metric (p : GParam) (d : GInput p) (threshold : 0 ≤ d.distanceLimit)
    {X : Type} [PseudoMetricSpace X] (loc : _ → X)
    (table : ∀ i j, d.distance i j = dist (loc i) (loc j)) :
    ∀ x v, PlanGraph.Reachable (model p) d x v ↔ PlanGraph.Reachable (_root_.submitted p) d x v := by
  exact graph p d threshold (fun i => (table i i).trans (dist_self _))
end Domain36
end
#print axioms Domain36.graph
#print axioms Domain36.metric
