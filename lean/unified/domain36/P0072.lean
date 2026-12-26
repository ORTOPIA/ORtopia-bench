
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 7000000
noncomputable section
open WholeReference Classical
open scoped BigOperators
namespace Domain36
variable {p : GParam}
-- Row 63 must bound each inactive row over all otherwise admissible plans.
-- Its definition does not call the submission or assume graph equality.
def inactiveRows (d : GInput p) : Prop :=
  ∀ x : Plan p, (Audit72.indicatorModel p).feasible d x →
    ∀ (i : I p) (j : V p), WholeReference.trucksUsing x (some i) j = 0 →
    x.time (some i) + x.dwell i + d.truckTime (some i) j ≤ x.time j + d.mDrive i j

theorem exactBound (d : GInput p) : inactiveRows d ↔ Audit72.validTime d := by
  constructor
  · rintro h i j t ⟨x,hx,off,rfl⟩
    exact sub_le_iff_le_add'.mpr (h x hx i j off)
  · intro h x hx i j off
    exact sub_le_iff_le_add'.mp (h i j ⟨x,hx,off,rfl⟩)

theorem graph (p : GParam) (d : GInput p) (h : (model p).accepts d) (bound : inactiveRows d) :
    ∀ x v, PlanGraph.Reachable (model p) d x v ↔ PlanGraph.Reachable (_root_.submitted p) d x v :=
  (Audit72.compared32 p).2 d ⟨h,(exactBound d).mp bound⟩
end Domain36
end
#print axioms Domain36.exactBound
#print axioms Domain36.graph
