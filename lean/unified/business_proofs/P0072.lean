import Proof
set_option autoImplicit false
namespace Business0072
open WholeReference PlanGraph
-- Only rows for roads absent from the network can possibly separate
-- the graphs. No unused, but allowed, road is removed in this result.
theorem exactCriterion (p : GParam) (d : GInput p) :
    (∀ x v, Reachable (model p) d x v ↔ Reachable (submitted p) d x v) ↔
      ∀ x, (submitted p).feasible d x → absent d x := by
  constructor
  · intro pair x hx
    obtain ⟨y,hy,h,_⟩ := (pair x _).mpr ⟨x,hx,rfl,rfl⟩
    change y = x at h
    subst y
    exact ((same d x).mp hy).2
  · intro missing x v
    constructor
    · rintro ⟨a,ha,ha',hv⟩
      exact ⟨a,((same d a).mp ha).1,ha',(cost d a ha).symm.trans hv⟩
    · rintro ⟨a,ha,ha',hv⟩
      have hr := (same d a).mpr ⟨ha,missing a ha⟩
      exact ⟨a,hr,ha',(cost d a hr).trans hv⟩

theorem missingRoadBounds (p : GParam) (d : GInput p) (h : certified d) :
    ∀ x v, Reachable (model p) d x v ↔ Reachable (submitted p) d x v :=
  (exactCriterion p d).mpr (fun x hx => redundant d x h hx)
end Business0072
#print axioms Business0072.exactCriterion
#print axioms Business0072.missingRoadBounds
#print axioms MissingRoad.discrepancy

