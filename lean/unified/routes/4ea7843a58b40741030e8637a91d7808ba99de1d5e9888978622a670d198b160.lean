import Proof

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option maxRecDepth 6100
noncomputable section
namespace R15
open RegularVersion MeasureTheory
theorem result (p : GParam) [MeasurableSpace p.Omega] :
    PlanGraph.Equivalent (interpret p (gold (enlarged p)))
      (interpret p (output (enlarged p) (completeSpace p))) ∧
    ∀ (a : Data p) (x : GPlan (enlarged p)),
      (submitted (enlarged p)).feasible (decode a) x →
      ∃ y, (gold (enlarged p)).feasible (decode a) y ∧
        (gold (enlarged p)).value (decode a) y = (submitted (enlarged p)).value (decode a) x ∧
        y.space.1 = x.space.1 ∧
        ∀ᵐ w ∂(a.law x.space.1), ∀ i, y.control i w = x.control i w := by
  refine ⟨effective p,?_⟩
  intro a x hx
  have h := RegularVersion.reverse (decode a) (derived a) (completeSpace p) (paired a) x hx
  exact ⟨canon (decode a) (completeSpace p) x,h.1,h.2,faithful a x hx⟩
end R15
end
#print axioms R15.result
#check R15.result
