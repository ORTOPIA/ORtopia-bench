import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
theorem direct : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd z v
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    exact (effective (p:=p) d hd x _).mpr ⟨hx,rfl⟩
  · intro h
    obtain ⟨hf,hv⟩ := (effective (p:=p) d hd z v).mp h
    exact ⟨z,hf,rfl,hv⟩
end R14
end
#print axioms R14.direct
#check R14.direct

