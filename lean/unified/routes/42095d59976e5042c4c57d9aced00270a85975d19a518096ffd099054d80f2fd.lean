import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
theorem sameValues : ∀ p : GParam, (WholeReference.model p).sense = (submitted p).sense ∧
    ∀ d, (WholeReference.model p).accepts d → ∀ v,
    ((∃ x, (WholeReference.model p).feasible d x ∧ (WholeReference.model p).value d x = v) ↔
     ∃ x, (submitted p).feasible d x ∧ (submitted p).value d x = v) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd v
  have h := (effective p).2 d (previous p d hd)
  constructor
  · rintro ⟨x,hx,hv⟩
    obtain ⟨y,hy,_,hw⟩ := (h _ v).mp ⟨x,hx,rfl,hv⟩
    exact ⟨y,hy,hw⟩
  · rintro ⟨y,hy,hv⟩
    obtain ⟨x,hx,_,hw⟩ := (h _ v).mpr ⟨y,hy,rfl,hv⟩
    exact ⟨x,hx,hw⟩
end R14
end
#print axioms R14.sameValues
#check R14.sameValues

