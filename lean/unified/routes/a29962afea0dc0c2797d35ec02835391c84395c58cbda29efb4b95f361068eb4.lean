import Seal
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace R15
open Classical PlanGraph
open scoped BigOperators
open Physical
theorem result (I J Ω : Type) [Fintype I] [Fintype J] [MeasurableSpace Ω]
    (f : Market I J Ω → Rule I J Ω → Prop) :
    Equivalent (paper I J Ω f) (original I J Ω f) ∧
    ∀ d, (paper I J Ω f).accepts d → ∀ v : ℝ,
      (∃ x, (paper I J Ω f).feasible d x ∧ v ≤ referenceRate d x) ↔
      (∃ y, (original I J Ω f).feasible d y ∧ v ≤ submittedRate d y) := by
  have h := sameFamily I J Ω f
  refine ⟨h,?_⟩
  intro d hd v
  constructor
  · rintro ⟨x,hx,hv⟩
    obtain ⟨y,hy,_,e⟩ := (h.2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
    exact ⟨y,hy,le_trans hv (le_of_eq e.symm)⟩
  · rintro ⟨y,hy,hv⟩
    obtain ⟨x,hx,_,e⟩ := (h.2 d hd _ _).mpr ⟨y,hy,rfl,rfl⟩
    exact ⟨x,hx,le_trans hv (le_of_eq e.symm)⟩
end R15
end
#check R15.result
#print axioms R15.result
