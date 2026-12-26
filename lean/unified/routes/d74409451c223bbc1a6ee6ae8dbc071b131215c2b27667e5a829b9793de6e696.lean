import Proof
set_option autoImplicit false
noncomputable section
open WholeReference
open private WholeReference.lhs WholeReference.dot from WholeReference
namespace Audit36
-- Single requirement, one purchase variable and one uncertainty coordinate.
-- On [0,2] the perspective t*(v/t)^2 tends to zero at the only feasible
-- zero-scale point v=0. Its value at scale 1 is x^2.
abbrev q : GParam := ⟨1,1,2,0,0⟩
theorem result : ¬ ∃ d : GInput q, ∀ v : ℝ, 0 ≤ v → v ≤ 2 →
    WholeReference.lhs d 0 (fun _ => v) 1 0 = v^2 := by
  rintro ⟨d,h⟩
  have h0 := h 0 le_rfl (by norm_num)
  have h1 := h 1 zero_le_one (by norm_num)
  have h2 := h 2 (by norm_num) le_rfl
  norm_num [WholeReference.lhs,WholeReference.dot,q,Fin.sum_univ_succ] at h0 h1 h2
  linarith
end Audit36
end
#check Audit36.result
#print axioms Audit36.result
