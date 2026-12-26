import Proof
set_option autoImplicit false
noncomputable section
open WholeReference
open private WholeReference.travel from WholeReference
namespace Audit110
def rawTravel (j : Fin 19) : ℝ := if j = 18 then 2 else 1
theorem result : ¬ ∃ d : Data, ∀ j, rawTravel j = WholeReference.travel d j := by
  rintro ⟨d,h⟩
  have eq : WholeReference.travel d 0 = WholeReference.travel d 18 := by
    rfl
  have a := ((h 0).trans eq).trans (h 18).symm
  norm_num [rawTravel,show (0 : Fin 19) ≠ 18 by decide] at a
end Audit110
end
#check Audit110.result
#print axioms Audit110.result
