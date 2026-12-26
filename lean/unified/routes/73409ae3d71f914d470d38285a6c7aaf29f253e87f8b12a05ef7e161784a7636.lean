import Proof
set_option autoImplicit false
noncomputable section
open WholeReference
namespace Audit173
abbrev p : GParam := ⟨1,1,1,2,0⟩
-- One minute, two sites. Unit purchases in all three weathers give a 1/60 factor on both sides.
def rawTariff (s : Site p) : ℝ := if s = 0 then 1 else 2
theorem result :
    (¬ ∃ d : GInput p, ∀ s : Site p, rawTariff s = d.tariff 0) ∧
    (¬ ∃ d : GInput p, (∀ q : ℝ, q ≤ 1 ↔ q ≤ d.gridLimit 0) ∧
        (∀ q : ℝ, |q| ≤ 2 ↔ |q| ≤ d.gridLimit 0)) := by
  constructor
  · rintro ⟨d,h⟩
    have a := (h 0).trans (h 1).symm
    norm_num [rawTariff,p,Site] at a
  · rintro ⟨d,h₁,h₂⟩
    have hi := (h₂ 2).mp (by norm_num)
    norm_num at hi
    have lo := (h₁ 2).mpr hi
    norm_num at lo
end Audit173
end
#check Audit173.result
#print axioms Audit173.result
