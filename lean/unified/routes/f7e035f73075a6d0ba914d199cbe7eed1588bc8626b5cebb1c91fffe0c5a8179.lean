import Proof
set_option autoImplicit false
noncomputable section
open WholeReference
namespace Audit184
abbrev p : GParam := ⟨1,1,2,1,1,1,1,0,1⟩
-- One price choice and two customers. Evaluate the coefficient of a unit of sales.
def rawPrice (c : Customer p) : ℝ := if c = 0 then 1 else 2
def rawHolding (n : Season p) : ℝ := if n = 0 then 1 else 2
theorem result :
    (¬ ∃ d : GInput p, ∀ c : Customer p, rawPrice c = d.tariff 0 0 0 0) ∧
    (¬ ∃ d : GInput p, ∀ n : Season p, rawHolding n = d.holdingCost 0 0) := by
  constructor
  · rintro ⟨d,h⟩
    have a := (h 0).trans (h 1).symm
    norm_num [rawPrice,p,Customer] at a
  · rintro ⟨d,h⟩
    have a := (h 0).trans (h 1).symm
    norm_num [rawHolding,p,Season] at a
end Audit184
end
#check Audit184.result
#print axioms Audit184.result
