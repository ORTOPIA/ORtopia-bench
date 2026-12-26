import Proof
set_option autoImplicit false
noncomputable section
open WholeReference
namespace Audit163
abbrev p : GParam := ⟨1,2,1,1⟩
-- Roads 0 and 1 have the same ordered endpoints, road 2 returns to the depot.
def ends (r : Fin 3) : Node p × Node p := if r = 2 then (1,0) else (0,1)
def rawTime (r : Fin 3) : Nat := if r = 1 then 2 else 1
theorem result :
    (∀ r : Fin 3, 0 < rawTime r ∧ (ends r).1 ≠ (ends r).2) ∧
    ¬ ∃ d : GInput p, ∀ r : Fin 3, rawTime r = d.travel (ends r).1 (ends r).2 := by
  constructor
  · decide
  · rintro ⟨d,h⟩
    have a : rawTime 0 = rawTime 1 := (h 0).trans (h 1).symm
    exact (by decide : rawTime 0 ≠ rawTime 1) a
end Audit163
end
#check Audit163.result
#print axioms Audit163.result
