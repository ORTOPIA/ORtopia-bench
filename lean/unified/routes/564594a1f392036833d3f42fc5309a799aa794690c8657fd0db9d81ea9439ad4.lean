import Proof
set_option autoImplicit false
noncomputable section
open WholeReference
namespace Audit55
abbrev p : GParam := ⟨2,2,1,2,2,1⟩
def rawInitial (k : K p) : ℝ := if k = 0 then 1 else 2
def rawRate (r : R p) : ℝ := if r = 0 then 1 else 2
theorem result :
    (¬ ∃ d : GInput p, ∀ k : K p, rawInitial k = d.initialBattery) ∧
    (¬ ∃ d : GInput p, ∀ r : R p, rawRate r = d.rideRate) := by
  constructor
  · rintro ⟨d,h⟩
    have a := (h 0).trans (h 1).symm
    norm_num [rawInitial,p,K] at a
  · rintro ⟨d,h⟩
    have a := (h 0).trans (h 1).symm
    norm_num [rawRate,p,R] at a
end Audit55
end
#check Audit55.result
#print axioms Audit55.result
