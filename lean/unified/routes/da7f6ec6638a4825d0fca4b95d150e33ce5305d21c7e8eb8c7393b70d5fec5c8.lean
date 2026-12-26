import Proof
set_option autoImplicit false
noncomputable section
open WholeReference
namespace Audit161
abbrev p : GParam := ⟨2,2,1,2,6⟩
def rawSeats (n : Plane p) : Nat := 1 + n.val
-- The actual seat clause of WholeReference.feasible, specialized to a single two-person group.
theorem result : ¬ ∃ d : GInput p,
    ∀ n : Plane p, (2 ≤ rawSeats n ↔ 2 ≤ d.seats) := by
  rintro ⟨d,h⟩
  have yes : 2 ≤ rawSeats 1 := by decide
  have no : ¬ 2 ≤ rawSeats 0 := by decide
  exact no ((h 0).mpr ((h 1).mp yes))
end Audit161
end
#check Audit161.result
#print axioms Audit161.result
