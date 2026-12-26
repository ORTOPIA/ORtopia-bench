import Submission
set_option autoImplicit false
noncomputable section
open WholeReference
open scoped BigOperators
namespace Tests
abbrev exP : Parameter := ⟨1,2,2,fun k => if k.val = 0 then 0 else 2⟩
def hetero (d : Input exP) : Input exP :=
  { d with seats := fun k => if k.val = 0 then 1 else 2
           low := fun k => if k.val = 0 then 0 else 1/2
           high := fun k => if k.val = 0 then 1/2 else 1
           battery := fun k => if k.val = 0 then 10 else 20
           rate := fun k => if k.val = 0 then 3 else 4 }
theorem differentSeats (d : Input exP) : (hetero d).seats 0 = 1 ∧ (hetero d).seats 1 = 2 := ⟨rfl,rfl⟩
example : exP.trips 0 = 0 ∧ exP.trips 1 = 2 := ⟨rfl,rfl⟩
example (d : Input exP) (s : ℝ) : soc (hetero d) 1 s ↔
    (0 ≤ s ∧ s ≤ 1 ∧ 1/2 ≤ s ∧ s ≤ 1) := Iff.rfl
example (x : Plan exP) : x.dispatch 1 2 = x.dispatch 1 (Fin.last 2) := rfl
end Tests
end
