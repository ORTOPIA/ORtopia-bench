import Submission
set_option autoImplicit false
noncomputable section
open WholeReference
open scoped BigOperators
namespace Tests
abbrev exP : Parameter := ⟨2,3,fun _ => 1⟩
def vary (d : Input exP) : Input exP :=
  { d with emergencyBrake := fun k e => if k.val = 0 then 1 else if e.val = 0 then 2 else 5
           accelerationMax := fun k e => if k.val = e.val then 2 else 3
           checkPair := fun i j _ _ u => decide (i.val = 0 ∧ j.val = 1 ∧ u.val = 2) }
example (d : Input exP) : (vary d).emergencyBrake 0 0 = 1 ∧ (vary d).emergencyBrake 1 0 = 2 ∧
    (vary d).emergencyBrake 1 1 = 5 ∧ (vary d).checkPair 0 1 0 0 2 = true ∧
    (vary d).checkPair 0 1 0 0 0 = false := ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem safetyComparison {p : Parameter} (d : Input p) (x : Plan p)
    (i j : Train p) (a : Leg p i) (b : Leg p j) (s : Seg p) :
    brakingSafe d x i j a b s ↔ Manuscript.check d x i j a b s := by
  simp only [brakingSafe, Manuscript.check, bit, decide_eq_true_eq, ge_iff_le, mul_comm]
end Tests
end
