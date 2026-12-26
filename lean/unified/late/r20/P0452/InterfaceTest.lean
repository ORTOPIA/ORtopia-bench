import WholeReference
import Mathlib.Tactic.NormNum
noncomputable section
open CompleteCareAction
open scoped BigOperators
theorem tailAtZero {p : Parameter} (d : Input p) (k : K p) (h : lawOK d k) :
    tail d k 0 = 1 := by simpa [tail] using h.2.1
def one : Parameter := ⟨1,1,0,fun _ => 0⟩
def half (d : Input one) : Input one :=
  {d with zeroMass := fun _ => 1/2, visitMass := fun _ _ => 1/2}
theorem zeroAndOne (d : Input one) (k : K one) :
    lawOK (half d) k ∧ tail (half d) k 1 = 1/2 ∧
    (∑ j : J one k, ((j.val+1 : Nat) : ℝ) * (half d).visitMass k j) = 1/2 := by
  have h : one.lastVisit k = 0 := rfl
  norm_num [lawOK, tail, half, J, h, Fin.sum_univ_one]
#print axioms zeroAndOne
end
