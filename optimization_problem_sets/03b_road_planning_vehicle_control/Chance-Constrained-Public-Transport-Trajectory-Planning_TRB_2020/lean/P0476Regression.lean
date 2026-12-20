import WholeReference
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Inv

namespace P0476Regression
open WholeReference
noncomputable section

def p : Parameter := ⟨0, 0, 0⟩
def d : Input p where
  issue := 0
  eta := 10
  relaxation := 2
  speed := 0
  position := 0
  limit := 1
  bottleneck := 1
  tolerance := 1
  reference := fun _ => 4
  track := fun _ => 1
  inputWeight := fun _ => 1
  jam := fun _ _ _ => []
  discharge := fun _ _ _ => []
  critical := fun _ => 1

def x : Decision p where
  control := fun t => if t.val = 1 then 2 else 0
  speed := fun t => if t.val = 2 then 2 else 0
  position := fun t => if 3 ≤ t.val then 4 else 0

theorem exampleValid : (model p).accepts d := by
  norm_num [model, p, d, div_le_iff (show (0:ℝ) < 4 by norm_num), le_div_iff (show (0:ℝ) < 2 by norm_num)]

  exact ⟨(Nat.cast_le (α := ℝ) (m := 5) (n := 8)).mpr (by decide), (Nat.cast_le (α := ℝ) (m := 4) (n := 5)).mpr (by decide)⟩

theorem exampleFeasible : (model p).feasible d x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · change |(4:ℝ) - 4| < 1
    simp
  · rfl
  · exact le_refl _
  · exact le_min zero_le_one zero_le_one
  intro t
  refine ⟨?_, ?_, ?_⟩
  · have ht : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 := by
      have lt : t.val < 5 := t.isLt
      omega
    rcases ht with h|h|h|h|h <;> norm_num [x, d, h, Fin.val_succ] <;> decide
  · have ht : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 := by
      have lt : t.val < 5 := t.isLt
      omega
    rcases ht with h|h|h|h|h <;> norm_num [x, d, h, Fin.val_succ, show (3:Nat) ≤ 4 by decide, show (3:Nat) ≤ 5 by decide, show (4:Nat) ≠ 2 by decide]
  · intro l
    exact Fin.elim0 l

theorem excludedByOldRow : ¬ (∀ t, 0 ≤ x.control t ∧ x.control t ≤ min d.limit d.bottleneck) := by
  intro h
  have h1 := (h ⟨1, by decide⟩).2
  norm_num [x, d] at h1

end
end P0476Regression
#print axioms P0476Regression.exampleValid
#print axioms P0476Regression.exampleFeasible
#print axioms P0476Regression.excludedByOldRow
