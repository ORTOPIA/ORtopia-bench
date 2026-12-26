import WholeReference
import Mathlib.Tactic.NormNum
noncomputable section
open WholeReference
theorem variableTarget {a : Parameter} (d : Input a) (x : Plan a)
    (h : sales d x.subsidy x.price x.units = 3) :
    promotion {d with target := 3} x ∧ ¬ promotion {d with target := 4} x := by
  change (3 : ℝ) ≤ sales d x.subsidy x.price x.units ∧ ¬ (4 : ℝ) ≤ sales d x.subsidy x.price x.units
  rw [h]
  norm_num
#print axioms variableTarget
end
