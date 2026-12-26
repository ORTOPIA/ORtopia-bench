import Submission
import Mathlib.Tactic.Abel
open WholeReference
noncomputable section
open scoped BigOperators
theorem commonBranchPrice (z old : ℝ) (p : Parameter) (w q : Branch p → ℝ)
    (hw : (∑ i, w i) = 1) :
    z-old + (∑ i, w i * (q i-z)) = (∑ i, w i * q i) - old := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  abel
#print axioms commonBranchPrice
end
