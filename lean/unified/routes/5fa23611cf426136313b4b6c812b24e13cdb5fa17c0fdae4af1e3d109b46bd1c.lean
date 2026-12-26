import Proof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace R17
open WholeReference
-- Raw symbols Dfix and Afix are real. A single trip from 1/2 to 3/2
-- satisfies the daily time bounds. It cannot be copied into fixedDep.
theorem result {p : Parameter} (d : Input p) (t : Passenger p) (e : Movement t) :
    (0 : ℝ) ≤ 1/2 ∧ (1:ℝ)/2 ≤ 3/2 ∧ (3:ℝ)/2 ≤ 1440 ∧
    (d.fixedDep t e : ℝ) ≠ 1/2 := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  by_cases h : d.fixedDep t e = 0
  · rw [h]; norm_num
  · have lo : (1:ℝ) ≤ d.fixedDep t e := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    linarith
#print axioms R17.result
#check R17.result
end R17
end
