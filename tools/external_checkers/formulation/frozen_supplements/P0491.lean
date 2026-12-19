import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
namespace Atom
-- Evaluated at an atom at zero and a positive continuous component.
noncomputable def mixedCDF (x : ℝ) : ℝ :=
  if x < 0 then 0 else 1 - (1/2) * Real.exp (-x)
theorem zero_and_negative : 1 - mixedCDF 0 = 1/2 ∧ 1 - mixedCDF (-1) = 1 := by
  norm_num [mixedCDF]
#print axioms zero_and_negative
theorem weak_vs_tail : (1:ℝ) - 1/2 ≠ 1 := by norm_num
-- At w1=w2=1/2, m1=1, m2=3 and q=1/2 the two printed drifts also differ.
theorem printed_drift : (1/2:ℝ)*(1-2) ≠ (1/2)*(1/2)*(2-1) := by norm_num
#print axioms weak_vs_tail
#print axioms printed_drift
end Atom
