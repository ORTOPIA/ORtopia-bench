import Proof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace R17
open WholeReference
-- With zero departures, a nonnegative deviation must be at least the
-- nonnegative target. Original symbol alpha allows a half-trip target.
theorem result {p : Parameter} (d : Input p) (l : Line) (k : Fin p) :
    0 ≤ (1/2 : ℝ) ∧ (d.target l k : ℝ) ≠ 1/2 := by
  refine ⟨by norm_num,?_⟩
  by_cases h : d.target l k = 0
  · rw [h]; norm_num
  · have lo : (1:ℝ) ≤ d.target l k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    linarith
#print axioms R17.result
#check R17.result
end R17
end
