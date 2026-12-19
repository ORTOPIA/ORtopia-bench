import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
open MeasureTheory Filter
namespace Pointwise
noncomputable def prob (t : ℝ) : ℝ := if t = 1 then 1/2 else 1
noncomputable def rhs (t : ℝ) := (1/2:ℝ) - prob t/2
theorem differs : rhs 1 ≠ 0 := by norm_num [rhs,prob]
theorem ae_zero : ∀ᵐ t ∂(volume : Measure ℝ), rhs t = 0 := by
  have h : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({1}:Set ℝ) := by
    rw [ae_iff]
    simpa using (measure_singleton (μ := (volume : Measure ℝ)) (1:ℝ))
  filter_upwards [h] with t ht
  have ht' : t ≠ 1 := ht
  norm_num [rhs,prob,ht']
theorem balance (a : ℝ) : ∫ t in Set.Icc 0 a, rhs t = 0 := by
  have h := ae_restrict_of_ae (μ := (volume : Measure ℝ)) (s := Set.Icc 0 a) ae_zero
  calc
    _ = ∫ _ in Set.Icc 0 a, (0:ℝ) := integral_congr_ae h
    _ = 0 := by simp
#print axioms differs
#print axioms balance
end Pointwise
