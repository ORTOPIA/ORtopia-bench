import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace WorkloadVariance
-- Var(aX) = a² Var(X). The SDE multiplies the named driver by σ_w.
def outputVariance (sigma varianceRate : ℝ) : ℝ := sigma^2 * varianceRate
theorem standard_driver (sigma : ℝ) : outputVariance sigma 1 = sigma^2 := by
  simp [outputVariance]
theorem two_variance_readings : outputVariance 2 1 = 4 ∧ outputVariance 2 (2^2) = 16 := by
  norm_num [outputVariance]
end WorkloadVariance
