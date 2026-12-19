import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace TradeCreditDemandBoundary

-- On [0,1], the distribution F(x)=2x-x² has density 2(1-x),
-- survival (1-x)² and hence hazard 2/(1-x) on the open support.
theorem triangularHazardStrictlyIncreases (a b : ℝ) (lt : a < b) (upper : b < 1) :
    2 / (1 - a) < 2 / (1 - b) := by
  apply (div_lt_div_iff (by linarith : 0 < 1-a) (by linarith : 0 < 1-b)).mpr
  linarith

theorem triangularDemandDiffersFromUniformAtMidpoint :
    2 * (1 / 2 : ℝ) - (1 / 2 : ℝ)^2 ≠ 1 / 2 := by norm_num

end TradeCreditDemandBoundary
