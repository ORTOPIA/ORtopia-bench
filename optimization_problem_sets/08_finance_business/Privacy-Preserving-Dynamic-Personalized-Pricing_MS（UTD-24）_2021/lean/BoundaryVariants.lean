import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace PrivatePricingBoundary
-- A scalar feature maps p to p-1/2. If the displayed selected price is
-- p_n=1/2, its feature is zero. At trial p=0 the revenue term is zero.
-- For gamma=Lambda=1 the optimistic bonus is |feature|, and clipping at
-- one is inactive. Literal and candidate-price evaluation therefore differ.
theorem selectedFeatureAndTrialFeatureGiveDifferentScores :
    min (1:ℝ) |(1/2:ℝ)-1/2| = 0 ∧ min (1:ℝ) |(0:ℝ)-1/2| = 1/2 := by
  rw [abs_of_nonpos (show (0:ℝ)-1/2 ≤ 0 by norm_num)]
  norm_num
-- With a new scalar feature 1, the unperturbed covariance adds one.
-- Coupling the released row with the same arbitrary noise demonstrates a
-- difference for every realization, including nonzero Gaussian noise.
theorem releasingCurrentRowChangesCovariance (past noise : ℝ) :
    past+noise < past+1^2+noise := by linarith [sq_nonneg (1:ℝ)]
-- The two epsilon allocations differ for every strictly positive numerator
-- and denominator (the denominator here denotes the common square-root term).
theorem allocationWithExtraTwoIsStrictlySmaller {eps denom : ℝ} (e : 0<eps) (d : 0<denom) :
    eps/(2*denom) < eps/denom := by
  apply div_lt_div_of_pos_left e d
  linarith
end PrivatePricingBoundary
