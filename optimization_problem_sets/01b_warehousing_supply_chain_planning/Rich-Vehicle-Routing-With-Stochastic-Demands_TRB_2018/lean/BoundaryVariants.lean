import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace WasteSamplingBoundary
-- A centered two-point error takes values -1 and +1 with equal mass.
-- At inventory threshold one, the exact law and a one-draw sample frequency
-- differ whenever the draw is -1 (an event with probability one half).
private def hit (error : ℤ) : Nat := if 1 ≤ error then 1 else 0
theorem finiteSampleFrequencyIsNotTheLaw :
    (((hit (-1) + hit 1 : Nat) : ℝ)/2) = 1/2 ∧ (hit (-1) : ℝ)/1 = 0 := by norm_num [hit]
-- A sample column for a different period can give a different result in
-- (B.2), even though all thresholds and the scenario count are unchanged.
theorem unboundPeriodCanFlipStockout : hit (-1)=0 ∧ hit 1=1 := by decide
-- If no scenario survives the preceding periods, the ratio in (B.3)
-- is 0/0. The defining equation admits every conditional probability.
theorem zeroSurvivorsLeaveConditionalUnidentified (q : ℝ) :
    (0:ℝ)*q=0 ∧ ((0:ℝ)*0=0 ∧ (0:ℝ)*1=0 ∧ (0:ℝ)≠1) := by simp
end WasteSamplingBoundary
