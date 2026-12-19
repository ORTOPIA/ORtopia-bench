import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
namespace WholesaleEndpoint
noncomputable section
-- Price is constantly two. Demand is zero or one, each with probability one half.
def mean (a b : ℝ) := (a+b)/2
def priceMean := mean 2 2
def priceSecond := mean (2^2) (2^2)
def demandMean := mean 0 1
def demandSecond := mean (0^2) (1^2)
def cross := mean (2*0) (2*1)
def sd := Real.sqrt (demandSecond - demandMean^2)
def beta := priceSecond/4
def wholesaleUpper := (priceMean+
  (cross*demandMean-sd*Real.sqrt (priceSecond*demandSecond-cross^2))/demandSecond)/2
def endpoint := priceMean/2 - 0
theorem legal_threshold : wholesaleUpper = 1 := by
  norm_num [wholesaleUpper, priceMean, priceSecond, cross, demandMean, demandSecond, sd, mean,
    show Real.sqrt (1/4) = 1/2 by
      rw [show (1/4 : ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1/2)]]
theorem denominator_vanishes : Real.sqrt (beta-endpoint^2) = 0 := by
  norm_num [beta,endpoint,priceSecond,priceMean,mean]
theorem right_endpoint_for_every_lower (w : ℝ) (hw : 0 < w) :
    priceMean/2-w ≤ endpoint ∧ endpoint ≤ priceMean/2 ∧ 0 < wholesaleUpper := by
  rw [legal_threshold]
  simp only [endpoint, sub_zero]
  exact ⟨sub_le_self _ hw.le, le_rfl, zero_lt_one⟩
end
end WholesaleEndpoint
