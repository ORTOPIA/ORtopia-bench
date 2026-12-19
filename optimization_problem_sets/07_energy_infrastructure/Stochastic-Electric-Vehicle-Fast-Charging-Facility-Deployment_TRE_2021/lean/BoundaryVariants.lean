import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Integrals
namespace ChargerThresholdBoundary
-- With a Uniform[0,1] range error the CDF equals x on the support.
-- At alpha=1/2, the strict Appendix B acceptance range has no largest point.
theorem strictUniformCutoffHasNoLargest {x : ℝ} (nonnegative : 0≤x) (h : x<1/2) :
    ∃ y : ℝ, 0≤y ∧ x<y ∧ y<1/2 := by
  refine ⟨(x+1/2)/2, ?_, ?_, ?_⟩ <;> linarith
theorem equalityAtAlphaChangesReachability :
    (1/2:ℝ)≤1/2 ∧ ¬(1/2:ℝ)<1/2 := by norm_num
-- At end flow two and affine delay t(q)=1+q, the literal constant
-- integral has rectangle area six. Integrating t(q) gives trapezoid area four.
theorem congestionCorrectionsDiffer :
    (2*(1+2)-2*(1+2):ℝ)=0 ∧ (2*(1+2)-2*((1+0)+(1+2))/2:ℝ)=2 := by norm_num
-- Check the interval integrals themselves. For t(q)=q the two objective
-- corrections at q_a=2 are zero and two, respectively.
theorem fixedAndDummyFlowIntegralsChangeLowerObjective :
    2*2-(∫ _ : ℝ in (0:ℝ)..2, (2:ℝ)) = 0 ∧
    2*2-(∫ q : ℝ in (0:ℝ)..2, q) = 2 := by
  rw [intervalIntegral.integral_const, integral_id]
  norm_num
end ChargerThresholdBoundary
