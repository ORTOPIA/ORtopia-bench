import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
namespace BayesianWeightBoundary
-- In a no-purchase interval the weight ODE on p.4 and the drift in the
-- p.5 HJB have opposite signs whenever the component mean is below the mixture mean.
theorem noPurchaseDriftsHaveOppositeSigns {weight component mixture survival : ℝ}
    (w : 0<weight) (h : component<mixture) (s : 0<survival) :
    weight*(component-mixture)<0 ∧ 0<survival*(weight*(mixture-component)) := by
  exact ⟨mul_neg_of_pos_of_neg w (sub_neg.mpr h), mul_pos s (mul_pos w (sub_pos.mpr h))⟩
-- Gamma(1,1) and Gamma(3,1), equal mixture weights and purchase probability 1/2.
theorem twoGammaComponentsSeparateTheDrifts :
    (1/2:ℝ)*(1-((1/2)*1+(1/2)*3)) = -1/2 ∧
    (1/2:ℝ)*((1/2)*(((1/2)*1+(1/2)*3)-1))=1/4 := by norm_num
-- For J(b1,b2)=b1+3 b2 the separate unbound partial derivatives
-- take different values. Adding both as scoped derivatives gives four.
theorem unboundComponentDoesNotSpecifyDerivative :
    (1:ℝ) ≠ 3 ∧ 1+3 ≠ (1:ℝ) ∧ 1+3 ≠ (3:ℝ) := by norm_num
end BayesianWeightBoundary
