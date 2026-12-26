import Mathlib.Tactic.Positivity
import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000
noncomputable section
open WholeReference
open scoped BigOperators
open Classical
attribute [local instance] Classical.propDecidable

namespace TrialP0473
/- The R27 square bound for the supplier is recomputed under the current
   public contract (unit half-width, cost three, linear nominal demand).
   A quantity above expected demand separates plans reporting sales in
   place of the quantity ordered, independently of private coordinates. -/
abbrev par : GParam := ()
def subsidy : ℝ := 199/18
def best : GPlan par := ⟨subsidy,9,112/9⟩
def mean (p : ℝ) := 8-2*(p-subsidy)
def sales (m q : ℝ) := if q ≤ m-1 then q else if m+1 ≤ q then m else m-(m+1-q)^2/4

theorem admitted : (model par).accepts () := trivial

theorem low (m q : ℝ) : sales m q ≤ q := by
  unfold sales
  split_ifs <;> nlinarith [sq_nonneg (q-(m-1))]

theorem envelope (p m q : ℝ) (hp : 3 ≤ p) :
    p*(p*sales m q - 3*q) ≤ p*(p-3)*m - 3*p + 9 := by
  unfold sales
  split_ifs with h h'
  · nlinarith only [mul_nonneg (mul_nonneg (by linarith : 0 ≤ p) (by linarith : 0 ≤ p-3))
      (sub_nonneg.mpr h),sq_nonneg (p-3)]
  · nlinarith only [mul_nonneg (by linarith : 0 ≤ p) (sub_nonneg.mpr h')]
  · nlinarith only [sq_nonneg (p*(q-m-1)+6)]

theorem profit (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p * sales (mean p) q - 3*q ≤ 212/3 := by
  by_cases h : p ≤ 3
  · nlinarith only [mul_le_mul_of_nonneg_left (low (mean p) q) hp,
        mul_le_mul_of_nonneg_right h hq]
  have hh : 3 ≤ p := (lt_of_not_ge h).le
  apply (mul_le_mul_left (by linarith : 0 < p)).mp
  apply le_trans (envelope p (mean p) q hh)
  unfold mean subsidy
  nlinarith only [mul_nonneg (sq_nonneg (p-9)) (show 0 ≤ 2*p-1/9 by linarith)]

theorem optimal : (model par).feasible () best := by
  change 0 ≤ subsidy ∧ (0 ≤ (112:ℝ)/9 ∧ 0 ≤ (9:ℝ) ∧ (9:ℝ) ≤ subsidy+7/2) ∧
    3 ≤ sales (mean 9) (112/9) ∧
    ∀ p q : ℝ, (0 ≤ q ∧ 0 ≤ p ∧ p ≤ subsidy+7/2) →
      p * sales (mean p) q - 3*q ≤ 9*sales (mean 9) (112/9)-3*(112/9)
  refine ⟨by norm_num [subsidy],by norm_num [subsidy],by norm_num [sales,mean,subsidy],?_⟩
  rintro p q ⟨hq,hp,_⟩
  apply le_trans (profit p q hp hq)
  norm_num [sales,mean,subsidy]

theorem separate : ¬ PlanGraph.Equivalent (model par) (submitted par) := by
  apply PlanGraph.refOnly (a:=model par) (b:=submitted par) () best admitted optimal
  rintro ⟨x,_,eq,_⟩
  have ub : ∀ y : (submitted par).Raw (),
      ((submitted par).observe () y).units ≤ 8-2*(((submitted par).observe () y).price -
        ((submitted par).observe () y).subsidy) := by
    intro y
    dsimp only [submitted]
    try split_ifs
    all_goals first | linarith | (apply sub_le_self; exact div_nonneg (mul_self_nonneg _) (by norm_num))
  have impossible := ub x
  rw [eq] at impossible
  change (112:ℝ)/9 ≤ 8 - 2*(9-199/18) at impossible
  norm_num at impossible
end TrialP0473
end
