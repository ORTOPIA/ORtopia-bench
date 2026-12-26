import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- P0473. Reference (1)-(2) and line 114 versus original choices/response.
   Subsidy 3, unit cost 1, target 16/9. Uniform error on [-2,2].
   The baseline is 6/(z+3) for z>=-2 with its quadratic Taylor continuation
   to the left, positive and strictly decreasing. The continuation prevents
   imposing an effective-price bound. Its junction has third-order contact.
   Crucially, BOTH tested prices and outputs are positive. Only the
   almost-sure nonnegative-demand condition excludes the deviation. -/
namespace Audit473
noncomputable section
def y (z : ℝ) :=
  if -2 ≤ z then 6/(z+3) else 6*(1-(z+2)+(z+2)^2)

lemma posY (z : ℝ) : 0 < y z := by
  unfold y
  split_ifs with h
  · exact div_pos (by norm_num) (by linarith)
  · nlinarith [sq_nonneg (z+2)]

lemma decreasing (z w : ℝ) (h : z < w) : y w < y z := by
  unfold y
  split_ifs with a b
  · exact (div_lt_div_iff (by linarith : (0:ℝ)<w+3) (by linarith : (0:ℝ)<z+3)).mpr
      (by linarith)
  · have g : 6/(w+3) ≤ 6 := (div_le_iff (by linarith : (0:ℝ)<w+3)).mpr (by linarith)
    nlinarith [sq_nonneg (z+2)]
  · linarith
  · nlinarith [mul_pos (by linarith : (0:ℝ)<w-z) (by linarith : (0:ℝ)< -(z+w+4))]

lemma junction (t : ℝ) (h : 0 ≤ t) :
    (y (t-2) - 6*(1-t+t^2))*(1+t) = -6*t^3 := by
  rw [y,if_pos (by linarith)]
  have hz : t - 2 + 3 ≠ 0 := by linarith
  field_simp
  ring

-- For p>=1 at subsidy 3, y=6/p, y'=-6/p^2, y''=12/p^3, density=1/4.
lemma curvature (p : ℝ) (h : 1 ≤ p) :
    2*(-6/p^2)+(p-1)*(12/p^3)+1/p^3*(1/(1/4)) < 0 := by
  have g : 0 < p := by linarith
  have m : 0 < p^3 := pow_pos g _

  have hn : p ≠ 0 := ne_of_gt g
  have eq : 2*(-6/p^2)+(p-1)*(12/p^3)+1/p^3*(1/(1/4)) = -8/p^3 := by
    field_simp
    ring
  rw [eq]
  exact div_neg_of_neg_of_pos (by norm_num) m

-- Uniform expected min: if q is between the endpoints, the integral
-- splits as [d^2/2]_(m-2)^q + q*(m+2-q), divided by interval length 4.
def sales (m q : ℝ) :=
  if q ≤ m-2 then q else if m+2 ≤ q then m
  else (q^2/2 - (m-2)^2/2 + q*(m+2-q))/4

open MeasureTheory Set

-- Uniform error in [-2,2] gives density 1/4 on [m-2,m+2].
lemma expected_sales (m q : ℝ) :
    (∫ d in (m-2)..(m+2), min q d) / 4 = sales m q := by
  have low (a b : ℝ) (hab : a ≤ b) (hq : q ≤ a) :
      (∫ d in a..b, min q d) = (b-a)*q := by
    have e : EqOn (fun d : ℝ => min q d) (fun _ => q) (uIcc a b) := by
      rw [uIcc_of_le hab]
      intro d hd
      exact min_eq_left (le_trans hq hd.1)
    rw [intervalIntegral.integral_congr e,intervalIntegral.integral_const,smul_eq_mul]
  have high (a b : ℝ) (hab : a ≤ b) (hq : b ≤ q) :
      (∫ d in a..b, min q d) = (b^2-a^2)/2 := by
    have e : EqOn (fun d : ℝ => min q d) (fun d => d) (uIcc a b) := by
      rw [uIcc_of_le hab]
      intro d hd
      exact min_eq_right (le_trans hd.2 hq)
    rw [intervalIntegral.integral_congr e,integral_id]
  unfold sales
  split_ifs with h g
  · rw [low (m-2) (m+2) (by linarith) h]
    ring
  · rw [high (m-2) (m+2) (by linarith) g]
    ring
  · have cont : Continuous (fun d : ℝ => min q d) := continuous_const.min continuous_id
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable (m-2) q) (cont.intervalIntegrable q (m+2)),
      high (m-2) q (by linarith) le_rfl, low q (m+2) (by linarith) le_rfl]
    ring

lemma sales_bound (m q : ℝ) : sales m q ≤ q := by
  unfold sales
  split_ifs <;> nlinarith [sq_nonneg (q-(m-2))]

def profit (p q : ℝ) := p * sales (y (p-3)) q - q
def allowed (p q : ℝ) := 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ y (p-3)-2

lemma square_bound (p m q : ℝ) (hp : 1 ≤ p) :
    p * (p * sales m q - q) ≤ (p-1)*(p*m-2) := by
  unfold sales
  split_ifs with h k
  · nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ p) (by linarith : 0 ≤ p-1))
        (by linarith : 0 ≤ m-2-q),sq_nonneg (p-1)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ p) (by linarith : 0 ≤ q-m-2)]
  · nlinarith [sq_nonneg (p*(q-m-2)+4)]

theorem manuscript_bound (p q : ℝ) (h : allowed p q) : profit p q ≤ 8/3 := by
  rcases h with ⟨hp,hq,hy⟩
  unfold profit
  by_cases hs : p ≤ 1
  · nlinarith [mul_le_mul_of_nonneg_left (sales_bound (y (p-3)) q) hp]
  · have g : 0 < p := by linarith
    have i : y (p-3) = 6 / p := by
      rw [y,if_pos (by linarith)]
      rw [show p-3+3=p by ring]
    rw [i] at hy ⊢
    have eq : p * (6/p) = 6 := by field_simp
    have ub : p ≤ 3 := by nlinarith [mul_nonneg hp hy]
    have bd := square_bound p (6/p) q (by linarith)
    rw [eq] at bd
    apply (mul_le_mul_left g).mp
    nlinarith

def referenceResponse (p q : ℝ) :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → profit u v ≤ profit p q

theorem witness :
    y 1 < 16/9 ∧ allowed 3 (8/3) ∧
    sales (y (3-3)) (8/3) = 16/9 ∧ profit 3 (8/3) = 8/3 ∧
    (∀ p q, allowed p q → profit p q ≤ profit 3 (8/3)) ∧
    ¬ allowed 4 (5/2) ∧ profit 4 (5/2) = 3 ∧ ¬ referenceResponse 3 (8/3) := by
  have a : profit 3 (8/3) = 8/3 := by norm_num [profit,sales,y]
  have b : profit 4 (5/2) = 3 := by norm_num [profit,sales,y]
  refine ⟨by norm_num [y],by norm_num [allowed,y],by norm_num [sales,y],a,?_,
    by norm_num [allowed,y],b,?_⟩
  · intro p q h
    rw [a]
    exact manuscript_bound p q h
  · intro r
    have t := r 4 (5/2) (by norm_num) (by norm_num)
    linarith
end
end Audit473
#print axioms Audit473.posY
#print axioms Audit473.decreasing
#print axioms Audit473.junction
#print axioms Audit473.curvature
#print axioms Audit473.expected_sales
#print axioms Audit473.witness
