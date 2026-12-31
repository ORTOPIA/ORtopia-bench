"""Certify two-band renewal costs, including the zero-drift branch.

The split formula is compared to the ratio of cycle costs and times only
on feasible plans. The strict ordering of the endpoints and a positive
variance are proved at each use. No symbols from the candidate are spliced.
"""

IMPORTS = ("Mathlib.Analysis.SpecialFunctions.Exp", "Mathlib.Tactic.Linarith",
           "Mathlib.Tactic.Ring", "Mathlib.Tactic.FieldSimp", "Mathlib.Tactic.Positivity")


def applicable(reference, compiled):
    score = compiled.get("value", "")
    return ("Real.exp" in reference and "if " in reference and "Real.exp" in score
            and "if " in score and "/" in score)


def source(reference, compiled):
    return _SOURCE


_SOURCE = """set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
namespace WindowCost

private theorem expChord (k q b s : ℝ) (hk : k ≠ 0) (hq : 0 < q)
    (hb : q ≤ b) (hs : b < s) :
    (s-b) * (Real.exp (k*q)-1) - q * (Real.exp (k*s) - Real.exp (k*b)) < 0 := by
  have hgap := sub_pos.mpr hs
  have lo : Real.exp (k*q) - 1 < q * (k * Real.exp (k*q)) := by
    have i := mul_lt_mul_of_pos_right
      (Real.add_one_lt_exp (neg_ne_zero.mpr (mul_ne_zero hk hq.ne'))) (Real.exp_pos (k*q))
    rw [← Real.exp_add, show -(k*q)+k*q=0 by ring, Real.exp_zero] at i
    linarith only [i]
  have hi : (s-b) * (k * Real.exp (k*b)) < Real.exp (k*s) - Real.exp (k*b) := by
    have i := mul_lt_mul_of_pos_right
      (Real.add_one_lt_exp (mul_ne_zero hk hgap.ne')) (Real.exp_pos (k*b))
    rw [← Real.exp_add, show k*(s-b)+k*b = k*s by ring] at i
    linarith only [i]
  have mid : k * Real.exp (k*q) ≤ k * Real.exp (k*b) := by
    rcases le_total 0 k with h|h
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb h)) h
    · exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb h)) h
  apply sub_neg.mpr
  calc
    _ < (s-b) * (q * (k * Real.exp (k*q))) := mul_lt_mul_of_pos_left lo hgap
    _ ≤ (s-b) * (q * (k * Real.exp (k*b))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mid hq.le) hgap.le
    _ = q * ((s-b) * (k * Real.exp (k*b))) := by ring
    _ < _ := mul_lt_mul_of_pos_left hi hq

private theorem expRatio (k q b s : ℝ) (hk : k ≠ 0) (hq : 0 < q)
    (hb : q ≤ b) (hs : b < s) :
    (1-(1-Real.exp (k*b))/(1-Real.exp (k*s)) ≠ 0) ∧
    (Real.exp (k*s)-Real.exp (k*b) ≠ 0) ∧
    (1-Real.exp (k*q))/(1-Real.exp (k*s)) /
       (1-(1-Real.exp (k*b))/(1-Real.exp (k*s))) =
      (Real.exp (k*q)-1)/(Real.exp (k*s)-Real.exp (k*b)) := by
  have cs : 1-Real.exp (k*s) ≠ 0 := by
    have h : k*s ≠ 0 := mul_ne_zero hk (lt_of_le_of_lt (hq.le.trans hb) hs).ne'
    exact sub_ne_zero.mpr (fun e => h (Real.exp_injective (e.symm.trans Real.exp_zero.symm)))
  have d : Real.exp (k*s) - Real.exp (k*b) ≠ 0 :=
    sub_ne_zero.mpr (fun e => hs.ne' (mul_left_cancel₀ hk (Real.exp_injective e)))
  have c : 1 - (1-Real.exp (k*b))/(1-Real.exp (k*s)) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have t := (div_eq_iff cs).mp h.symm
    apply d
    linarith only [t]
  refine ⟨c, d, ?_⟩
  apply (div_eq_div_iff c d).mpr
  field_simp [cs]
  <;> ring

private theorem zeroRate (q b s v h f g u w : ℝ)
    (hq : 0 < q) (hb : q ≤ b) (hs : b < s) (hv : 0 < v) :
    h * ((3*s^2-3*s*(s-b)+(s-b)^2) - q^2) / (3 * (2*s-(s-b)-q)) +
    (f/q + u) * v / (2*s-(s-b)-q) +
    (g/(s-b) + w) * v / (2*s-(s-b)-q) =
    (h * (q*(s*s-q*q)/(3*v) + q/s/(1-b/s)*(b*(s*s-b*b)/(3*v))) +
    q/s/(1-b/s) * (g+w*(s-b)) + (f+u*q)) /
    (q*(s-q)/v + q/s/(1-b/s)*(b*(s-b)/v)) := by
  have sq : 0 < s := hq.trans_le (hb.trans hs.le)
  have gap := sub_pos.mpr hs
  have denom : 0 < 2*s-(s-b)-q := by linarith
  have t : 0 < 1-b/s := sub_pos.mpr ((div_lt_iff sq).mpr (by simpa using hs))
  have id : q/s/(1-b/s) = q/(s-b) := by
    apply (div_eq_div_iff t.ne' gap.ne').mpr
    field_simp [sq.ne'] <;> ring
  rw [id]
  have e : q*(s-q)/v + q/(s-b)*(b*(s-b)/v) = q*(2*s-(s-b)-q)/v := by
    field_simp [hv.ne',gap.ne'] <;> ring
  rw [e]
  field_simp [denom.ne',gap.ne',hv.ne',hq.ne'] <;> ring

private theorem weightedCycle (q b s v h f g u w m A B a c : ℝ)
    (hm : m ≠ 0) (hc : c ≠ 0) (hD : (s-b)*a - q*c ≠ 0)
    (r : A / (1-B) = a/c) (hz : 1-B ≠ 0) :
    h * (((s^2 - b^2)*a - q^2*c)/(2*((s-b)*a-q*c)) - v/(2*m)) +
    ((g + w*(s-b))*a + (f + u*q)*c)*m/((s-b)*a-q*c) =
    (h * ((((s*s/(2*m) - v*s/(2*(m*m)))*A - q*q/(2*m)) + v*q/(2*(m*m))) +
      A/(1-B)*(((s*s/(2*m) - v*s/(2*(m*m)))*B - b*b/(2*m)) + v*b/(2*(m*m)))) +
      A/(1-B)*(g+w*(s-b)) + (f+u*q)) /
      ((s*A-q)/m + A/(1-B)*((s*B-b)/m)) := by
  rw [r]
  have hA := (div_eq_iff hz).mp r
  have length : (s*A-q)/m + a/c*((s*B-b)/m) = ((s-b)*a-q*c)/(c*m) := by
    rw [hA]
    field_simp [hm, hc] <;> ring
  rw [length]
  have area :
      (((s*s/(2*m) - v*s/(2*(m*m)))*A - q*q/(2*m)) + v*q/(2*(m*m))) +
      a/c*(((s*s/(2*m) - v*s/(2*(m*m)))*B - b*b/(2*m)) + v*b/(2*(m*m))) =
      ((s^2-b^2)*a-q^2*c)/(2*c*m) - v/(2*m)*(((s-b)*a-q*c)/(c*m)) := by
    rw [hA]
    field_simp [hm, hc] <;> ring
  rw [area]
  apply (eq_div_iff (div_ne_zero hD (mul_ne_zero hc hm))).mpr
  field_simp [hm, hc, hD] <;> ring

private theorem averageCost (q b s v h f g u w m : ℝ)
    (hq : q > 0) (hb : q ≤ b) (hs : b < s) (hv : v > 0) :
    (if m = 0 then
      h * ((3*s^2-3*s*(s-b)+(s-b)^2) - q^2) / (3 * (2*s-(s-b)-q)) +
      (f/q + u) * v / (2*s-(s-b)-q) + (g/(s-b) + w) * v / (2*s-(s-b)-q)
    else
      let k := -(2*m/v)
      let a := Real.exp (k*q)-1
      let c := Real.exp (k*s)-Real.exp (k*b)
      h * (((s^2 - b^2)*a - q^2*c)/(2*((s-b)*a-q*c)) - v/(2*m)) +
        ((g + w*(s-b))*a + (f + u*q)*c)*m/((s-b)*a-q*c)) =
    (let k := 2*m/v
     let A := if m = 0 then q/s else (1-Real.exp (0-k*q))/(1-Real.exp (0-k*s))
     let B := if m = 0 then b/s else (1-Real.exp (0-k*b))/(1-Real.exp (0-k*s))
     let T := fun (y p : ℝ) => if m = 0 then y*(s-y)/v else (s*p-y)/m
     let F := fun (y p : ℝ) => if m = 0 then y*(s*s-y*y)/(3*v)
       else ((s*s/(2*m) - v*s/(2*(m*m)))*p - y*y/(2*m)) + v*y/(2*(m*m))
     let r := A/(1-B)
     (h * (F q A + r * F b B) + r*(g+w*(s-b)) + (f+u*q)) / (T q A + r*T b B)) := by
  by_cases hm : m = 0
  · simp only [if_pos hm]
    exact zeroRate q b s v h f g u w hq hb hs hv
  · simp only [if_neg hm, zero_sub, ← neg_mul]
    let k : ℝ := -(2*m/v)
    have kn : k ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero hm) hv.ne')
    obtain ⟨n, c, id⟩ := expRatio k q b s kn hq hb hs
    exact weightedCycle q b s v h f g u w m _ _ _ _ hm c
      (expChord k q b s kn hq hb hs).ne id n

end WindowCost

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 600000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, hx, rfl, ?_⟩
      dsimp only [gold, submitted, WholeReference.model] at hd hx ⊢
      first
      | apply WindowCost.averageCost
      | symm; apply WindowCost.averageCost
      all_goals first | ortopia_from hx | ortopia_from hd
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
