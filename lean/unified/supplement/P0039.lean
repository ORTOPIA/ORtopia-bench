import Submission
import PlanGraph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option linter.unusedVariables false
set_option maxRecDepth 3600

namespace GLM39
noncomputable section
open scoped BigOperators
open WholeReference

/-- Per-zone normalization. Taking squares is reversible since both expressions
are nonnegative. The economic scale factors are kept outside the square roots. -/
theorem rootTerm (i b w m : ℝ) (hi : 0 < i) (hb : 0 < b) (hw : 0 < w) (hm : 0 < m) :
    (1 / Real.sqrt i) * Real.sqrt (b*w/m) =
    (b/m) * (1 / Real.sqrt (i*b/(m*w))) := by
  have left : 0 ≤ (1 / Real.sqrt i) * Real.sqrt (b*w/m) := by positivity
  have right : 0 ≤ (b/m) * (1 / Real.sqrt (i*b/(m*w))) := by positivity
  rw [← Real.sqrt_sq left, ← Real.sqrt_sq right]
  congr 1
  have hp : 0 ≤ b*w/m := by positivity
  have hq : 0 ≤ i*b/(m*w) := by positivity
  simp only [mul_pow, div_pow, Real.sq_sqrt hp, Real.sq_sqrt hi.le, Real.sq_sqrt hq, one_pow]
  field_simp
  ring

theorem revenueIdentity {m : ℕ} (a w b scale margin : ℝ)
    (hw : 0 < w) (hb : 0 < b) (hm : 0 < (m : ℝ)) :
    2*a*scale*margin*((∑ i : Fin m, 1 / Real.sqrt (↑(i.val+1) : ℝ)) *
      Real.sqrt (b*w/(m:ℝ))) =
    2*a*margin*(b/(m:ℝ))*(∑ i : Fin m, scale /
      Real.sqrt ((↑(i.val+1) : ℝ)*b/((m:ℝ)*w))) := by
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : 0 < (↑(i.val+1) : ℝ) := by positivity
  rw [rootTerm _ _ _ _ hi hb hw hm]
  ring

theorem feasibleIff (m : ℕ) (d : Data) (hd : (model m).accepts d) (x : Decision) :
    (model m).feasible d x ↔ (submitted m).feasible d x := by
  obtain ⟨hm,hD,_⟩ := hd
  constructor
  · rintro ⟨hc,hs,ha,hb⟩
    refine ⟨⟨hc,hs,ha⟩,hb,?_⟩
    intro a w b hab
    obtain ⟨_,hw,hb'⟩ := hab
    refine ⟨?_,revenueIdentity a w b d.demandScale d.margin hw hb' hm⟩
    intro q
    have ht : 0 < (↑(q.val+1) : ℝ)*b/((m:ℝ)*w) := by positivity
    exact ⟨ht,div_pos hD (Real.sqrt_pos.2 ht)⟩
  · rintro ⟨⟨hc,hs,ha⟩,hb,_⟩
    exact ⟨hc,hs,ha,hb⟩

theorem objectiveEq (m : ℕ) (d : Data) (x : Decision) :
    (model m).value d x = (submitted m).value d x := by
  by_cases hc : x.centers = 0
  · simp [model, profit, submitted, hc]
  · simp only [model, profit, submitted, if_neg hc, Nat.cast_add, Nat.cast_one]
    ring

theorem equivalent (m : ℕ) : PlanGraph.Equivalent (model m) (submitted m) := by
  refine PlanGraph.equivalentOfTransfers (a := model m) (b := submitted m) rfl ?_ ?_
  · intro d hd x hx
    exact ⟨x,(feasibleIff m d hd x).mp hx,rfl,(objectiveEq m d x).symm⟩
  · intro d hd x hx
    exact ⟨x,(feasibleIff m d hd x).mpr hx,rfl,objectiveEq m d x⟩

end
end GLM39

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := GLM39.equivalent
#print axioms verified
