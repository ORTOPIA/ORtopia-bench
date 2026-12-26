import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace Search496
-- P branch only. Interior posterior a after a sale.
-- salesCDF on [a,1), then both CDFs jump or converge to one.
def fs (a z : ℝ) := 1 - a*(1-z)/((1-a)*z)
def fn (a z : ℝ) := 1 - a/z
def stage (z q cdf left : ℝ) :=
  if z ≤ 1 then z*(q+(1-q)*(1-cdf+(cdf-left)/2)) else 0
def payoff (a z : ℝ) : ℝ × ℝ :=
  if z < a then (stage z 0 0 0, stage z a 0 0)
  else if z < 1 then (stage z 0 (fn a z) (fn a z), stage z a (fs a z) (fs a z))
  else (stage z 0 1 (1-a),stage z a 1 1)

theorem inside (a z : ℝ) (ha : 0 < a) (hb : a < 1) (hl : a ≤ z) (hu : z < 1) :
    payoff a z = (a,a) := by
  have hz : z ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hl)
  have hd : 1-a ≠ 0 := ne_of_gt (sub_pos.mpr hb)
  simp only [payoff, if_neg (not_lt.mpr hl), if_pos hu, stage, if_pos hu.le, fn, fs]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

-- tieOne and all deviations, including z negative or above willingness to pay.
theorem second (a z : ℝ) (ha : 0 < a) (hb : a < 1) :
    (payoff a z).1 ≤ a ∧ (payoff a z).2 ≤ a ∧ payoff a 1 = (a/2,a) := by
  have h1 : payoff a 1 = (a/2,a) := by
    simp [payoff, stage, not_lt.mpr hb.le]
    <;> ring
  by_cases h : z < a
  · have hz := lt_trans h hb
    refine ⟨?_,?_, h1⟩
    · simp [payoff,stage,h,hz.le,h.le]
    · simp [payoff,stage,h,hz.le] <;> nlinarith
  by_cases t : z < 1
  · rw [inside a z ha hb (le_of_not_gt h) t]
    exact ⟨le_rfl, le_rfl, h1⟩
  by_cases e : z = 1
  · rw [e, h1]
    exact ⟨by dsimp; linarith, le_rfl, rfl⟩
  have u : ¬ z ≤ 1 := not_le.mpr (lt_of_le_of_ne (le_of_not_gt t) (Ne.symm e))
  exact ⟨by simp [payoff,h,t,stage,u,ha.le], by simp [payoff,h,t,stage,u,ha.le], h1⟩

-- pool, prior, cut and raise: posterior a/2 below the pooled price, a elsewhere.
-- At a tie the constrained seller earns a on success and a on failure.
-- The unconstrained seller earns 2a on success and a on failure.
def posterior (a p : ℝ) := if p < a then a/2 else a
def first (a p : ℝ) : ℝ × ℝ :=
  if p < a then (p, p + posterior a p) else if p = a then
    ((a+a)/2, (a+a+a)/2) else (a,a)
theorem all_prices (a p : ℝ) (h : 0 < a) (h' : a < 1) :
    0 < posterior a p ∧ posterior a p < 1 ∧
    (first a p).1 ≤ a ∧ (first a p).2 ≤ 3*a/2 ∧
    first a a = (a,3*a/2) ∧
    a*(first a a).1 + (1-a)*(first a a).2 = a*(3-a)/2 := by
  have e : first a a = (a,3*a/2) := by
    simp only [first, lt_irrefl, if_false, if_true]
    apply Prod.ext <;> dsimp <;> ring
  refine ⟨?_,?_,?_,?_,e,?_⟩
  · unfold posterior
    split <;> linarith
  · unfold posterior
    split <;> linarith
  · unfold first
    split
    · dsimp
      linarith
    · split <;> dsimp <;> linarith
  · unfold first
    split
    · rename_i hp
      simp only [posterior, if_pos hp]
      linarith
    · split <;> dsimp <;> linarith
  · rw [e]
    dsimp
    ring

#print axioms inside
#print axioms second
#print axioms all_prices
end Search496
