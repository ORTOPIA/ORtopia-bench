import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Search467
variable {d : ℕ}
abbrev Vec (d : ℕ) := Fin d → ℝ
def shares (u : Vec d) := (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1
def queue (x u : Vec d) (i : Fin d) := max 0 (∑ j, x j) * u i
def drift (l m g x u : Vec d) (i : Fin d) :=
  l i - m i * (x i - queue x u i) - g i * queue x u i
def cost (c r : ℝ) (x u : Vec d) :=
  c * (∑ i, (queue x u i)^2) ^ (r/2)
def fair (d : ℕ) : Vec d := fun _ => 1/(d:ℝ)
def clean (x u : Vec d) := if (∑ i, x i) ≤ 0 then fair d else u

theorem fair_ok (hd : 0 < d) : shares (fair d) := by
  have hh : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _),?_⟩
  simp [fair,hh]

-- Replace any shares on idle states by the same deterministic action.
theorem idle (x u l m g : Vec d) (c r : ℝ) (hd : 0 < d) (hu : shares u) :
    shares (clean x u) ∧ drift l m g x (clean x u) = drift l m g x u ∧
      cost c r x (clean x u) = cost c r x u := by
  unfold clean
  split
  · rename_i h
    simp [fair_ok hd,cost,queue,max_eq_left h]
    funext i
    simp [drift,queue,max_eq_left h]
  · simp [hu]

-- For equal service and abandonment rates, the drift ignores all shares.
theorem neutral (l m x u v : Vec d) : drift l m m x u = drift l m m x v := by
  funext i
  unfold drift
  ring

theorem minimum (hd : 0 < d) (x u : Vec d) (hu : shares u) (c r : ℝ)
    (hc : 0 < c) (hr : 1 ≤ r) : cost c r x (fair d) ≤ cost c r x u := by
  let z := max 0 (∑ j, x j)
  let w := z * (1 / (d:ℝ))
  have hsum : ∑ i, queue x u i = z := by
    simp [queue, ← Finset.mul_sum, hu.2,z]
  have hf : ∑ i, queue x (fair d) i = z := by
    simp [queue, ← Finset.mul_sum, (fair_ok hd).2, z]
  have hq : ∀ i, (queue x (fair d) i)^2 =
      2*w*(queue x (fair d) i) - w^2 := by
    intro i
    change w^2 = 2*w*w-w^2
    ring
  have hb : ∑ i, (2*w*queue x u i-w^2) ≤ ∑ i, (queue x u i)^2 :=
    Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (queue x u i-w)])
  have h : ∑ i, (queue x (fair d) i)^2 ≤ ∑ i, (queue x u i)^2 := by
    simp only [hq, Finset.sum_sub_distrib, ← Finset.mul_sum, hf]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum] at hb
    exact hb
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) h (by linarith)) hc.le

-- Pathwise bound extends to every horizon without requiring joint measurability.
theorem horizon {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (hd : 0 < d) (x u : Ω → ℝ → Vec d) (hu : ∀ w t, shares (u w t))
    (c r : ℝ) (hc : 0 < c) (hr : 1 ≤ r) (T : ℝ) :
    (∫⁻ w, ∫⁻ t in Set.Icc 0 T, ENNReal.ofReal (cost c r (x w t) (fair d)) ∂volume ∂P) ≤
      (∫⁻ w, ∫⁻ t in Set.Icc 0 T, ENNReal.ofReal (cost c r (x w t) (u w t)) ∂volume ∂P) :=
  lintegral_mono fun w => lintegral_mono fun t =>
    ENNReal.ofReal_le_ofReal (minimum hd _ _ (hu w t) c r hc hr)

#print axioms fair_ok
#print axioms idle
#print axioms neutral
#print axioms minimum
#print axioms horizon
end Search467
