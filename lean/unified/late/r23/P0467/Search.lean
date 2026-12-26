import Mathlib.MeasureTheory.Integral.Bochner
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

-- Start of r23 mathematical audit
namespace R23Queues
open Search467 Filter MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {d k : ℕ}
abbrev Rates (d k : ℕ) := Fin d → Fin k → ℝ
def mean (π : Vec k) (r : Rates d k) (i : Fin d) := ∑ z, π z*r i z
def load (π : Vec k) (a m : Rates d k) (i : Fin d) := mean π a i / mean π m i
def offset (π : Vec k) (a m da dm : Rates d k) (i : Fin d) :=
  mean π da i - load π a m i * mean π dm i
def residual (π : Vec k) (a m : Rates d k) (i : Fin d) (z : Fin k) :=
  a i z - load π a m i * m i z
def env (π : Vec k) (a m : Rates d k) (D : Fin k → Fin k → ℝ) (i j : Fin d) :=
  2 * ∑ l, ∑ z, residual π a m i z * residual π a m j l * π z * D z l
def noise (π : Vec k) (a m : Rates d k) (D : Fin k → Fin k → ℝ)
    (α : ℝ) (i j : Fin d) :=
  let diag := if i = j then (Real.sqrt (2*mean π a i))^2 else 0
  if 1 < α then diag else if α = 1 then diag + env π a m D i j else env π a m D i j

theorem centered (π : Vec k) (a m : Rates d k) (i : Fin d) (h : 0 < mean π m i) :
    ∑ z, π z * residual π a m i z = 0 := by
  have eq (z : Fin k) : π z*residual π a m i z =
      π z*a i z - load π a m i * (π z*m i z) := by unfold residual; ring
  simp only [eq,Finset.sum_sub_distrib,← Finset.mul_sum]
  change mean π a i - (mean π a i/mean π m i)*mean π m i = 0
  rw [div_mul_cancel₀ _ h.ne',sub_self]

theorem singleRegime (π : Vec 1) (a m : Rates d 1) (D : Fin 1 → Fin 1 → ℝ)
    (i j : Fin d) (hm : 0 < mean π m i) (hp : π 0 = 1)
    (ha : 0 ≤ mean π a i) (α : ℝ) :
    noise π a m D α i j = if 1 ≤ α ∧ i = j then 2*mean π a i else 0 := by
  have h := centered π a m i hm
  rw [Fin.sum_univ_one,hp,one_mul] at h
  have hx : env π a m D i j = 0 := by simp [env,h]
  have he := Real.sq_sqrt (show 0 ≤ 2*mean π a i by linarith)
  rcases lt_trichotomy α 1 with h₁|h₁|h₁
  · simp [noise, not_lt.mpr h₁.le, h₁.ne, hx, not_le.mpr h₁]
  · simp only [noise,he,h₁,hx]
    simp
  · simp only [noise,he]
    simp [h₁,h₁.le]

variable {Ω : Type} [MeasurableSpace Ω]
abbrev Proc (Ω : Type) (d : ℕ) := Ω → ℝ → Vec d
def acts (u : Proc Ω d) := ∀ w t, 0 ≤ t → shares (u w t)
def stateEquation (x l m g : Vec d) (W U X : Proc Ω d) (w : Ω) :=
  X w 0 = x ∧ ∀ t : ℝ, 0 ≤ t → ∀ i,
    X w t i = x i + (∫ v in Set.Icc 0 t, drift l m g (X w v) (U w v) i) + W w t i
def performance (P : Measure Ω) (X U : Proc Ω d) (c r : ℝ) :=
  limsup (fun T : ℝ =>
    (∫⁻ w, ∫⁻ t in Set.Icc 0 T, ENNReal.ofReal (cost c r (X w t) (U w t)) ∂volume ∂P)
      / ENNReal.ofReal T) atTop

-- This is a pathwise statement and does not add joint measurability of the shares.
theorem equal_rates (P : Measure Ω) (hd : 0 < d) (x l m : Vec d) (W U X : Proc Ω d)
    (hu : acts U) (c r : ℝ) (hc : 0 < c) (hr : 1 ≤ r) :
    (∀ w, stateEquation x l m m W U X w ↔
      stateEquation x l m m W (fun _ _ => fair d) X w) ∧
    performance P X (fun _ _ => fair d) c r ≤ performance P X U c r := by
  constructor
  · intro w
    have e : ∀ t, drift l m m (X w t) (U w t) = drift l m m (X w t) (fair d) :=
      fun t => neutral _ _ _ _ _
    simp only [stateEquation,e]
  · unfold performance
    refine limsup_le_limsup ?_
    filter_upwards with T
    rw [div_eq_mul_inv,div_eq_mul_inv]
    apply mul_le_mul_right'
    apply lintegral_mono
    intro w
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Set.Icc 0 T))] with t ht
    exact ENNReal.ofReal_le_ofReal (minimum hd _ _ (hu w t ht.1) c r hc hr)
#print axioms centered
#print axioms singleRegime
#print axioms equal_rates
end
end R23Queues
