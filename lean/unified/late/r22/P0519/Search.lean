import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Search519
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- law: cylinder probabilities fix the entire IID law. No external conditional
-- expectation, average, or limsup operator.
abbrev Path := ℕ → ℝ
structure Input where
  τ : ℕ
  positive : 0 < τ
  F : Measure ℝ
  P : Measure Path
  one : IsProbabilityMeasure F
  prob : IsProbabilityMeasure P
  nn : ∀ᵐ z ∂F, 0 ≤ z
  finiteMean : Integrable id F
  iid : ∀ (s : Finset ℕ) (B : ℕ → Set ℝ), (∀ k, MeasurableSet (B k)) →
    P {w | ∀ k ∈ s, w k ∈ B k} = ∏ k in s, F (B k)
  h : ℝ
  p : ℝ
  positiveFees : 0 < h ∧ 0 < p

-- receipt, review, initial. Slot zero is current inventory. Later slots
-- denote committed receipts; only the first τ entries are visible.
abbrev Orders := Path → ℕ → ℝ
abbrev Rule := ℕ → Path → ℝ
def stock (q : Orders) (w : Path) : ℕ → ℝ
  | 0 => 0
  | k+1 => max (stock q w k - w k) 0 + q w (k+1)
def ending (q : Orders) (w : Path) (t : ℕ) := max (stock q w t - w t) 0
def lost (q : Orders) (w : Path) (t : ℕ) := max (w t - stock q w t) 0
def review (d : Input) (q : Orders) (w : Path) (t k : ℕ) :=
  if k = 0 then stock q w t else if k < d.τ then q w (t+k) else 0
def executes (d : Input) (q : Orders) (A : Rule) :=
  (∀ t, Measurable (A t)) ∧ ∀ w : Path, (∀ k, 0 ≤ w k) →
    (∀ t < d.τ, q w t = 0) ∧ ∀ t, q w (t+d.τ) = A t (review d q w t) ∧
      0 ≤ q w (t+d.τ)

def projectionPath (z x : Path) : ℕ → ℝ
  | 0 => max (z 0 - x 0) 0
  | k+1 => max (projectionPath z x k + z (k+1) - x (k+1)) 0
def projectionMean (d : Input) (z : Path) :=
  ∫ x, projectionPath z x (d.τ-1) ∂d.P
def target (d : Input) (u : ℝ) : Rule := fun _ z => max (u-projectionMean d z) 0
def conditional (d : Input) (q : Orders) :=
  ∀ t : ℕ, ∀ A : Set Path, MeasurableSet A →
    (∫ w in (fun w => review d q w t) ⁻¹' A,
      ending q w (t+(d.τ-1)) ∂d.P) =
    ∫ w in (fun w => review d q w t) ⁻¹' A,
      projectionMean d (review d q w t) ∂d.P

theorem forecast (d : Input) (q : Orders) (t : ℕ) (w : Path) (k : ℕ) (hk : k < d.τ) :
    projectionPath (review d q w t) (fun i => w (t+i)) k = ending q w (t+k) := by
  induction k with
  | zero => simp [projectionPath,review,ending]
  | succ k ih =>
    rw [projectionPath,ih (by omega)]
    simp only [review,Nat.succ_ne_zero,if_false,hk,if_true,Nat.add_succ]
    unfold ending
    rw [stock]

theorem arrivalForecast (d : Input) (q : Orders) (t : ℕ) (w : Path) :
    projectionPath (review d q w t) (fun i => w (t+i)) (d.τ-1) + q w (t+d.τ) =
      stock q w (t+d.τ) := by
  have h := d.positive
  rw [forecast _ _ _ _ _ (by omega)]
  have e : t+d.τ = (t+(d.τ-1))+1 := by omega
  conv_rhs => rw [e,stock]
  unfold ending
  rw [← e]

-- Cost rate with an extended nonnegative integral also covers +∞.
def fee (d : Input) (q : Orders) (w : Path) (t : ℕ) :=
  d.h * ending q w t + d.p * lost q w t
def splitFee (d : Input) (q : Orders) (w : Path) (t : ℕ) :=
  d.h * (stock q w t - w t) + (d.h+d.p) * lost q w t

def rate (d : Input) (f : Path → ℕ → ℝ) :=
  limsup (fun n : ℕ => ∫⁻ w, ENNReal.ofReal
    ((∑ i in Finset.range (n+1), f w (d.τ+i)) / ((n:ℝ)+1)) ∂d.P) atTop

theorem sameRate (d : Input) (q : Orders) :
    rate d (fee d q) = rate d (splitFee d q) := by
  have h : fee d q = splitFee d q := by
    funext w t
    unfold fee splitFee ending lost
    rcases le_total (stock q w t) (w t) with he|he
    · rw [max_eq_right (sub_nonpos.mpr he),max_eq_left (sub_nonneg.mpr he)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr he),max_eq_right (sub_nonpos.mpr he)]
      ring
  rw [h]
#print axioms forecast
#print axioms arrivalForecast
#print axioms sameRate
end Search519
end
