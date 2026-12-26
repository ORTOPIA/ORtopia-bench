import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Tactic.Linarith
namespace Audit531
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
abbrev T := Set.Ici (0:ℝ)
abbrev Path := {w : T → ℝ // Continuous w}
def coord (t : ℝ) (w : Path) := w.val ⟨max t 0, show (0:ℝ) ≤ max t 0 from le_max_right t 0⟩
def past (s : ℝ) : MeasurableSpace Path :=
  ⨆ t : Set.Icc 0 s, MeasurableSpace.comap (coord t.val) inferInstance
def brownian (P : Measure Path) (m v : ℝ) :=
  0 ≤ v ∧ IsProbabilityMeasure P ∧ (∀ᵐ w ∂P, coord 0 w = 0) ∧
  ∀ s t : ℝ, 0 ≤ s → s < t → ∀ A : Set Path, MeasurableSet[past s] A →
    ∀ B : Set ℝ, MeasurableSet B →
    P (A ∩ {w | coord t w - coord s w ∈ B}) =
    P A * gaussianReal ((t-s)*m) (Real.toNNReal ((t-s)*v)) B
abbrev Control := ℝ → Path → ℝ
def adapted (u : Control) := ∀ t : ℝ, 0 ≤ t → Measurable[past t] (u t)
def cumulative (u : Control) := ∀ w : Path, ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 ≤ u s w ∧ u s w ≤ u t w
structure Partition where
  n : ℕ
  atTime : ℕ → ℝ
  zero : atTime 0 = 0
  mono : Monotone atTime
def sumAfter (r : ℝ) (u : Control) (w : Path) (b : Partition) :=
  ∑ i ∈ Finset.range b.n, ENNReal.ofReal
    (Real.exp (-r*b.atTime (i+1)) * (u (b.atTime (i+1)) w - u (b.atTime i) w))
-- Right endpoint lower sums over all partitions and finite horizons.
def amount (r : ℝ) (u : Control) (w : Path) :=
  ENNReal.ofReal (u 0 w) + ⨆ b : Partition, sumAfter r u w b
def policy (P : Measure Path) (r : ℝ) (u v : Control) :=
  adapted u ∧ adapted v ∧ cumulative u ∧ cumulative v ∧
  (∫⁻ w, amount r u w + amount r v w ∂P) < ⊤
def before (u : Control) (s : ℝ) (w : Path) := if s < 0 then 0 else u s w
def stock (X : ℝ → ℝ) (l : ℝ) (u v : Control) (w : Path) (t : ℝ) :=
  if t = 0 then X 0 - v 0 w else X t + before u (t-l) w - v t w + coord t w
def pipeline (X : ℝ → ℝ) (l : ℝ) (u v : Control) (w : Path) (t a : ℝ) :=
  let j := min a l
  if t = 0 then X j - v 0 w + (if l ≤ j then u 0 w else 0)
  else X (t+j) + before u (t+j-l) w - v t w + coord t w
def value (X h : ℝ → ℝ) (l r ku kv : ℝ) (u v : Control) (P : Measure Path) :=
  ∫ w, (∫ t in Ici (0:ℝ), Real.exp (-r*t) * h (stock X l u v w t)) +
    ku * (amount r u w).toReal + kv * (amount r v w).toReal ∂P
theorem actual (X : ℝ → ℝ) (l : ℝ) (hl : 0 < l) (u v : Control) (w : Path) (t : ℝ) :
    pipeline X l u v w t 0 = stock X l u v w t := by
  simp [pipeline, stock, min_eq_left hl.le, not_le_of_gt hl]
theorem origin (r a : ℝ) (w : Path) :
    amount r (fun _ _ => a) w = ENNReal.ofReal a := by
  simp [amount,sumAfter]
theorem arrives (X : ℝ → ℝ) (l : ℝ) (hl : 0 < l) (u v : Control) (w : Path) :
    stock X l u v w 0 = X 0 - v 0 w ∧
    stock X l u v w l = X l + u 0 w - v l w + coord l w ∧
    (∀ t, 0 < t → t < l → stock X l u v w t = X t - v t w + coord t w) := by
  refine ⟨by simp [stock],by simp [stock,hl.ne',before],?_⟩
  intro t ht he
  simp [stock, ht.ne', before, sub_neg.mpr he]
#print axioms actual
#print axioms origin
#print axioms arrives
end
end Audit531
