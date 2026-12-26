import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Search524
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

-- primitives, clock. Joint cylinder test for disjoint intervals of each
-- unit-rate clock, also conditional on the exogenous demand path.
variable {Ω : Type} [MeasurableSpace Ω] {m r l : ℕ}
structure Network (Ω : Type) [MeasurableSpace Ω] (m r l : ℕ) where
  T : ℝ
  P : Measure Ω
  prob : IsProbabilityMeasure P
  a : Fin l → Fin m
  pool : Fin l → Fin r
  μ : Fin l → ℝ
  γ : Fin m → ℝ
  price : Fin r → ℝ
  penalty : Fin m → ℝ
  demand : Ω → Fin m → ℝ → ℝ
  N : Ω → Fin m → Fin 3 → ℝ → ℕ
def poisson (h : ℝ) (k : ℕ) := Real.exp (-h)*h^k/(Nat.factorial k : ℝ)
def clocks (d : Network Ω m r l) :=
  (∀ᵐ w ∂d.P, ∀ i j, d.N w i j 0 = 0) ∧
  ∀ (n : ℕ) (i : Fin n → Fin m) (j : Fin n → Fin 3) (s t : Fin n → ℝ)
    (k : Fin n → ℕ) (A : Set (Fin m → ℝ → ℝ)), MeasurableSet A →
    (∀ a, 0 ≤ s a ∧ s a < t a) →
    (∀ a b, a ≠ b → i a = i b → j a = j b → Disjoint (Ioc (s a) (t a)) (Ioc (s b) (t b))) →
      (d.P {w | d.demand w ∈ A ∧ ∀ a,
        d.N w (i a) (j a) (t a) - d.N w (i a) (j a) (s a) = k a}).toReal =
      (d.P {w | d.demand w ∈ A}).toReal * ∏ a, poisson (t a-s a) (k a)

abbrev Allocation (Ω : Type) (l : ℕ) := Ω → ℝ → Fin l → ℝ
abbrev Queue (Ω : Type) (m : ℕ) := Ω → ℝ → Fin m → ℝ
abbrev Staff (r : ℕ) := Fin r → ℝ
def arrivals (d : Network Ω m r l) (w : Ω) (t : ℝ) (i : Fin m) : ℝ :=
  d.N w i 0 (∫ u in Ioc 0 t, d.demand w i u)
def service (d : Network Ω m r l) (X : Allocation Ω l) (w : Ω) (t : ℝ) (i : Fin m) : ℝ :=
  d.N w i 1 (∫ u in Ioc 0 t, ∑ j, if d.a j = i then d.μ j * X w u j else 0)
def leave (d : Network Ω m r l) (Q : Queue Ω m) (w : Ω) (t : ℝ) (i : Fin m) : ℝ :=
  d.N w i 2 (∫ u in Ioc 0 t, d.γ i * Q w u i)
def obs (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m) (t : ℝ) :=
  MeasurableSpace.generateFrom {A : Set Ω | ∃ u ∈ Icc 0 t, ∃ i : Fin m,
    ∃ B : Set (ℝ × ℝ × ℝ × ℝ), MeasurableSet B ∧
    A = {w | (d.demand w i u,arrivals d w u i, service d X w u i,leave d Q w u i) ∈ B}}

-- Separate all constraints on the policy from the sole staff-dependent row.
def runs (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m) :=
  (∀ t ∈ Icc 0 d.T, Measurable[obs d X Q t] (fun w => X w t)) ∧
  (∀ᵐ w ∂d.P, ∀ t ∈ Icc 0 d.T, (∀ j, 0 ≤ X w t j) ∧
    ∀ i, 0 ≤ Q w t i ∧ Q w t i =
      arrivals d w t i - service d X w t i - leave d Q w t i -
      (∑ j, if d.a j = i then X w t j else 0))
def viable (d : Network Ω m r l) (b : Staff r) (X : Allocation Ω l) (Q : Queue Ω m) :=
  runs d X Q ∧ (∀ k, 0 ≤ b k) ∧
  (∀ᵐ w ∂d.P, ∀ t ∈ Icc 0 d.T, ∀ k, (∑ j, if d.pool j = k then X w t j else 0) ≤ b k)
def cost (d : Network Ω m r l) (b : Staff r) (Q : Queue Ω m) :=
  (∑ k, d.price k * b k) + ∑ i, d.penalty i * (∫ w, leave d Q w d.T i ∂d.P)
def extra (b : Staff r) (k : Fin r) (x : ℝ) : Staff r :=
  fun i => b i + if i = k then x else 0

-- Extra staffing may sit idle; no event clock or information changes.
theorem slack (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m)
    (b : Staff r) (k : Fin r) (x : ℝ) (hx : 0 ≤ x) (hv : viable d b X Q) :
    viable d (extra b k x) X Q ∧
    cost d (extra b k x) Q = cost d b Q + d.price k*x := by
  have hb (i : Fin r) : b i ≤ extra b k x i := by
    by_cases hi : i = k <;> simp [extra,hi,hx]
  constructor
  · refine ⟨hv.1,fun i => (hv.2.1 i).trans (hb i),?_⟩
    exact hv.2.2.mono fun w hw t ht i => (hw t ht i).trans (hb i)
  · simp [cost,extra,mul_add,Finset.sum_add_distrib,mul_ite]
    <;> ring

theorem cheaper (d : Network Ω m r l) (X : Allocation Ω l) (Q : Queue Ω m)
    (b : Staff r) (k : Fin r) (hk : d.price k < 0) (hv : viable d b X Q) :
    ∃ b', viable d b' X Q ∧ cost d b' Q < cost d b Q := by
  obtain ⟨a,c⟩ := slack d X Q b k 1 zero_le_one hv
  exact ⟨_,a,by rw [c,mul_one]; linarith⟩
#print axioms slack
#print axioms cheaper
end Search524
end
