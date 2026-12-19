import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

open MeasureTheory
structure Parameter where
  types : Nat
abbrev I (p : Parameter) := Fin p.types
abbrev Count (p : Parameter) := I p → Nat
abbrev Action (p : Parameter) := I p → I p → Nat
abbrev Event (p : Parameter) := ℝ × (I p × Bool)
abbrev Step (p : Parameter) := Event p × Action p
abbrev Path (p : Parameter) := Nat → Step p
structure Input (p : Parameter) where
  arrival : I p → ℝ
  departure : I p → ℝ
  reward : I p → I p → ℝ
structure Plan (p : Parameter) where
  -- Histories end just before the current action. A probability mass function
  -- allows fresh private randomization without providing the next event.
  probability : (n : Nat) → (Fin n → Step p) → Event p → Action p → ℝ
structure Run (p : Parameter) where
  policy : Plan p
  law : Measure (Path p)
abbrev Value (_ : Parameter) := ℝ
private def consumed {p : Parameter} (a : Action p) (i : I p) :=
  2*a i i + (∑ j : I p, if j < i then a j i else 0) + ∑ j : I p, if i < j then a i j else 0
private def admissible {p : Parameter} (v : Count p) (a : Action p) :=
  (∀ i, consumed a i ≤ v i) ∧ (∀ i j, j < i → a i j = 0)
private def remaining {p : Parameter} (v : Count p) (a : Action p) : Count p :=
  fun i => v i - consumed a i
private def changed {p : Parameter} (v : Count p) (tag : I p × Bool) : Count p :=
  fun i => if tag.1 = i then (if tag.2 then v i+1 else v i-1) else v i
private def after {p : Parameter} (ω : Path p) : Nat → Count p
  | 0 => fun _ => 0
  | n+1 => remaining (changed (after ω n) (ω n).1.2) (ω n).2
private def before {p : Parameter} (ω : Path p) (n : Nat) :=
  changed (after ω n) (ω n).1.2
private def history {p : Parameter} (ω : Path p) (n : Nat) : Fin n → Step p := fun i => ω i.val
private def epoch {p : Parameter} (ω : Path p) (n : Nat) :=
  ∑ r ∈ Finset.range (n+1), (ω r).1.1
private def rate {p : Parameter} (d : Input p) (v : Count p) (tag : I p × Bool) :=
  if tag.2 then d.arrival tag.1 else d.departure tag.1*(v tag.1 : ℝ)
private def totalRate {p : Parameter} (d : Input p) (v : Count p) :=
  ∑ i, (d.arrival i+d.departure i*(v i : ℝ))
private def gain {p : Parameter} (d : Input p) (a : Action p) :=
  ∑ i : I p, ∑ j : I p, if i ≤ j then d.reward i j*(a i j : ℝ) else 0
private def rules {p : Parameter} (d : Input p) (r : Run p) : Prop :=
  IsProbabilityMeasure r.law ∧
  (∀ n a, Measurable (fun h : (Fin n → Step p) × Event p => r.policy.probability n h.1 h.2 a)) ∧
  (∀ n ω, let mass := r.policy.probability n (history ω n) (ω n).1
    (∀ a, 0 ≤ mass a ∧ (0 < mass a → admissible (before ω n) a)) ∧ Summable mass ∧ (∑' a, mass a) = 1) ∧
  (∀ᵐ ω ∂r.law, (∀ n, 0 < (ω n).1.1 ∧ admissible (before ω n) (ω n).2) ∧
     ∀ t : ℝ, ∃ n, t < epoch ω n) ∧
  -- For every history cylinder: exponential holding time and competing event
  -- probabilities. This specifies their joint conditional law, including departures at zero count.
  (∀ n (H : Set (Fin n → Step p)), MeasurableSet H → ∀ z : ℝ, 0 ≤ z → ∀ tag : I p × Bool,
    (r.law {ω | history ω n ∈ H ∧ z < (ω n).1.1 ∧ (ω n).1.2 = tag}).toReal =
    ∫ ω in {ω | history ω n ∈ H}, Real.exp (-(totalRate d (after ω n))*z) *
      rate d (after ω n) tag / totalRate d (after ω n) ∂r.law) ∧
  -- The action kernel is conditioned on the complete observed history plus this event.
  (∀ n (H : Set ((Fin n → Step p) × Event p)), MeasurableSet H → ∀ a : Action p,
    (r.law {ω | (history ω n,(ω n).1) ∈ H ∧ (ω n).2 = a}).toReal =
    ∫ ω in {ω | (history ω n,(ω n).1) ∈ H}, r.policy.probability n (history ω n) (ω n).1 a ∂r.law)
private def average {p : Parameter} (d : Input p) (r : Run p) (t : ℝ) : ℝ :=
  (∫ ω, ∑' n : Nat, if 0 < epoch ω n ∧ epoch ω n ≤ t then gain d (ω n).2 else 0 ∂r.law)/t

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Run p
  accepts := fun d => 0 < p.types ∧ (∀ i, 0 < d.arrival i ∧ 0 < d.departure i) ∧
    (∀ i j, d.reward i j = d.reward j i)
  feasible := rules
  observe := fun _ r => r.policy
  value := fun d r => sSup {v : ℝ | ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ,
    ∀ t : ℝ, t₀ ≤ t → v-ε ≤ average d r t}
  sense := .max
end
end WholeReference
