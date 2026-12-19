import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  customers : Nat
  vehicles : Nat
  scores : Nat
abbrev I (p : Parameter) := Fin p.customers
abbrev D (p : Parameter) := Fin p.vehicles
abbrev T (p : Parameter) := Fin p.scores
abbrev CustomerPair (p : Parameter) := {q : I p × I p // q.1 ≠ q.2}
abbrev Arc (p : Parameter) := Sum (I p) (Sum (CustomerPair p) (I p × D p))
abbrev Node (p : Parameter) := Option (Sum (I p) (D p))
private def origin {p : Parameter} : Arc p → Node p
  | .inl _ => none
  | .inr (.inl a) => some (.inl a.val.1)
  | .inr (.inr a) => some (.inl a.1)
private def dest {p : Parameter} : Arc p → Node p
  | .inl j => some (.inl j)
  | .inr (.inl a) => some (.inl a.val.2)
  | .inr (.inr a) => some (.inr a.2)
structure Input (p : Parameter) where
  demand : I p → ℝ
  capacity : ℝ
  threshold : ℝ
  scale : ℝ
  coefficient : T p → Arc p → ℝ
  intercept : T p → ℝ
structure Plan (p : Parameter) where
  selected : Arc p → Bool
  belongs : D p → Arc p → Bool
  risk : D p → ℝ
  score : D p → T p → ℝ
  excess : D p → T p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def count {p : Parameter} (f : Arc p → Bool) (criterion : Arc p → Prop) : ℝ := by
  classical
  exact ∑ a, if criterion a then bit (f a) else 0
private def outgoing {p : Parameter} (f : Arc p → Bool) (i : Node p) := count f (fun a => origin a = i)
private def incoming {p : Parameter} (f : Arc p → Bool) (i : Node p) := count f (fun a => dest a = i)
private def inside {p : Parameter} (set : Finset (I p)) : Node p → Prop
  | some (.inl i) => i ∈ set
  | _ => False

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.customers ∧ 0 < p.vehicles ∧ 0 < p.scores ∧ 0 < d.capacity ∧ 0 ≤ d.scale
  feasible := fun d x =>
    (∀ i : I p, outgoing x.selected (some (.inl i)) = 1 ∧ incoming x.selected (some (.inl i)) = 1) ∧
    outgoing x.selected none = (∑ l : D p, incoming x.selected (some (.inr l))) ∧
    (∀ l : D p, incoming x.selected (some (.inr l)) ≤ 1 ∧
      outgoing (x.belongs l) none = incoming x.selected (some (.inr l)) ∧
      incoming (x.belongs l) (some (.inr l)) = incoming x.selected (some (.inr l))) ∧
    (∀ l (i : I p), incoming (x.belongs l) (some (.inl i)) = outgoing (x.belongs l) (some (.inl i))) ∧
    (∀ l a, bit (x.belongs l a) ≤ bit (x.selected a)) ∧
    -- For an integer count, count ≥ ceil(real bound) iff count ≥ real bound.
    (∀ set : Finset (I p), 2 ≤ set.card → (∑ i ∈ set, d.demand i) / d.capacity ≤
      count x.selected (fun a => inside set (origin a) ∧ ¬ inside set (dest a))) ∧
    (∀ l k : D p, k.val = l.val + 1 →
      (∑ a, bit (x.belongs k a)) ≤ (∑ a, bit (x.belongs l a))) ∧
    (∀ l t, x.score l t = (∑ a, d.coefficient t a * bit (x.belongs l a)) + d.intercept t - d.threshold ∧
      x.excess l t = max (x.score l t) 0 ∧ 0 ≤ x.excess l t) ∧
    (∀ l, d.scale / ((p.scores : ℝ)+1) * (∑ t, x.excess l t) ≤ x.risk l)
  observe := fun _ x => x
  value := fun _ x => ∑ l, x.risk l
  sense := .min
end
end WholeReference
