import ModelJudge
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  resources : Nat
  classes : Nat
  lastIndex : Nat
  capacity : Fin resources → Nat
  -- true selects the normalized primal, false the separate affine dual.
  primal : Bool
abbrev I (p : Parameter) := Fin p.resources
abbrev J (p : Parameter) := Fin p.classes
abbrev T (p : Parameter) := Fin (p.lastIndex+1)
abbrev State (p : Parameter) := (i : I p) → Fin (p.capacity i+1)
abbrev Action (p : Parameter) := J p → Bool
structure Input (p : Parameter) where
  use : I p → J p → Int
  fare : J p → ℝ
  chance : T p → J p → ℝ
structure Allocation (p : Parameter) where
  mass : T p → State p → Action p → ℝ
structure Valuation (p : Parameter) where
  offset : T p → ℝ
  bid : T p → I p → ℝ
abbrev Plan (p : Parameter) := Sum (Allocation p) (Valuation p)
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def column {p : Parameter} (d : Input p) (t : T p) (s : State p) (a : Action p) : Prop :=
  (t.val = 0 → ∀ i, (s i).val = p.capacity i) ∧
  ∀ i j, (if a j then d.use i j else 0) ≤ ((s i).val : Int)
private def revenue {p : Parameter} (d : Input p) (t : T p) (a : Action p) :=
  ∑ j, d.chance t j*d.fare j*bit (a j)
private def carry {p : Parameter} (d : Input p) (t : T p) (s : State p) (a : Action p) (i : I p) : ℝ :=
  ((s i).val : ℝ) - ∑ j, d.chance t j*(d.use i j : ℝ)*bit (a j)
private def current {p : Parameter} (x : Allocation p) (t : T p) (i : I p) :=
  ∑ s : State p, ∑ a : Action p, ((s i).val : ℝ) * x.mass t s a
private def primalFeasible {p : Parameter} (d : Input p) (x : Allocation p) : Prop :=
  (∀ t s a, 0 ≤ x.mass t s a ∧ (¬column d t s a → x.mass t s a = 0)) ∧
  (∀ t, (∑ s, ∑ a, x.mass t s a) = 1) ∧ (∀ i, current x 0 i = (p.capacity i : ℝ)) ∧
  ∀ t u : T p, t.val+1 = u.val → ∀ i, current x u i =
    ∑ s, ∑ a, carry d t s a i*x.mass t s a
private def dualFeasible {p : Parameter} (d : Input p) (z : Valuation p) : Prop :=
  ∀ t s a, column d t s a →
    revenue d t a ≤ z.offset t + (∑ i, z.bid t i * ((s i).val : ℝ)) -
      (∑ u : T p, if t.val+1 = u.val then z.offset u + (∑ i, z.bid u i*carry d t s a i) else 0)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.resources ∧ 0 < p.classes ∧ (∀ i, 0 < p.capacity i) ∧
    (∀ j, 0 < d.fare j) ∧ (∀ t, (∀ j, 0 ≤ d.chance t j) ∧ (∑ j, d.chance t j) ≤ 1)
  feasible := fun d x => match x with
    | Sum.inl allocation => p.primal = true ∧ primalFeasible d allocation
    | Sum.inr valuation => p.primal = false ∧ dualFeasible d valuation
  observe := fun _ x => x
  value := fun d x => match x with
    | Sum.inl allocation => ∑ t, ∑ s, ∑ a, revenue d t a * allocation.mass t s a
    | Sum.inr valuation => valuation.offset 0 + ∑ i, valuation.bid 0 i * (p.capacity i : ℝ)
  sense := if p.primal then .max else .min
end
end WholeReference
