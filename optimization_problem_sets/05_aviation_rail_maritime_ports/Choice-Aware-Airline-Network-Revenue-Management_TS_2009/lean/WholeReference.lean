import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  legs : Nat
  products : Nat
  extraPeriods : Nat
abbrev Leg (p : Parameter) := Fin p.legs
abbrev Product (p : Parameter) := Fin p.products
abbrev Period (p : Parameter) := Fin (p.extraPeriods+1)
abbrev Offer (p : Parameter) := Finset (Product p)
structure Input (p : Parameter) where
  capacity : Leg p → Nat
  consumption : Leg p → Product p → Nat
  fare : Product p → ℝ
  arrival : ℝ
  choice : Offer p → Product p → ℝ

-- Coordinates at the terminal time are fixed constants, never decision variables.
structure Plan (p : Parameter) where
  offset : Period p → ℝ
  marginal : Period p → Leg p → ℝ
abbrev Value (_ : Parameter) := ℝ

def next {p : Parameter} (f : Period p → ℝ) (t : Period p) : ℝ :=
  if h : t.val+1 < p.extraPeriods+1 then f ⟨t.val+1,h⟩ else 0

def legal {p : Parameter} (d : Input p) : Prop :=
  0 < p.legs ∧ 0 < p.products ∧ 0 ≤ d.arrival ∧ d.arrival ≤ 1 ∧
  ∀ S, (∀ j ∈ S, 0 ≤ d.choice S j) ∧ (∑ j in S, d.choice S j) ≤ 1

def rows {p : Parameter} (d : Input p) (a : Plan p) : Prop :=
  ∀ (t : Period p) (stock : Leg p → Nat) (S : Offer p),
    (∀ i, stock i ≤ d.capacity i) → (∀ j ∈ S, ∀ i, d.consumption i j ≤ stock i) →
    a.offset t - next a.offset t +
      (∑ i, (a.marginal t i * stock i - next (fun u => a.marginal u i) t *
        ((stock i : ℝ) - ∑ j in S, d.arrival * d.choice S j * d.consumption i j))) ≥
      ∑ j in S, d.arrival * d.choice S j * d.fare j

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := rows
  observe := fun _ a => a
  value := fun d a => a.offset 0 + ∑ i, a.marginal 0 i*d.capacity i
  sense := .min

end
end WholeReference
