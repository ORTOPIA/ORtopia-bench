import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  flights : Nat
  types : Nat
  paths : Nat

abbrev Flight (p : Parameter) := Fin p.flights
abbrev Fleet (p : Parameter) := Fin p.types
abbrev Table (p : Parameter) := Flight p → Fleet p → ℝ
structure Input (p : Parameter) where
  partners : Flight p → Finset (Flight p)
  path : Fin p.paths → Finset (Flight p)
  first : Fin p.paths → Flight p
  successor : Flight p → Flight p
  original : Flight p → Fleet p
  prescribed : Flight p → Option ℝ
  departure : Flight p → ℝ
  arrival : Flight p → ℝ
  turnaround : Flight p → ℝ
  distance : Flight p → ℝ
  maxDelay : Flight p → ℝ
  delayCost : Flight p → ℝ
  passengers : Flight p → ℝ
  spillCost : Flight p → ℝ
  nonCruise : Table p
  originalSpeed : Table p
  upperSpeed : Table p
  squareCoef : Table p
  linearCoef : Table p
  reciprocalSquareCoef : Table p
  reciprocalCubeCoef : Table p
  swapCost : Flight p → Flight p → ℝ
  seats : Fleet p → ℝ
  fuelPrice : ℝ
  carbonPrice : ℝ
  conversion : ℝ
  carbonLimit : ℝ

structure Plan (p : Parameter) where
  assigned : Flight p → Fleet p
  swap : Flight p → Flight p → Bool
  delay : Table p
  speed : Table p
  cruise : Table p
  passengerAdjustment : Flight p → ℝ

abbrev Value (_ : Parameter) := ℝ
def flag {p : Parameter} (x : Plan p) (l : Flight p) (f : Fleet p) : ℝ := if x.assigned l = f then 1 else 0
def swaps {p : Parameter} (d : Input p) (x : Plan p) (l : Flight p) : ℝ :=
  ∑ j ∈ d.partners l, if x.swap l j then 1 else 0

def fuel {p : Parameter} (d : Input p) (l : Flight p) (f : Fleet p) (speed invSpeed : ℝ) : ℝ :=
  d.distance l * (d.squareCoef l f * speed^2 + d.linearCoef l f * speed +
    d.reciprocalSquareCoef l f * invSpeed^2 + d.reciprocalCubeCoef l f * invSpeed^3)

def incrementalFuel {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  (∑ l, ∑ f, fuel d l f (x.speed l f) (if x.assigned l = f then (x.speed l f)⁻¹ else 0)) -
    ∑ l, fuel d l (d.original l) (d.originalSpeed l (d.original l)) (d.originalSpeed l (d.original l))⁻¹

def arrivalDelay {p : Parameter} (d : Input p) (x : Plan p) (l : Flight p) : ℝ :=
  max 0 (d.departure l - d.arrival l + ∑ f, (x.delay l f + x.cruise l f + d.nonCruise l f * flag x l f))

def ready {p : Parameter} (d : Input p) (x : Plan p) (l : Flight p) (f : Fleet p) : ℝ :=
  (d.departure l + d.turnaround l + d.nonCruise l f) * flag x l f + x.delay l f + x.cruise l f

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ l f, 0 ≤ x.speed l f ∧ 0 ≤ x.delay l f ∧ 0 ≤ x.cruise l f ∧
    (x.assigned l = f → 0 < x.speed l f) ∧ x.speed l f * x.cruise l f = d.distance l * flag x l f ∧
    x.delay l f ≤ d.maxDelay l * flag x l f ∧
    d.originalSpeed l f * flag x l f ≤ x.speed l f ∧ x.speed l f ≤ d.upperSpeed l f * flag x l f) ∧
  d.conversion * incrementalFuel d x ≤ d.carbonLimit ∧
  (∀ l k, k = l ∨ k ∈ d.partners l →
    let next := d.successor l
    let f := d.original k
    ready d x k f ≤ d.departure next * flag x next f + x.delay next f +
      (d.arrival k + d.maxDelay k + d.turnaround k) * (1-flag x next f)) ∧
  (∀ l f, f ≠ d.original l → ready d x l f ≤ d.departure (d.successor l) * flag x (d.successor l) f +
    x.delay (d.successor l) f) ∧
  (∀ k, (∑ l ∈ d.path k, swaps d x l) ≤ 1 ∧ x.assigned (d.first k) = d.original (d.first k)) ∧
  (∀ l, swaps d x l ≤ 1 ∧ 0 ≤ x.passengerAdjustment l ∧
    x.passengerAdjustment l ≤ d.passengers l - d.seats (x.assigned l)) ∧
  (∀ l f, |flag x (d.successor l) f - flag x l f| ≤ swaps d x l) ∧
  (∀ l j, x.swap l j = x.swap j l ∧ (x.swap l j = true → j ∈ d.partners l ∧
    x.assigned (d.successor j) = d.original l ∧ x.assigned (d.successor l) = d.original j))

-- The prescribed scalar delay is a separate, fixed copy of input data and is
-- absent from the indexed delay constraints. Inactive cruise times may be nonzero.
def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ k, d.first k ∈ d.path k) ∧ (∀ l j, j ∈ d.partners l → l ∈ d.partners j) ∧
    (∀ l, 0 < d.originalSpeed l (d.original l))
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => (∑ l, d.delayCost l * arrivalDelay d x l) +
    (d.fuelPrice + d.carbonPrice*d.conversion)*incrementalFuel d x +
    (∑ l, ∑ j ∈ d.partners l, if x.swap l j then d.swapCost l j else 0) +
    ∑ l, d.spillCost l * x.passengerAdjustment l
  sense := .min

end
end WholeReference
