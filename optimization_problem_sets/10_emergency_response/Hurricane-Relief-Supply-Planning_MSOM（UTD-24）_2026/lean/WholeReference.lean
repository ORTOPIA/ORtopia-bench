import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  descendants : Nat
  shelters : Nat
  depots : Nat
  modes : Nat
abbrev N (p : Parameter) := Fin (p.descendants + 1)
abbrev I (p : Parameter) := Fin p.shelters
abbrev J (p : Parameter) := Fin p.depots
abbrev L (p : Parameter) := Fin p.modes
structure Input (p : Parameter) where
  -- Finite rooted tree in topological order. The root has index zero.
  parent : N p → Option (N p)
  conditionalProb : N p → ℝ
  initialStock : J p → ℝ
  initialCapacity : J p → ℝ
  holding : J p → ℝ
  productionCost : N p → J p → ℝ
  freight : N p → I p → J p → ℝ
  shortageCost : I p → ℝ
  activateCost : L p → ℝ
  demand : N p → I p → ℝ
  expansion : J p → L p → ℝ
structure Plan (p : Parameter) where
  inventory : N p → J p → ℝ
  capacity : N p → J p → ℝ
  production : N p → J p → ℝ
  shipment : N p → I p → J p → ℝ
  shortage : N p → I p → ℝ
  activated : N p → L p → Bool
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def mass {p : Parameter} (d : Input p) : Nat → N p → ℝ
  | 0, _ => 1
  | n+1, i => (d.parent i).elim 1 (fun j => d.conditionalProb i * mass d n j)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => d.parent 0 = none ∧
    (∀ i, i ≠ 0 → ∃ j, d.parent i = some j ∧ j.val < i.val ∧ 0 ≤ d.conditionalProb i) ∧
    (∀ i, (∃ j, d.parent j = some i) →
      (∑ j, if d.parent j = some i then d.conditionalProb j else 0) = 1)
  feasible := fun d x =>
    (∀ n i, d.demand n i ≤ (∑ j, x.shipment n i j) + x.shortage n i ∧ 0 ≤ x.shortage n i) ∧
    (∀ n j, x.inventory n j = (d.parent n).elim (d.initialStock j) (fun a => x.inventory a j) -
      (∑ i, x.shipment n i j) + x.production n j ∧
      x.production n j ≤ x.capacity n j ∧
      x.capacity n j = (d.parent n).elim (d.initialCapacity j)
        (fun a => x.capacity a j + ∑ l, d.expansion j l * bit (x.activated a l)) ∧
      0 ≤ x.inventory n j ∧ 0 ≤ x.capacity n j ∧ 0 ≤ x.production n j) ∧
    (∀ n i j, 0 ≤ x.shipment n i j) ∧ (∀ n, (∑ l, bit (x.activated n l)) ≤ 1) ∧
    (∀ n a l, d.parent n = some a → bit (x.activated a l) ≤ bit (x.activated n l))
  observe := fun _ x => x
  value := fun d x => ∑ n, mass d p.descendants n *
    ((∑ j, (d.holding j * x.inventory n j + d.productionCost n j * x.production n j +
      ∑ i, d.freight n i j * x.shipment n i j)) + (∑ i, d.shortageCost i * x.shortage n i) +
      ∑ l, bit (x.activated n l) * d.activateCost l)
  sense := .min
end
end WholeReference
