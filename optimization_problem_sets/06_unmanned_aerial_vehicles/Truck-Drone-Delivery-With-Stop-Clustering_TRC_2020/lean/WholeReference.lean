import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

abbrev Parameter := Nat -- number of nondepot customers
abbrev L (p : Parameter) := Fin (p + 1)
structure Input (p : Parameter) where
  xCoord : L p → ℝ
  yCoord : L p → ℝ
  flightLimit : L p → ℝ
  maxFocal : Nat
  maxDrones : Nat
  droneFixed : ℝ
  droneMileage : ℝ
  truckMileage : ℝ
structure Plan (p : Parameter) where
  assign : L p → L p → Bool
  truckArc : L p → L p → Bool
  drones : Nat
  order : Fin p → Nat
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def air {p : Parameter} (d : Input p) (i j : L p) : ℝ :=
  Classical.epsilon (fun v : ℝ => 0 ≤ v ∧ v*v = (d.xCoord i - d.xCoord j)^2 + (d.yCoord i - d.yCoord j)^2)
private def road {p : Parameter} (d : Input p) (i j : L p) : ℝ :=
  |d.xCoord i - d.xCoord j| + |d.yCoord i - d.yCoord j|

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 2 ≤ d.maxFocal ∧ Function.Injective (fun i => (d.xCoord i, d.yCoord i)) ∧
    (∀ i, 0 ≤ d.flightLimit i) ∧ 0 ≤ d.droneFixed ∧ 0 ≤ d.droneMileage ∧ 0 ≤ d.truckMileage
  feasible := fun d x =>
    (∑ j, bit (x.assign j j)) ≤ (d.maxFocal : ℝ) ∧
    (∀ i j, bit (x.assign i j) ≤ bit (x.assign j j)) ∧
    (∀ i, (∑ j, bit (x.assign i j)) = 1) ∧ x.assign 0 0 = true ∧
    (∀ j, (∑ i, bit (x.assign i j)) ≤ (x.drones : ℝ) + 1) ∧ x.drones ≤ d.maxDrones ∧
    (∀ i j, air d i j * bit (x.assign i j) ≤ d.flightLimit i) ∧
    (∀ i, x.truckArc i i = false ∧ (∑ j, bit (x.truckArc i j)) = bit (x.assign i i) ∧
      (∑ j, bit (x.truckArc j i)) = bit (x.assign i i)) ∧
    (∀ i, 1 ≤ x.order i ∧ x.order i < d.maxFocal) ∧
    (∀ i j : Fin p, i ≠ j → (x.order i : ℝ) - x.order j +
      ((d.maxFocal : ℝ) - 1) * bit (x.truckArc i.succ j.succ) +
      ((d.maxFocal : ℝ) - 3) * bit (x.truckArc j.succ i.succ) ≤ (d.maxFocal : ℝ) - 2)
  observe := fun _ x => x
  value := fun d x => d.droneFixed * (x.drones : ℝ) +
    2 * d.droneMileage * (∑ i, ∑ j, air d i j * bit (x.assign i j)) +
    d.truckMileage * (∑ i, ∑ j, road d i j * bit (x.truckArc i j))
  sense := .min
end
end WholeReference
