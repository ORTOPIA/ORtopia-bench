import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  customers : Nat
  slots : Nat
abbrev I (p : Parameter) := Fin p.customers
abbrev N (p : Parameter) := Option (I p) -- none is the depot
abbrev U (p : Parameter) := Fin p.slots
structure Input (p : Parameter) where
  demand : I p → ℝ
  service : I p → ℝ
  earliest : I p → ℝ
  latest : I p → ℝ
  driveTime : N p → N p → ℝ
  distance : N p → N p → ℝ
  vehicleCap : ℝ
  horizon : ℝ
  slotLength : ℝ
  unloadTime : ℝ
  fleet : Nat
  unloadingPositions : Nat
structure Trip (p : Parameter) where
  visits : List (I p × ℝ)
  depart : ℝ
  returned : ℝ
  firstSlot : U p
  lastSlot : U p
abbrev Plan (p : Parameter) := Finset (Trip p)
abbrev Value (_ : Parameter) := ℝ
private def transfer {p : Parameter} (d : Input p) (i j : N p) : ℝ :=
  i.elim 0 d.service + d.driveTime i j
private def chain {p : Parameter} (d : Input p) (returned : ℝ) (i : N p) (t : ℝ) :
    List (I p × ℝ) → Prop
  | [] => returned = t + transfer d i none
  | (j,b) :: more => t + transfer d i (some j) ≤ b ∧ d.earliest j ≤ b ∧ b ≤ d.latest j ∧
    chain d returned (some j) b more
private def startSlot {p : Parameter} (d : Input p) (u : U p) : ℝ := (u.val : ℝ) * d.slotLength
private def finish {p : Parameter} (d : Input p) (u : U p) : ℝ :=
  if u.val + 1 = p.slots then d.horizon else ((u.val : ℝ) + 1) * d.slotLength
private def tripFeasible {p : Parameter} (d : Input p) (r : Trip p) : Prop :=
  let qty := (r.visits.map (fun visit => d.demand visit.1)).sum
  r.visits ≠ [] ∧ (r.visits.map Prod.fst).Nodup ∧ qty ≤ d.vehicleCap ∧ 0 ≤ r.depart ∧
  chain d r.returned none r.depart r.visits ∧ r.firstSlot ≤ r.lastSlot ∧
  r.returned ≤ startSlot d r.firstSlot ∧ d.unloadTime * qty ≤ finish d r.lastSlot - startSlot d r.firstSlot ∧
  finish d r.lastSlot ≤ d.horizon
private def tripDistance {p : Parameter} (d : Input p) (i : N p) : List (I p × ℝ) → ℝ
  | [] => d.distance i none
  | (j,_) :: more => d.distance i (some j) + tripDistance d (some j) more
private def countTrips {p : Parameter} (x : Plan p) (test : Trip p → Prop) : Nat := by
  classical
  exact (x.filter test).card

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.slotLength ∧ 0 ≤ d.horizon ∧ 0 ≤ d.unloadTime ∧
    (∀ i, 0 < d.demand i ∧ 0 ≤ d.service i ∧ d.earliest i ≤ d.latest i) ∧
    (∀ i j, 0 ≤ d.driveTime i j ∧ 0 ≤ d.distance i j) ∧
    (∀ u, startSlot d u ≤ finish d u ∧ finish d u ≤ d.horizon)
  feasible := fun d x => (∀ r ∈ x, tripFeasible d r) ∧
    (∀ i : I p, countTrips x (fun r => i ∈ r.visits.map Prod.fst) = 1) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ d.horizon → countTrips x (fun r => r.depart ≤ t ∧ t < finish d r.lastSlot) ≤ d.fleet) ∧
    (∀ u : U p, countTrips x (fun r => r.firstSlot ≤ u ∧ u ≤ r.lastSlot) ≤ d.unloadingPositions)
  observe := fun _ x => x
  value := fun d x => ∑ r ∈ x, tripDistance d none r.visits
  sense := .min
end
end WholeReference
