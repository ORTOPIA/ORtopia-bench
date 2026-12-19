import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

abbrev Parameter := Unit
abbrev Rider := Fin 470 -- ordered by unique input ID
abbrev Trip := Fin 20
abbrev Visit := Fin 20
abbrev Stop := Fin 10
structure Data where
  origin : Rider → Stop
  destination : Rider → Stop
  riderArrival : Rider → ℝ
  booked : Rider → Bool
  road : Fin 9 → ℝ
  turnTime : ℝ
  baseDwell : Stop → ℝ
  boardingTime : ℝ
  alightingTime : ℝ
abbrev Input (_ : Parameter) := Data
structure Schedule where
  arrival : Trip → Visit → ℝ
  departure : Trip → Visit → ℝ
  dwell : Trip → Visit → ℝ
  boardsOn : Rider → Trip
  successor : Trip → Trip → Bool
abbrev Plan (_ : Parameter) := Schedule
abbrev Value (_ : Parameter) := ℝ
private def phys (j : Visit) : Stop :=
  if h : j.val < 10 then ⟨j.val,h⟩ else ⟨19-j.val, by omega⟩
private def directionVisit (a b : Stop) (v : Stop) : Visit :=
  if a < b then ⟨v.val, by omega⟩ else ⟨19-v.val, by omega⟩
private def originVisit (d : Data) (p : Rider) := directionVisit (d.origin p) (d.destination p) (d.origin p)
private def destVisit (d : Data) (p : Rider) := directionVisit (d.origin p) (d.destination p) (d.destination p)
private def travel (d : Data) (j : Fin 19) : ℝ :=
  if h : j.val < 9 then d.road ⟨j.val,h⟩ else if h9 : j.val = 9 then d.turnTime else d.road ⟨18-j.val,by omega⟩
private def board (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  x.boardsOn p = i ∧ originVisit d p = j
private def eligible (d : Data) (x : Schedule) (i : Trip) (j : Visit) (p : Rider) : Prop :=
  originVisit d p = j ∧ d.riderArrival p ≤ x.departure i j ∧ i ≤ x.boardsOn p
private def earlier (d : Data) (p q : Rider) : Prop :=
  (d.booked p = true ∧ d.booked q = false) ∨ (d.booked p = d.booked q ∧
    (d.riderArrival p < d.riderArrival q ∨ (d.riderArrival p = d.riderArrival q ∧ p < q)))
private def countRiders (f : Rider → Prop) : Nat := by classical exact (Finset.univ.filter f).card
private def bit (b : Bool) : Nat := if b then 1 else 0

def model (u : Parameter) : ModelJudge.Model (Input u) (Plan u) (Value u) where
  Raw := fun _ => Schedule
  accepts := fun d => (∀ p, d.origin p ≠ d.destination p) ∧ (∀ e, 0 ≤ d.road e) ∧ 0 ≤ d.turnTime ∧
    (∀ v, 0 ≤ d.baseDwell v) ∧ 0 ≤ d.boardingTime ∧ 0 ≤ d.alightingTime
  feasible := fun d x =>
    (∀ i j,
      let stay := countRiders (fun p => x.boardsOn p = i ∧ originVisit d p < j ∧ j < destVisit d p)
      let entering := countRiders (board d x i j)
      let exiting := countRiders (fun p => x.boardsOn p = i ∧ destVisit d p = j)
      entering = min (countRiders (eligible d x i j)) (30-stay) ∧ stay+entering ≤ 30 ∧
      (∀ p, board d x i j p → eligible d x i j p) ∧
      (∀ p q, board d x i j p → eligible d x i j q → ¬ board d x i j q → earlier d p q) ∧
      x.dwell i j = d.baseDwell (phys j) + max (d.boardingTime*entering) (d.alightingTime*exiting) ∧
      x.departure i j = x.arrival i j + x.dwell i j ∧ 0 ≤ 360 + x.arrival i j) ∧
    (∀ i, (∃ z : Int, x.departure i 0 = z) ∧ x.departure i 19 ≤ 840) ∧
    (∀ i (j : Fin 19), x.arrival i j.succ = x.departure i j.castSucc + travel d j) ∧
    (∀ (i : Fin 19) j, 6 ≤ x.arrival i.succ j - x.departure i.castSucc j) ∧
    (∀ i k, x.successor i k = true → i < k ∧ 3 ≤ x.departure k 0 - x.arrival i 19 ∧
      x.departure k 0 - x.arrival i 19 ≤ 8 ∧ x.departure i 19 ≤ x.departure k 0) ∧
    (∀ i, (∑ k, bit (x.successor i k)) ≤ 1 ∧ (∑ k, bit (x.successor k i)) ≤ 1) ∧
    20 ≤ 8 + (∑ i, ∑ k, bit (x.successor i k))
  observe := fun _ x => x
  value := fun d x =>
    (1/2 : ℝ) * (∑ p, (x.departure (x.boardsOn p) (originVisit d p) - d.riderArrival p)) / 1410 +
    (3/10 : ℝ) * (∑ i : Fin 19, |x.departure i.succ 0 - x.departure i.castSucc 0 - 6|) / 114 -
    (1/5 : ℝ) * (∑ i, ∑ k, ((bit (x.successor i k) : Nat) : ℝ)) / 19
  sense := .min
end
end WholeReference
