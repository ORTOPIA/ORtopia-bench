import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  requests : Nat
  vehicles : Nat
abbrev R (p : Parameter) := Fin p.requests
abbrev K (p : Parameter) := Fin p.vehicles
abbrev Pair (p : Parameter) := {a : R p × R p // a.1 ≠ a.2}
structure Input (p : Parameter) where
  priority : R p → Bool
  party : R p → Nat
  service : R p → ℝ
  earliest : R p → ℝ
  deadline : R p → ℝ
  allowedRiders : R p → Nat
  allowedTime : R p → ℝ
  seats : K p → Nat
  ready : K p → ℝ
  latest : K p → ℝ
  fromReady : K p → R p → ℝ
  interDistance : Pair p → ℝ
  toStation : R p → ℝ
  speed : ℝ
  distanceCost : ℝ
  fixedCost : ℝ
  timePenalty : Bool → ℝ
  riderPenalty : Bool → ℝ
structure Plan (p : Parameter) where
  first : K p → R p → Bool
  between : K p → Pair p → Bool
  last : K p → R p → Bool
  active : K p → Bool
  depart : K p → ℝ
  pickup : K p → R p → ℝ
  station : K p → ℝ
  carried : K p → Nat
  excessRiders : R p → Nat
  rideTime : R p → ℝ
  excessTime : R p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def served {p : Parameter} (x : Plan p) (k : K p) (i : R p) : ℝ :=
  bit (x.last k i) + ∑ a : Pair p, if a.val.1 = i then bit (x.between k a) else 0
private def maxDeadline {p : Parameter} (d : Input p) : ℝ :=
  Classical.epsilon (fun v : ℝ => (∃ i, v = d.deadline i) ∧ ∀ i, d.deadline i ≤ v)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.requests ∧ 0 < d.speed ∧ 0 ≤ d.distanceCost ∧ 0 ≤ d.fixedCost ∧
    0 ≤ d.timePenalty false ∧ d.timePenalty false < d.timePenalty true ∧
    0 ≤ d.riderPenalty false ∧ d.riderPenalty false < d.riderPenalty true ∧
    (∀ k i, 0 ≤ d.fromReady k i) ∧ (∀ a, 0 ≤ d.interDistance a) ∧ (∀ i, 0 ≤ d.toStation i)
  feasible := fun d x =>
    let m := maxDeadline d
    (∀ i, (∑ k, served x k i) = 1) ∧
    (∀ k i, bit (x.first k i) + (∑ a : Pair p, if a.val.2 = i then bit (x.between k a) else 0) = served x k i) ∧
    (∀ k, bit (x.active k) = (∑ i, bit (x.first k i)) ∧ bit (x.active k) = (∑ i, bit (x.last k i))) ∧
    (∀ k, (x.carried k : ℝ) = (∑ i, (d.party i : ℝ) * served x k i) ∧ x.carried k ≤ d.seats k) ∧
    (∀ k i, (x.excessRiders i : ℝ) ≥ (x.carried k : ℝ) - d.party i - d.allowedRiders i -
      (∑ j, (d.party j : ℝ)) * (1 - served x k i)) ∧
    (∀ k (a : Pair p), x.pickup k a.val.2 ≥ x.pickup k a.val.1 + d.interDistance a/d.speed +
      d.service a.val.1 - m * (1 - bit (x.between k a))) ∧
    (∀ k i, x.station k ≥ x.pickup k i + d.toStation i/d.speed + d.service i - m * (1 - bit (x.last k i)) ∧
      x.pickup k i ≥ x.depart k + d.fromReady k i/d.speed - m * (1 - bit (x.first k i)) ∧
      d.earliest i ≤ x.pickup k i ∧ x.pickup k i ≤ d.deadline i - d.toStation i/d.speed - d.service i ∧
      x.station k ≤ d.deadline i + m * (1 - served x k i) ∧
      x.rideTime i ≥ x.station k - x.pickup k i - m * (1 - served x k i) ∧ 0 ≤ x.pickup k i) ∧
    (∀ k, x.station k ≤ d.latest k ∧ d.ready k ≤ x.depart k ∧ 0 ≤ x.depart k ∧ 0 ≤ x.station k) ∧
    (∀ i, x.rideTime i - d.allowedTime i ≤ x.excessTime i ∧ 0 ≤ x.rideTime i ∧ 0 ≤ x.excessTime i)
  observe := fun _ x => x
  value := fun d x => (∑ k, (d.fixedCost * bit (x.active k) + d.distanceCost *
      ((∑ i, (d.fromReady k i * bit (x.first k i) + d.toStation i * bit (x.last k i))) +
        ∑ a, d.interDistance a * bit (x.between k a)))) +
    ∑ i, (d.party i : ℝ) * (d.timePenalty (d.priority i) * x.excessTime i +
      d.riderPenalty (d.priority i) * x.excessRiders i)
  sense := .min
end
end WholeReference
