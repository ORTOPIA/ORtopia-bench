import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  nodes : Nat
  vehicles : Nat
  requests : Nat
abbrev N (p : Parameter) := Fin p.nodes
abbrev K (p : Parameter) := Fin p.vehicles
abbrev R (p : Parameter) := Fin p.requests
structure Input (p : Parameter) where
  road : N p → N p → Bool
  cost : N p → N p → ℝ
  transit : N p → N p → ℝ
  origin : K p → N p
  terminal : K p → N p
  pickup : R p → N p
  delivery : R p → N p
  capacity : K p → ℝ
  demand : R p → ℝ
  maxDwell : ℝ
  bigM : ℝ
  roadWeight : ℝ
  pickupWeight : ℝ
  passengerRoadWeight : ℝ
  dwellWeight : ℝ
structure Plan (p : Parameter) where
  drives : N p → N p → K p → Bool
  carries : N p → N p → K p → R p → Bool
  vehicleTime : N p → K p → ℝ
  passengerTime : N p → R p → ℝ
  dwell : N p → K p → ℝ
  arcDwell : N p → N p → K p → ℝ
  arcTime : N p → N p → K p → ℝ
  transfer : R p → N p → K p → K p → Bool
  collects : K p → R p → Bool
  pickupTime : K p → R p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def drove {p : Parameter} (d : Input p) (x : Plan p) (i j : N p) (k : K p) : ℝ :=
  if d.road i j then bit (x.drives i j k) else 0
private def rode {p : Parameter} (d : Input p) (x : Plan p) (i j : N p) (k : K p) (r : R p) : ℝ :=
  if d.road i j then bit (x.carries i j k r) else 0
private def routeFlows {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ k, (∑ j, drove d x (d.origin k) j k) = 1 ∧ (∑ j, drove d x j (d.terminal k) k) = 1 ∧
    (∀ i, i ≠ d.origin k → i ≠ d.terminal k → (∑ j, drove d x i j k) = ∑ j, drove d x j i k) ∧
    (∑ r, ∑ j, rode d x j (d.terminal k) k r) = 0) ∧
  (∀ r, (∑ k, ∑ j, rode d x (d.pickup r) j k r) = 1 ∧
    (∑ k, ∑ i, rode d x i (d.delivery r) k r) = 1 ∧
    (∀ i, i ≠ d.pickup r → i ≠ d.delivery r →
      (∑ k, ∑ j, rode d x i j k r) = ∑ k, ∑ j, rode d x j i k r) ∧
    x.passengerTime (d.pickup r) r ≤ x.passengerTime (d.delivery r) r) ∧
  (∀ i j, d.road i j = true →
    (∀ k, (∑ r, d.demand r * rode d x i j k r) ≤ d.capacity k * drove d x i j k) ∧
    (∀ r, let total := ∑ k, rode d x i j k r
          total ≤ 1 ∧ x.passengerTime i r + d.transit i j ≤ x.passengerTime j r + (1-total)*d.bigM))
private def times {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i r, 0 ≤ x.passengerTime i r) ∧
  (∀ k, x.vehicleTime (d.origin k) k = 0 ∧ ∀ i,
    0 ≤ x.vehicleTime i k ∧ x.vehicleTime i k ≤ ((∑ j, drove d x j i k) + ∑ j, drove d x i j k)*d.bigM ∧
    0 ≤ x.dwell i k ∧ x.dwell i k ≤ d.maxDwell) ∧
  (∀ i j k, d.road i j = true →
    let useArc := drove d x i j k
    let both := useArc + drove d x j i k
    let endTime := x.vehicleTime i k + d.transit i j * useArc + x.arcDwell i j k
    x.arcTime i j k = x.arcTime j i k ∧ 0 ≤ x.arcTime i j k ∧ x.arcTime i j k ≤ both*d.bigM ∧
    x.arcTime i j k ≤ endTime ∧ endTime - (1-both)*d.bigM ≤ x.arcTime i j k ∧
    0 ≤ x.arcDwell i j k ∧ x.arcDwell i j k ≤ d.maxDwell ∧ x.arcDwell i j k ≤ useArc*d.bigM ∧
    x.arcDwell i j k ≤ x.dwell i k ∧ x.dwell i k - (1-useArc)*d.bigM ≤ x.arcDwell i j k) ∧
  (∀ r, x.passengerTime (d.pickup r) r = ∑ k, x.pickupTime k r) ∧
  (∀ k r, let v := bit (x.collects k r)
          let t := x.vehicleTime (d.pickup r) k
          v = (∑ j, rode d x (d.pickup r) j k r) ∧ 0 ≤ x.pickupTime k r ∧ x.pickupTime k r ≤ v*d.bigM ∧
          x.pickupTime k r ≤ t ∧ t-(1-v)*d.bigM ≤ x.pickupTime k r)
private def transfers {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ r i k l, k ≠ l →
    let f := bit (x.transfer r i k l)
    let arriving := ∑ j, rode d x j i k r
    let leaving := ∑ j, rode d x i j l r
    arriving+leaving ≤ f+1 ∧ f ≤ arriving ∧ f ≤ leaving ∧
    x.vehicleTime i k - (x.vehicleTime i l + x.dwell i l) ≤ (1-f)*d.bigM ∧
    x.vehicleTime i l - (x.vehicleTime i k + x.dwell i k) ≤ (1-f)*d.bigM) ∧
  (∀ i k, x.dwell i k ≤ (∑ r, ∑ l : K p, if l = k then 0 else
    bit (x.transfer r i k l) + bit (x.transfer r i l k))*d.bigM)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.maxDwell ∧ 0 ≤ d.bigM ∧ (∀ i, d.road i i = false) ∧
    (∀ i j, d.road i j = d.road j i) ∧ (∀ k, 0 ≤ d.capacity k) ∧ (∀ r, 0 ≤ d.demand r)
  feasible := fun d x => routeFlows d x ∧ times d x ∧ transfers d x ∧
    (∀ i j k, d.road i j = false → x.drives i j k = false ∧ (∀ r, x.carries i j k r = false) ∧
        x.arcDwell i j k = 0 ∧ x.arcTime i j k = 0) ∧ (∀ r i k, x.transfer r i k k = false)
  observe := fun _ x => x
  value := fun d x =>
    d.roadWeight * (∑ k, ∑ i, ∑ j, d.cost i j * drove d x i j k) +
    d.pickupWeight * (∑ r, d.demand r * x.passengerTime (d.pickup r) r) +
    d.passengerRoadWeight * (∑ k, ∑ r, ∑ i, ∑ j, d.cost i j * d.demand r * rode d x i j k r) +
    d.dwellWeight * (∑ k, ∑ i, x.dwell i k)
  sense := .min
end
end WholeReference
