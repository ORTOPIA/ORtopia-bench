import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  nodes : Nat
  arcs : Nat
  modes : Nat
  orders : Nat
  disruptions : Nat

abbrev Node (p : Parameter) := Fin p.nodes
abbrev Arc (p : Parameter) := Fin p.arcs
abbrev Order (p : Parameter) := Fin p.orders
abbrev Scenario (p : Parameter) := Fin (p.disruptions+1)
structure Input (p : Parameter) where
  tail : Arc p → Node p
  head : Arc p → Node p
  mode : Arc p → Fin p.modes
  road : Fin p.modes → Bool
  origin : Order p → Node p
  destination : Order p → Node p
  demand : Order p → ℝ
  due : Order p → ℝ
  probability : Scenario p → ℝ
  capacity : Arc p → ℝ
  vehicleSize : Arc p → ℝ
  distance : Arc p → ℝ
  nominalTime : Arc p → ℝ
  loss : Scenario p → Arc p → ℝ
  slowdown : Scenario p → Arc p → ℝ
  fleetCost : Arc p → ℝ
  flowCost : Arc p → ℝ
  consolidationCost : Arc p → ℝ
  emissions : Arc p → ℝ
  consolidationEmissions : Arc p → ℝ
  social : Arc p → ℝ
  roadExternality : Arc p → ℝ
  budget : ℝ
  carbon : ℝ
  lostCost : ℝ
  lateCost : ℝ
  transferCost : ℝ
  transferEmissions : ℝ
  transferTime : ℝ

structure Response (p : Parameter) where
  flow : Order p → Arc p → ℝ
  lost : Order p → ℝ
  arrival : Order p → ℝ
  delay : Order p → ℝ
  used : Order p → Arc p → Bool
  recover : Arc p → Bool
  fleet : Arc p → Nat
  allocated : Order p → Arc p → Nat
  transfer : Order p → Node p → Nat
  consolidate : Arc p → Nat

structure Plan (p : Parameter) where
  vehicles : Arc p → Nat
  prepare : Arc p → Bool
  response : Scenario p → Response p

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

def legal {p : Parameter} (d : Input p) : Prop :=
  (∀ s, 0 ≤ d.probability s) ∧ (∑ s, d.probability s) = 1 ∧
  (∀ e, d.road (d.mode e) = false → d.roadExternality e = 0) ∧
  (∀ k, d.origin k ≠ d.destination k)

def transferCount {p : Parameter} (d : Input p) (r : Response p) (k : Order p) : ℝ :=
  ∑ j, if j = d.destination k then 0 else (r.transfer k j : ℝ)

def arrivalBound {p : Parameter} (d : Input p) (s : Scenario p) (r : Response p) (k : Order p) : ℝ :=
  (∑ e, (bit (r.used k e) * d.nominalTime e *
    (1 + (if r.recover e then (3/10 : ℝ) else 1) * d.slowdown s e) + 2*bit (r.recover e))) +
    d.transferTime * transferCount d r k

def responseOk {p : Parameter} (d : Input p) (x : Plan p) (s : Scenario p) : Prop :=
  let r := x.response s
  (∀ k, 0 ≤ r.lost k ∧ r.lost k ≤ d.demand k ∧ 0 ≤ r.arrival k ∧ 0 ≤ r.delay k ∧
    arrivalBound d s r k ≤ r.arrival k ∧ r.arrival k - d.due k ≤ r.delay k) ∧
  (∀ k j, (∑ e, if d.tail e = j then r.flow k e else 0) -
    (∑ e, if d.head e = j then r.flow k e else 0) =
    if j = d.origin k then d.demand k - r.lost k else if j = d.destination k then r.lost k - d.demand k else 0) ∧
  (∀ e, (∑ k, r.flow k e) ≤ (1-d.loss s e)*d.capacity e +
    (1/5 : ℝ)*d.capacity e*bit (x.prepare e) + (1/2 : ℝ)*d.capacity e*bit (r.recover e) ∧
    (∑ k, r.flow k e) ≤ d.vehicleSize e * r.fleet e ∧
    r.consolidate e + r.fleet e = ∑ k, r.allocated k e) ∧
  (∀ e, r.fleet e ≤ x.vehicles e) ∧
  (∀ k e, bit (r.used k e) ≤ r.flow k e ∧ r.flow k e ≤ d.demand k * bit (r.used k e) ∧
    r.flow k e ≤ d.vehicleSize e * r.allocated k e) ∧
  (∀ k j m, j ≠ d.destination k →
    (∑ e, if d.head e = j ∧ d.mode e = m then r.flow k e else 0) -
    (∑ e, if d.tail e = j ∧ d.mode e = m then r.flow k e else 0) ≤ r.transfer k j) ∧
  (∑ e, (20000*bit (x.prepare e) + 5000*bit (r.recover e) - 1000*bit (x.prepare e && r.recover e))) ≤ d.budget ∧
  (s = 0 → ∀ e, r.recover e = false)

def responseCost {p : Parameter} (d : Input p) (r : Response p) : ℝ :=
  (∑ k, ∑ e, (d.flowCost e + d.distance e * (d.carbon * d.emissions e + d.social e)) * r.flow k e) +
  (∑ k, ((d.transferCost + d.carbon*d.transferEmissions) * transferCount d r k +
    d.lostCost*r.lost k + d.lateCost*r.delay k)) +
  ∑ e, ((d.consolidationCost e + d.carbon*d.consolidationEmissions e) * r.consolidate e + 5000*bit (r.recover e))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := fun d x => ∀ s, responseOk d x s
  observe := fun _ x => x
  value := fun d x => (∑ e, ((d.fleetCost e + d.roadExternality e * d.distance e)*x.vehicles e +
    20000*bit (x.prepare e))) + ∑ s, d.probability s * responseCost d (x.response s)
  sense := .min

end
end WholeReference
