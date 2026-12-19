import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  orders : Nat
  privateCars : Nat
  dedicated : Nat
  nodes : Nat

structure Input (p : Parameter) where
  warehouse : Fin p.nodes
  returnDepot : Fin p.nodes
  destination : Fin p.orders → Fin p.nodes
  personalEnd : Fin p.privateCars → Fin p.nodes
  ready : Fin p.orders → ℝ
  due : Fin p.orders → ℝ
  carReady : Fin p.privateCars → ℝ
  carDue : Fin p.privateCars → ℝ
  endOfDay : ℝ
  carCapacity : Fin p.privateCars → Nat
  fleetCapacity : Fin p.dedicated → Nat
  travel : Fin p.nodes → Fin p.nodes → ℝ
  carCost : Fin p.privateCars → Fin p.nodes → Fin p.nodes → ℝ
  fleetCost : Fin p.dedicated → Fin p.nodes → Fin p.nodes → ℝ
  toWarehouse : Fin p.privateCars → ℝ
  directCost : Fin p.privateCars → ℝ
  fixed : Fin p.dedicated → ℝ
  detourRate : ℝ
  orderRate : ℝ

def legal {p : Parameter} (d : Input p) : Prop :=
  0 ≤ d.detourRate ∧ 0 ≤ d.orderRate ∧ ∀ i j, 0 ≤ d.travel i j

structure Plan (p : Parameter) where
  privateRoute : Fin p.privateCars → List (Fin p.orders)
  fleetRoute : Fin p.dedicated → List (Fin p.orders)

abbrev Value (_ : Parameter) := ℝ

def canFinish {p : Parameter} (d : Input p) (last : Fin p.nodes) (close : ℝ) :
    Fin p.nodes → ℝ → List (Fin p.orders) → Prop
  | prev, t, [] => ∃ u : ℝ, 0 ≤ u ∧ t + d.travel prev last ≤ u ∧ u ≤ close
  | prev, t, i :: rest => ∃ u : ℝ, 0 ≤ u ∧ t + d.travel prev (d.destination i) ≤ u ∧
      u ≤ d.due i ∧ canFinish d last close (d.destination i) u rest

def routeOk {p : Parameter} (d : Input p) (r : List (Fin p.orders)) (cap : Nat)
    (openTime close : ℝ) (last : Fin p.nodes) : Prop :=
  r = [] ∨ (r.Nodup ∧ r.length ≤ cap ∧ ∃ t : ℝ, 0 ≤ t ∧ openTime ≤ t ∧
    (∀ i ∈ r, d.ready i ≤ t) ∧ canFinish d last close d.warehouse t r)

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ s, routeOk d (x.privateRoute s) (d.carCapacity s) (d.carReady s) (d.carDue s) (d.personalEnd s)) ∧
  (∀ k, routeOk d (x.fleetRoute k) (d.fleetCapacity k) 0 d.endOfDay d.returnDepot) ∧
  (∀ i, (∑ s, (x.privateRoute s).count i) + (∑ k, (x.fleetRoute k).count i) = 1)

def costAlong {p : Parameter} (d : Input p) (arc : Fin p.nodes → Fin p.nodes → ℝ)
    (last : Fin p.nodes) : Fin p.nodes → List (Fin p.orders) → ℝ
  | prev, [] => arc prev last
  | prev, i :: rest => arc prev (d.destination i) + costAlong d arc last (d.destination i) rest

def objective {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  (∑ s, if (x.privateRoute s).isEmpty then 0 else
    d.detourRate * (d.toWarehouse s +
      costAlong d (d.carCost s) (d.personalEnd s) d.warehouse (x.privateRoute s) - d.directCost s) +
    d.orderRate * (x.privateRoute s).length) +
  ∑ k, if (x.fleetRoute k).isEmpty then 0 else
    costAlong d (d.fleetCost k) d.returnDepot d.warehouse (x.fleetRoute k) + d.fixed k

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := objective
  sense := .min

end
end WholeReference
