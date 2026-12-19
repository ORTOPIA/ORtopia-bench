import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false

structure Parameter where
  customers : Nat
  vehicles : Nat
  arcs : Nat
  flights : Nat

abbrev C (p : Parameter) := Fin p.customers
abbrev V (p : Parameter) := Fin (p.customers + 2)
abbrev K (p : Parameter) := Fin p.vehicles
abbrev A (p : Parameter) := Fin p.arcs
abbrev F (p : Parameter) := Fin p.flights
def source (p : Parameter) : V p := 0
def sink (p : Parameter) : V p := Fin.last (p.customers+1)
def node {p : Parameter} (j : C p) : V p := j.succ.castSucc

structure Input (p : Parameter) where
  tail : A p → V p
  head : A p → V p
  launch : F p → V p
  service : F p → C p
  land : F p → V p
  canFly : C p → Bool
  roadTime : A p → ℝ
  flightTime : V p → V p → ℝ
  demand : C p → ℝ
  deadline : C p → ℝ
  lateRate : C p → ℝ
  rejectRate : C p → ℝ
  truckCap : ℝ
  droneCap : ℝ
  endurance : ℝ
  horizon : ℝ
  bigM : ℝ
  truckRate : ℝ
  droneRate : ℝ

noncomputable def flightLength {p : Parameter} (d : Input p) (f : F p) : ℝ :=
  d.flightTime (d.launch f) (node (d.service f)) + d.flightTime (node (d.service f)) (d.land f)

def accepts {p : Parameter} (d : Input p) : Prop :=
  (∀ a, d.tail a ≠ sink p ∧ d.head a ≠ source p ∧ d.tail a ≠ d.head a) ∧
  (∀ a b, d.tail a = d.tail b → d.head a = d.head b → a = b) ∧
  (∀ f, d.launch f ≠ node (d.service f) ∧ d.land f ≠ node (d.service f) ∧ d.launch f ≠ d.land f ∧
    d.canFly (d.service f) = true ∧ d.demand (d.service f) ≤ d.droneCap ∧ flightLength d f ≤ d.endurance) ∧
  (∀ f g, d.launch f = d.launch g → d.service f = d.service g → d.land f = d.land g → f = g) ∧
  0 ≤ d.horizon ∧ 0 ≤ d.bigM ∧ 0 ≤ d.truckCap ∧ 0 ≤ d.droneCap ∧ 0 ≤ d.endurance ∧
  (∀ j, 0 ≤ d.demand j) ∧ (∀ a, 0 ≤ d.roadTime a) ∧ (∀ u v, 0 ≤ d.flightTime u v)

structure Plan (p : Parameter) where
  road : K p → A p → Bool
  ride : K p → A p → Bool
  fly : K p → F p → Bool
  arrival : K p → V p → ℝ
  airborneArrival : K p → C p → ℝ
  position : K p → V p → ℝ
  late : K p → C p → ℝ

def flag (b : Bool) : ℝ := if b then 1 else 0

noncomputable def throughNode {p : Parameter} (endpt : A p → V p) (v : V p) (move : A p → Bool) : ℝ :=
  ∑ a, if endpt a = v then flag (move a) else 0

noncomputable def flightsAt {p : Parameter} (endpt : F p → V p) (v : V p) (move : F p → Bool) : ℝ :=
  ∑ f, if endpt f = v then flag (move f) else 0

noncomputable def visited {p : Parameter} (d : Input p) (x : Plan p) (k : K p) (j : C p) :=
  throughNode d.head (node j) (x.road k)

noncomputable def delivered {p : Parameter} (d : Input p) (x : Plan p) (k : K p) (j : C p) : ℝ :=
  ∑ f, if d.service f = j then flag (x.fly k f) else 0

noncomputable def dispatch {p : Parameter} (d : Input p) (x : Plan p) (k : K p) :=
  throughNode d.tail (source p) (x.road k)

noncomputable def stopRules {p : Parameter} (d : Input p) (x : Plan p) (k : K p) (j : C p) : Prop :=
  let v := visited d x k j
  let b := delivered d x k j
  v = throughNode d.tail (node j) (x.road k) ∧
  x.arrival k (node j) ≤ d.horizon*v ∧ 0 ≤ x.airborneArrival k j ∧ x.airborneArrival k j ≤ d.horizon ∧
  x.airborneArrival k j ≤ d.horizon*b ∧ 0 ≤ x.late k j ∧
  x.arrival k (node j) - d.deadline j ≤ x.late k j ∧ x.airborneArrival k j - d.deadline j ≤ x.late k j

noncomputable def flightFlow {p : Parameter} (d : Input p) (x : Plan p) (k : K p) (v : V p) : Prop :=
  let l := flightsAt d.launch v (x.fly k)
  let r := flightsAt d.land v (x.fly k)
  let h := dispatch d x k
  let cap := if v = source p ∨ v = sink p then h else throughNode d.head v (x.road k)
  l ≤ 1 ∧ r ≤ 1 ∧ l ≤ cap ∧ r ≤ cap ∧
    throughNode d.tail v (x.ride k) + l - (throughNode d.head v (x.ride k) + r) =
      (if v = source p then h else if v = sink p then -h else 0)

noncomputable def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  let size : ℝ := p.customers+2
  (∀ j, (∑ k, (visited d x k j + delivered d x k j)) ≤ 1) ∧
  ∀ k, dispatch d x k ≤ 1 ∧ throughNode d.head (sink p) (x.road k) = dispatch d x k ∧
    x.arrival k (source p) = 0 ∧ x.position k (source p) = 0 ∧
    (∀ j, stopRules d x k j) ∧
    (∀ v, 0 ≤ x.arrival k v ∧ x.arrival k v ≤ d.horizon ∧ 0 ≤ x.position k v ∧ x.position k v ≤ size) ∧
    (∑ j, d.demand j*(visited d x k j + delivered d x k j)) ≤ d.truckCap ∧
    (∀ a, let off := 1-flag (x.road k a)
          flag (x.ride k a) ≤ flag (x.road k a) ∧
          x.arrival k (d.tail a) + d.roadTime a - d.bigM*off ≤ x.arrival k (d.head a) ∧
          x.position k (d.tail a) + 1 - size*off ≤ x.position k (d.head a)) ∧
    (∀ f, let j := d.service f
          let off := 1-flag (x.fly k f)
          x.arrival k (d.launch f) + d.flightTime (d.launch f) (node j) - d.bigM*off ≤ x.airborneArrival k j ∧
          x.airborneArrival k j + d.flightTime (node j) (d.land f) - d.bigM*off ≤ x.arrival k (d.land f) ∧
          x.position k (d.launch f) + 1 - size*off ≤ x.position k (d.land f)) ∧
    (∀ v, flightFlow d x k v)

noncomputable def cost {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  d.truckRate*(∑ k, ∑ a, d.roadTime a*flag (x.road k a)) +
  d.droneRate*(∑ k, ∑ f, flightLength d f*flag (x.fly k f)) +
  (∑ j, ∑ k, d.lateRate j*x.late k j) +
  (∑ j, d.rejectRate j*(1 - ∑ k, (visited d x k j + delivered d x k j)))

abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := accepts
  feasible := feasible
  observe := fun _ x => x
  value := cost
  sense := .min

end WholeReference
