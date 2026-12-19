import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  vehicles : Nat
  nodes : Nat
  goods : Nat
  units : Nat

abbrev Truck (p : Parameter) := Fin p.vehicles
abbrev Node (p : Parameter) := Fin p.nodes
abbrev Cargo (p : Parameter) := Fin p.units
structure Input (p : Parameter) where
  depot : Truck p → Node p
  port : Truck p → Node p
  available : Truck p → Nat
  horizon : Truck p → Nat
  battery : Truck p → ℝ
  initial : Truck p → ℝ
  cargoType : Cargo p → Fin p.goods
  origin : Cargo p → Node p
  destination : Cargo p → Node p
  due : Fin p.goods → Nat
  penalty : Fin p.goods → ℝ
  road : Node p → Node p → Bool
  travel : Node p → Node p → Nat
  loadedEnergy : Node p → Node p → ℝ
  emptyEnergy : Node p → Node p → ℝ
  power : Node p → ℝ
  sockets : Node p → Nat
  price : Node p → Nat → ℝ
  labor : ℝ

structure Trip (p : Parameter) where
  extraLegs : Nat
  path : Fin (extraLegs+2) → Node p
  cargo : Option (Cargo p)
  depart : Fin (extraLegs+1) → Nat
  battery : Fin (extraLegs+1) → ℝ
  chargeStart : Fin (extraLegs+1) → Nat
  chargeEnd : Fin (extraLegs+1) → Nat

structure Route (p : Parameter) where
  roundTrips : Nat
  trip : Fin (2*roundTrips) → Trip p

abbrev Plan (p : Parameter) := Truck p → Route p
abbrev Value (_ : Parameter) := ℝ
abbrev Leg {p : Parameter} (v : Trip p) := Fin (v.extraLegs+1)
def origin {p : Parameter} (x : Trip p) (j : Leg x) := x.path j.castSucc
def destination {p : Parameter} (x : Trip p) (j : Leg x) := x.path j.succ
def finish {p : Parameter} (d : Input p) (x : Trip p) (j : Leg x) :=
  x.depart j + d.travel (origin x j) (destination x j)
def remaining {p : Parameter} (d : Input p) (x : Trip p) (j : Leg x) :=
  x.battery j - (if x.cargo.isSome then d.loadedEnergy else d.emptyEnergy) (origin x j) (destination x j)

def follows {p : Parameter} (d : Input p) (x : Trip p) (j : Leg x) (prevTime : Nat) (prevCharge : ℝ) : Prop :=
  prevTime ≤ x.chargeStart j ∧ x.chargeStart j ≤ x.chargeEnd j ∧ x.chargeEnd j ≤ x.depart j ∧
  x.battery j = prevCharge + d.power (origin x j) * (x.chargeEnd j - x.chargeStart j : ℝ)

def tripOk {p : Parameter} (d : Input p) (v : Truck p) (k : Nat) (x : Trip p) : Prop :=
  let start := if k%2 = 0 then d.depot v else d.port v
  let last := if k%2 = 0 then d.port v else d.depot v
  x.path 0 = start ∧ x.path (Fin.last (x.extraLegs+1)) = last ∧ Function.Injective x.path ∧
  (∀ c, x.cargo = some c → d.origin c = start ∧ d.destination c = last) ∧
  (∀ j, d.road (origin x j) (destination x j) = true ∧ finish d x j ≤ d.horizon v ∧
    0 ≤ x.battery j ∧ x.battery j ≤ d.battery v ∧ 0 ≤ remaining d x j ∧ remaining d x j ≤ d.battery v) ∧
  (∀ (i j : Leg x), i.val+1 = j.val → follows d x j (finish d x i) (remaining d x i))

def routeOk {p : Parameter} (d : Input p) (v : Truck p) (r : Route p) : Prop :=
  2*r.roundTrips ≤ d.horizon v ∧
  (∀ k, tripOk d v k.val (r.trip k)) ∧
  (∀ k : Fin (2*r.roundTrips), k.val = 0 →
    let x := r.trip k
    d.available v ≤ x.depart 0 ∧ x.battery 0 = d.initial v ∧
      x.chargeStart 0 = x.depart 0 ∧ x.chargeEnd 0 = x.depart 0) ∧
  (∀ (i j : Fin (2*r.roundTrips)), i.val+1 = j.val →
    let prev := r.trip i
    let last := Fin.last prev.extraLegs
    follows d (r.trip j) 0 (finish d prev last) (remaining d prev last))

def latestDelivery {p : Parameter} (d : Input p) (x : Plan p) (g : Fin p.goods) : Nat :=
  Finset.sup (Finset.univ : Finset (Truck p)) fun v =>
    Finset.sup (Finset.univ : Finset (Fin (2*(x v).roundTrips))) fun k =>
      let trip := (x v).trip k
      match trip.cargo with
      | some c => if d.cargoType c = g then finish d trip (Fin.last trip.extraLegs)-1 else 0
      | none => 0

def laborTime {p : Parameter} (d : Input p) (x : Route p) : ℝ :=
  if h : 0 < 2*x.roundTrips then
    let first := x.trip ⟨0,h⟩
    let last := x.trip ⟨2*x.roundTrips-1, Nat.sub_lt h Nat.zero_lt_one⟩
    (finish d last (Fin.last last.extraLegs) : ℝ) - 1 - first.depart 0
  else 0

def charging {p : Parameter} (r : Route p) (n : Node p) (t : Nat) : Nat :=
  ∑ k, ∑ j : Leg (r.trip k), if origin (r.trip k) j = n ∧ (r.trip k).chargeStart j ≤ t ∧
    t < (r.trip k).chargeEnd j then 1 else 0

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ v, d.depot v ≠ d.port v ∧ 0 ≤ d.initial v ∧ d.initial v ≤ d.battery v) ∧
    (∀ g, 0 ≤ d.penalty g ∧ ∃ c, d.cargoType c = g) ∧ (∀ n, 0 < d.power n) ∧
    (∀ i j, d.road i j = true → 0 < d.travel i j ∧ 0 ≤ d.emptyEnergy i j ∧ 0 ≤ d.loadedEnergy i j)
  feasible := fun d x => (∀ v, routeOk d v (x v)) ∧
    (∀ c : Cargo p, (∑ v, ∑ k, if ((x v).trip k).cargo = some c then 1 else 0 : Nat) = 1) ∧
    (∀ n t, (∑ v, charging (x v) n t) ≤ d.sockets n)
  observe := fun _ x => x
  value := fun d x => d.labor * (∑ v, laborTime d (x v)) +
    (∑ v, ∑ n, ∑ t : Fin (d.horizon v), d.price n t.val * charging (x v) n t.val) +
    ∑ g, d.penalty g * max 0 (latestDelivery d x g - d.due g : ℝ)
  sense := .min

end
end WholeReference
