import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  vehicles : Nat
  visits : Nat
  periods : Nat

abbrev Vehicle (p : Parameter) := Fin p.vehicles
abbrev Node (p : Parameter) := Fin (p.visits+2)
def depot (p : Parameter) : Node p := 0
def terminal (p : Parameter) : Node p := Fin.last (p.visits+1)
structure Input (p : Parameter) where
  customer : Node p → Bool
  allowed : Node p → Node p → Bool
  chargeable : Node p → Bool
  period : ℝ → Fin p.periods
  travelTime : Fin p.periods → Node p → Node p → ℝ
  travelDistance : Fin p.periods → Node p → Node p → ℝ
  expectedEnergy : Fin p.periods → Node p → Node p → ℝ
  demand : Node p → ℝ
  service : Node p → ℝ
  departure : Vehicle p → ℝ
  latestReturn : Vehicle p → ℝ
  chargeDeadline : Vehicle p → ℝ
  minBattery : Vehicle p → ℝ
  maxBattery : Vehicle p → ℝ
  initialBattery : Vehicle p → ℝ
  target : Vehicle p → ℝ
  payload : Vehicle p → ℝ
  onboardPower : Vehicle p → ℝ
  nodePower : Node p → ℝ
  depotPower : ℝ
  setup : ℝ

structure Route (p : Parameter) where
  arc : Node p → Node p → Bool
  charge : Node p → Bool
  energy : Node p → ℝ
  spent : Node p → Node p → ℝ
  time : Node p → ℝ
  battery : Node p → ℝ
  distance : Node p → ℝ
  served : Node p → ℝ

abbrev Plan (p : Parameter) := Vehicle p → Route p
abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def legal {p : Parameter} (d : Input p) : Prop :=
  d.customer (depot p) = false ∧ d.customer (terminal p) = false ∧ d.allowed (depot p) (terminal p) = true ∧
  (∀ i, d.allowed i i = false ∧ d.allowed i (depot p) = false ∧ d.allowed (terminal p) i = false) ∧
  (∀ h, d.travelTime h (depot p) (terminal p) = 0 ∧ d.travelDistance h (depot p) (terminal p) = 0 ∧
    d.expectedEnergy h (depot p) (terminal p) = 0) ∧
  (∀ i, d.customer i = false → d.service i = 0 ∧ d.demand i = 0) ∧
  (∀ v i, d.chargeable i = true → 0 < min (d.onboardPower v) (d.nodePower i))

def outflow {p : Parameter} (x : Route p) (i : Node p) : ℝ := ∑ j, bit (x.arc i j)
def inflow {p : Parameter} (x : Route p) (i : Node p) : ℝ := ∑ j, bit (x.arc j i)
def chargeTime {p : Parameter} (d : Input p) (v : Vehicle p) (x : Route p) (i : Node p) : ℝ :=
  if d.chargeable i then x.energy i / min (d.onboardPower v) (d.nodePower i) else 0

def chargeOk {p : Parameter} (d : Input p) (v : Vehicle p) (x : Route p) (i : Node p) : Prop :=
  let baseTime := ∑ k, ∑ j, bit (x.arc k j) * (d.service k + d.travelTime (d.period (x.time k)) k j)
  let prediction := ∑ k, ∑ j, bit (x.arc k j) * d.expectedEnergy (d.period (x.time k)) k j
  let otherTime := ∑ k, if k ≠ i ∧ k ≠ terminal p then d.setup*bit (x.charge k) + chargeTime d v x k else 0
  let otherEnergy := ∑ k, if k ≠ i ∧ k ≠ terminal p then x.energy k else 0
  let active := bit (x.charge i)
  let power := min (d.onboardPower v) (d.nodePower i)
  0 ≤ x.energy i ∧ active ≤ outflow x i ∧
  (if d.chargeable i = true ∧ i ≠ terminal p then
    x.energy i ≤ active*power*(d.latestReturn v-d.departure v-baseTime-otherTime) ∧
    x.energy i ≤ active*(d.maxBattery v-x.battery i) ∧
    x.energy i ≤ active*max 0 (max (d.minBattery v) (d.target v)-d.initialBattery v+prediction-otherEnergy)
   else x.energy i = 0 ∧ x.charge i = false)

def routeOk {p : Parameter} (d : Input p) (v : Vehicle p) (x : Route p) : Prop :=
  let o := depot p
  let e := terminal p
  outflow x o = 1 ∧ inflow x e = 1 ∧
  (∀ i, i ≠ o → i ≠ e → outflow x i = inflow x i ∧ inflow x i ≤ 1) ∧
  (∀ i, d.minBattery v ≤ x.battery i ∧ x.battery i ≤ d.maxBattery v ∧ 0 ≤ x.served i ∧
    x.served i ≤ d.payload v ∧ 0 ≤ x.distance i ∧ 0 ≤ x.time i ∧ chargeOk d v x i) ∧
  (∀ i j, 0 ≤ x.spent i j ∧
    if x.arc i j then
      d.allowed i j = true ∧
      x.time j = x.time i + d.service i + d.travelTime (d.period (x.time i)) i j + chargeTime d v x i + d.setup * bit (x.charge i) ∧
      x.battery j = x.battery i - x.spent i j + x.energy i ∧
      x.distance j = x.distance i + d.travelDistance (d.period (x.time i)) i j ∧
      x.served j = x.served i + d.demand i ∧ d.expectedEnergy (d.period (x.time i)) i j ≤ x.spent i j
    else x.spent i j = 0) ∧
  x.time o = d.departure v ∧ x.battery o = d.initialBattery v ∧ x.served o = 0 ∧ x.distance o = 0 ∧
  x.time e ≤ d.latestReturn v ∧
  d.target v-x.battery e ≤ min (d.onboardPower v) d.depotPower * (d.chargeDeadline v-x.time e) ∧
  (x.arc o e = true → x.time o = x.time e ∧ x.battery o = x.battery e ∧ x.energy o = 0 ∧ x.spent o e = 0) ∧
  (∀ S : Finset (Node p), o ∉ S → e ∉ S → ∀ k ∈ S,
    outflow x k ≤ ∑ i ∈ S, ∑ j, if j ∉ S then bit (x.arc i j) else 0)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := fun d x => (∀ v, routeOk d v (x v)) ∧ ∀ i, d.customer i = true → (∑ v, outflow (x v) i) = 1
  observe := fun _ x => x
  value := fun _ x => ∑ v, ((x v).battery (depot p) - (x v).battery (terminal p) + ∑ i, (x v).energy i)
  sense := .min

end
end WholeReference
