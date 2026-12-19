import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  trips : Nat
  stations : Nat
  priceChanges : Nat

abbrev Trip (p : Parameter) := Fin p.trips
abbrev Copy (p : Parameter) := Fin p.stations
abbrev Node (p : Parameter) := Sum (Trip p) (Copy p)
inductive Arc (p : Parameter)
  | start : Trip p → Arc p
  | follow : Trip p → Trip p → Arc p
  | charge : Trip p → Copy p → Arc p
  | leave : Copy p → Trip p → Arc p
  | finish : Trip p → Arc p

structure Input (p : Parameter) where
  allowed : Arc p → Bool
  travelTime : Arc p → ℝ
  travelEnergy : Arc p → ℝ
  beginTrip : Trip p → ℝ
  endTrip : Trip p → ℝ
  consumption : Trip p → ℝ
  reserve : Trip p → ℝ
  battery : ℝ
  chargeRate : ℝ
  fixed : ℝ
  maxVehicles : Nat
  basePrice : ℝ
  changeAt : Fin p.priceChanges → ℝ
  changeBy : Fin p.priceChanges → ℝ

structure Plan (p : Parameter) where
  arc : Arc p → Bool
  state : Node p → ℝ
  chargeStart : Trip p → Copy p → ℝ
  chargeEnd : Trip p → Copy p → ℝ

abbrev Value (_ : Parameter) := ℝ
def legal {p : Parameter} (d : Input p) : Prop :=
  p.trips ≤ p.stations ∧ 0 < d.chargeRate ∧ 0 ≤ d.battery ∧
  (∀ i, d.allowed (.follow i i) = false) ∧
  (∀ a, d.allowed a = true → 0 ≤ d.travelTime a ∧ 0 ≤ d.travelEnergy a) ∧
  (∀ i, d.beginTrip i ≤ d.endTrip i ∧ 0 ≤ d.consumption i)

def bit (b : Bool) : Nat := if b then 1 else 0
def depart {p : Parameter} (x : Plan p) (i : Trip p) : Nat :=
  (∑ j, bit (x.arc (.follow i j))) + (∑ r, bit (x.arc (.charge i r))) + bit (x.arc (.finish i))
def arrive {p : Parameter} (x : Plan p) (i : Trip p) : Nat :=
  (∑ j, bit (x.arc (.follow j i))) + (∑ r, bit (x.arc (.leave r i))) + bit (x.arc (.start i))

def reaches {p : Parameter} (x : Plan p) : Node p → Prop :=
  fun v => ∀ S : Node p → Prop,
    (∀ i, x.arc (.start i) = true → S (.inl i)) →
    (∀ i j, S (.inl i) → x.arc (.follow i j) = true → S (.inl j)) →
    (∀ i r, S (.inl i) → x.arc (.charge i r) = true → S (.inr r)) →
    (∀ r j, S (.inr r) → x.arc (.leave r j) = true → S (.inl j)) → S v

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ a, x.arc a = true → d.allowed a = true) ∧
  (∀ i, depart x i = 1 ∧ arrive x i = depart x i ∧ reaches x (.inl i)) ∧
  (∀ r, (∑ i, bit (x.arc (.leave r i))) ≤ 1 ∧
    (∑ i, bit (x.arc (.leave r i))) = (∑ i, bit (x.arc (.charge i r)))) ∧
  (∑ i, bit (x.arc (.start i))) = (∑ i, bit (x.arc (.finish i))) ∧
  (∑ i, bit (x.arc (.start i))) ≤ d.maxVehicles ∧
  (∀ v, 0 ≤ x.state v ∧ x.state v ≤ d.battery) ∧
  (∀ i, d.consumption i + d.reserve i ≤ x.state (.inl i)) ∧
  (∀ i j, x.arc (.follow i j) = true → d.endTrip i + d.travelTime (.follow i j) ≤ d.beginTrip j ∧
    x.state (.inl j) ≤ x.state (.inl i) - d.consumption i - d.travelEnergy (.follow i j)) ∧
  (∀ i r, 0 ≤ x.chargeStart i r ∧ x.chargeStart i r ≤ x.chargeEnd i r ∧
    (if x.arc (.charge i r) then
      x.chargeStart i r = d.endTrip i + d.travelTime (.charge i r) ∧
      x.chargeEnd i r = x.chargeStart i r + (d.battery - x.state (.inr r)) / d.chargeRate ∧
      x.state (.inr r) ≤ x.state (.inl i) - d.consumption i - d.travelEnergy (.charge i r)
    else x.chargeStart i r = 0 ∧ x.chargeEnd i r = 0)) ∧
  (∀ i r j, x.arc (.charge i r) = true → x.arc (.leave r j) = true →
    x.chargeEnd i r + d.travelTime (.leave r j) ≤ d.beginTrip j) ∧
  (∀ j, x.arc (.start j) = true → x.state (.inl j) ≤ d.battery - d.travelEnergy (.start j)) ∧
  (∀ r j, x.arc (.leave r j) = true → x.state (.inl j) ≤ d.battery - d.travelEnergy (.leave r j)) ∧
  (∀ i, x.arc (.finish i) = true → 0 ≤ x.state (.inl i) - d.consumption i - d.travelEnergy (.finish i))

-- Exact integral of a time-of-use charging-cost rate represented by its jumps.
def chargeCost {p : Parameter} (d : Input p) (a b : ℝ) : ℝ :=
  d.basePrice * (b-a) + ∑ k, d.changeBy k * (max 0 (b - d.changeAt k) - max 0 (a - d.changeAt k))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => d.fixed * (∑ i, (bit (x.arc (.start i)) : ℝ)) +
    ∑ i, ∑ r, if x.arc (.charge i r) then chargeCost d (x.chargeStart i r) (x.chargeEnd i r) else 0
  sense := .min

end
end WholeReference
