import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  ships : Nat
  berths : Nat
  hours : Nat
  maxCranes : Nat
  owners : Nat
  legs : Fin ships → Nat

abbrev Ship (p : Parameter) := Fin p.ships
abbrev Berth (p : Parameter) := Fin p.berths
abbrev Hour (p : Parameter) := Fin p.hours
abbrev Count (p : Parameter) := Fin p.maxCranes
abbrev LegData (p : Parameter) := (i : Ship p) → Fin (p.legs i) → ℝ
structure Input (p : Parameter) where
  company : Ship p → Fin p.owners
  containers : Ship p → ℝ
  length : Ship p → ℝ
  quayLength : Berth p → ℝ
  handlingRate : ℝ
  allowed : Ship p → Count p → Bool
  due : Ship p → ℝ
  delayPrice : Ship p → ℝ
  eta : Ship p → ℝ
  shoreReady : Ship p → Bool
  scrubber : Ship p → Bool
  shoreAvailable : Berth p → Bool
  distance : LegData p
  fuelPrice : LegData p
  mainFuel : LegData p
  auxFuel : LegData p
  referenceSpeed : LegData p
  minSpeed : LegData p
  maxSpeed : LegData p
  scaleSpeed : Ship p → ℝ
  portFuelRate : Ship p → ℝ
  electricPower : Ship p → ℝ
  tariff : Hour p → ℝ
  baseFee : Ship p → ℝ
  discount : ℝ
  threshold : ℝ

structure PortPlan (p : Parameter) where
  berth : Ship p → Berth p
  start : Ship p → ℝ
  finish : Ship p → ℝ
  crane : Ship p → Hour p → Count p → Bool
  marker : Ship p → Hour p → Berth p → Bool

structure Response (p : Parameter) (i : Ship p) where
  speed : Fin (p.legs i) → ℝ
  powerHour : Hour p → Bool

structure Plan (p : Parameter) where
  port : PortPlan p
  response : (i : Ship p) → Response p i

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

def legal {p : Parameter} (d : Input p) : Prop :=
  (∀ i, 0 < d.scaleSpeed i) ∧
  (∀ i g, 0 < d.distance i g ∧ 0 < d.fuelPrice i g ∧ 0 < d.mainFuel i g ∧
    0 ≤ d.auxFuel i g ∧ 0 < d.referenceSpeed i g ∧ 0 < d.minSpeed i g ∧ d.minSpeed i g ≤ d.maxSpeed i g)

def craneHours {p : Parameter} (d : Input p) (x : PortPlan p) (i : Ship p) (t : Hour p) : ℝ :=
  ∑ q, if d.allowed i q then bit (x.crane i t q) else 0

def cranes {p : Parameter} (d : Input p) (x : PortPlan p) (i : Ship p) (t : Hour p) : ℝ :=
  ∑ q, if d.allowed i q then (q.val+1 : ℝ) * bit (x.crane i t q) else 0

def portOk {p : Parameter} (d : Input p) (x : PortPlan p) : Prop :=
  (∀ i, 0 ≤ x.start i ∧ x.start i ≤ x.finish i ∧ x.finish i ≤ p.hours ∧
    (∑ t, ∑ b, bit (x.marker i t b)) = 1 ∧ (∀ t b, x.marker i t b = true → x.berth i = b)) ∧
  (∀ i b, d.length i * (∑ t, bit (x.marker i t b)) ≤ d.quayLength b) ∧
  (∀ t b, (∑ i, bit (x.marker i t b)) ≤ 1) ∧ (∀ t q, (∑ i, bit (x.crane i t q)) ≤ 1) ∧
  (∀ t, (∑ i, cranes d x i t) ≤ p.maxCranes) ∧
  (∀ i, x.start i + (∑ t, craneHours d x i t) ≤ x.finish i ∧
    d.handlingRate * (∑ t, cranes d x i t) = d.containers i) ∧
  (∀ i t, (t.val + 1 : ℝ) * craneHours d x i t ≤ x.finish i ∧
    x.start i ≤ t.val * craneHours d x i t + p.hours * (1-craneHours d x i t)) ∧
  (∀ i j b s t, i ≠ j → s < t → x.finish i * bit (x.marker i s b) ≤
    x.start j * bit (x.marker j t b) + p.hours * (1-bit (x.marker j t b)))

def arrival {p : Parameter} (d : Input p) (i : Ship p) (y : Response p i) : ℝ :=
  d.eta i + ∑ g, d.distance i g * ((y.speed g)⁻¹ - (d.referenceSpeed i g)⁻¹)

def shoreHour {p : Parameter} (d : Input p) (x : PortPlan p) (i : Ship p) (y : Response p i) (t : Hour p) : ℝ :=
  if x.start i ≤ t.val ∧ (t.val : ℝ) < x.finish i ∧ d.shoreReady i = true ∧
    d.shoreAvailable (x.berth i) = true then bit (y.powerHour t) else 0

def responseOk {p : Parameter} (d : Input p) (x : PortPlan p) (i : Ship p) (y : Response p i) : Prop :=
  (∀ g, d.minSpeed i g ≤ y.speed g ∧ y.speed g ≤ d.maxSpeed i g) ∧
  0 ≤ arrival d i y ∧ arrival d i y ≤ x.start i ∧ (∑ t, shoreHour d x i y t) ≤ x.finish i - x.start i

def companyCost {p : Parameter} (d : Input p) (x : PortPlan p) (i : Ship p) (y : Response p i) : ℝ :=
  let hours := ∑ t, shoreHour d x i y t
  let sail := ∑ g, d.fuelPrice i g * (d.mainFuel i g * (y.speed g / d.scaleSpeed i)^3 + d.auxFuel i g) *
    d.distance i g / y.speed g
  let electricity := ∑ t, d.tariff t * d.electricPower i * shoreHour d x i y t
  sail + d.portFuelRate i * (x.start i - arrival d i y) + d.portFuelRate i * (x.finish i - x.start i - hours) +
    electricity + (if hours < d.threshold then d.baseFee i else d.discount * d.baseFee i)

def ownerBill {p : Parameter} (d : Input p) (x : PortPlan p) (y : (i : Ship p) → Response p i)
    (r : Fin p.owners) : ℝ := ∑ i, if d.company i = r then companyCost d x i (y i) else 0

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  portOk d x.port ∧ (∀ i, responseOk d x.port i (x.response i)) ∧
  ∀ r (alternative : (i : Ship p) → Response p i),
    (∀ i, d.company i = r → responseOk d x.port i (alternative i)) →
    ownerBill d x.port x.response r ≤ ownerBill d x.port alternative r

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ i, (2*bit (d.shoreReady i) + bit (d.scrubber i) + 1) *
    d.delayPrice i * max 0 (x.port.finish i - d.due i)
  sense := .min

end
end WholeReference
