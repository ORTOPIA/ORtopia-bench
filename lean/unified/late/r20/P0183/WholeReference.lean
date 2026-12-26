import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  suppliers : Nat
  extraHalfDays : Nat
  frequencies : Fin suppliers → Nat
  zones : Nat
  resources : Nat
  ltlClasses : Fin suppliers → Nat
  emptyClasses : Fin suppliers → Nat
  cesClasses : Fin suppliers → Nat

abbrev Supplier (p : Parameter) := Fin p.suppliers
abbrev Day (p : Parameter) := Fin (2*(p.extraHalfDays+1))
abbrev Mode := Fin 3
abbrev ftl : Mode := 0
abbrev ces : Mode := 1
abbrev ltl : Mode := 2
structure Input (p : Parameter) where
  volume : Supplier p → ℝ
  safety : Supplier p → ℝ
  density : Supplier p → ℝ
  emptyFactor : Supplier p → ℝ
  emptyDensity : Supplier p → ℝ
  frequency : (i : Supplier p) → Fin (p.frequencies i) → Nat
  directCost : Supplier p → ℝ
  dispatchCost : Supplier p → Mode → ℝ
  returnRate : Supplier p → ℝ
  inboundRate : Supplier p → ℝ
  returnUnits : (i : Supplier p) → Fin (p.frequencies i) → ℝ
  inboundUnits : (i : Supplier p) → Fin (p.frequencies i) → ℝ
  minQuantity : Supplier p → Mode → ℝ
  minLtlWeight : Supplier p → ℝ
  gateCapacity : Day p → Nat
  workshopCapacity : Day p → Nat
  resourceUse : Fin p.resources → Supplier p → ℝ
  resourceCapacity : Fin p.resources → Day p → ℝ
  zone : Supplier p → Fin p.zones
  truckVolume : Supplier p → ℝ
  emptyVolume : Supplier p → ℝ
  regionalVolume : Fin p.zones → ℝ
  truckWeight : Supplier p → ℝ
  emptyWeightMax : Supplier p → ℝ
  regionalWeight : Fin p.zones → ℝ
  cesLimit : Supplier p → ℝ
  ltlLow : (i : Supplier p) → Fin (p.ltlClasses i) → ℝ
  emptyLow : (i : Supplier p) → Fin (p.emptyClasses i) → ℝ
  ltlHigh : (i : Supplier p) → Fin (p.ltlClasses i) → ℝ
  emptyHigh : (i : Supplier p) → Fin (p.emptyClasses i) → ℝ
  ltlPrice : (i : Supplier p) → Fin (p.ltlClasses i) → ℝ
  emptyPrice : (i : Supplier p) → Fin (p.emptyClasses i) → ℝ
  cesLow : (i : Supplier p) → Fin (p.cesClasses i) → ℝ
  cesHigh : (i : Supplier p) → Fin (p.cesClasses i) → ℝ
  cesPrice : (i : Supplier p) → Fin (p.cesClasses i) → ℝ

structure Plan (p : Parameter) where
  mode : Supplier p → Mode
  dispatch : Supplier p → Day p → Mode → Bool
  quantity : Supplier p → Day p → Mode → ℝ
  initial : Supplier p → ℝ
  stock : Supplier p → Day p → ℝ
  exceptional : Supplier p → Bool
  delivery : Supplier p → Day p → Bool
  frequency : (i : Supplier p) → Fin (p.frequencies i)
  trucks : Supplier p → Day p → Nat
  emptyTrucks : Supplier p → Day p → Nat
  ltlTrucks : Day p → Fin p.zones → Nat
  freightClass : (i : Supplier p) → Day p → Fin (p.ltlClasses i)
  emptyClass : (i : Supplier p) → Day p → Fin (p.emptyClasses i)
  cesClass : (i : Supplier p) → Day p → Fin (p.cesClasses i)

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def days (p : Parameter) : ℝ := 2*(p.extraHalfDays+1 : ℝ)
def weight {p : Parameter} (d : Input p) (x : Plan p) (i : Supplier p) (j : Day p) (m : Mode) : ℝ :=
  d.density i * d.volume i * x.quantity i j m
def emptyWeight {p : Parameter} (d : Input p) (x : Plan p) (i : Supplier p) (j : Day p) (m : Mode) : ℝ :=
  d.emptyFactor i * d.emptyDensity i * d.volume i * x.quantity i j m

def shipping {p : Parameter} (d : Input p) (x : Plan p) (i : Supplier p) (j : Day p) : Prop :=
  (∑ m, bit (x.dispatch i j m)) ≤ 1 ∧
  (∀ m, 0 ≤ x.quantity i j m ∧ x.quantity i j m ≤ bit (x.dispatch i j m) ∧
    (x.dispatch i j m = true → m = x.mode i) ∧
    (if m = ltl then bit (x.dispatch i j m) / days p else (d.minQuantity i m / d.volume i) * bit (x.dispatch i j m)) ≤ x.quantity i j m) ∧
  d.volume i * x.quantity i j ftl ≤ d.truckVolume i * x.trucks i j ∧
  weight d x i j ftl ≤ d.truckWeight i * x.trucks i j ∧
  d.emptyFactor i * d.volume i * x.quantity i j ftl ≤ d.emptyVolume i * x.emptyTrucks i j ∧
  emptyWeight d x i j ftl ≤ d.emptyWeightMax i * x.emptyTrucks i j ∧
  weight d x i j ces ≤ d.cesLimit i ∧ d.minLtlWeight i * bit (x.dispatch i j ltl) ≤ weight d x i j ltl ∧
  d.ltlLow i (x.freightClass i j) ≤ weight d x i j ltl ∧ weight d x i j ltl ≤ d.ltlHigh i (x.freightClass i j) ∧
  d.emptyLow i (x.emptyClass i j) ≤ emptyWeight d x i j ltl ∧ emptyWeight d x i j ltl ≤ d.emptyHigh i (x.emptyClass i j) ∧
  d.cesLow i (x.cesClass i j) ≤ weight d x i j ces ∧ weight d x i j ces ≤ d.cesHigh i (x.cesClass i j) ∧
  0 ≤ weight d x i j ces ∧ 0 ≤ weight d x i j ltl ∧ 0 ≤ emptyWeight d x i j ltl

def supplierOk {p : Parameter} (d : Input p) (x : Plan p) (i : Supplier p) : Prop :=
  let half := p.extraHalfDays+1
  let flag := bit (x.exceptional i)
  let nz := days p
  (∑ j, ∑ m, x.quantity i j m) = 1 ∧ 0 ≤ x.initial i ∧
  (∀ j : Day p, let cumulative := ∑ t : Day p, if t ≤ j then ∑ m, x.quantity i t m else 0
                let share := (j.val+1 : ℝ)/nz
                0 ≤ x.stock i j ∧ share ≤ x.initial i + cumulative ∧
                  x.stock i j = x.initial i + cumulative - share + d.safety i ∧
                  bit (x.delivery i j) / nz ≤ ∑ m, x.quantity i j m) ∧
  (∀ (j t : Day p) m, j.val+half = t.val →
    |bit (x.dispatch i j m) - bit (x.dispatch i t m)| ≤ flag) ∧
  (∑ j, ∑ m, bit (x.dispatch i j m)) ≤ 1+nz*(1-flag) ∧
  (∑ j : Day p, if j.val < half then x.quantity i j ltl else 0) ≤
    (∑ j : Day p, if half ≤ j.val then x.quantity i j ltl else 0) + flag ∧
  (∑ j, bit (x.delivery i j)) = d.frequency i (x.frequency i) ∧
  (1-flag ≤ ∑ j : Day p, if j.val < half then ∑ m, bit (x.dispatch i j m) else 0) ∧
  (1-flag ≤ ∑ j : Day p, if half ≤ j.val then ∑ m, bit (x.dispatch i j m) else 0) ∧
  (1 ≤ ∑ j, bit (x.dispatch i j (x.mode i)))

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i j, shipping d x i j) ∧ (∀ i, supplierOk d x i) ∧
  (∀ j, ((∑ i, (x.trucks i j : ℝ)) + ∑ z, (x.ltlTrucks j z : ℝ)) ≤ d.gateCapacity j ∧
    (∑ i, bit (x.dispatch i j ces)) ≤ d.workshopCapacity j) ∧
  (∀ h j, (∑ i, d.resourceUse h i * d.volume i * x.stock i j) ≤ d.resourceCapacity h j) ∧
  (∀ j z, (∑ i, (if d.zone i = z then (1 : ℝ) else 0) * d.volume i * x.quantity i j ltl) ≤ d.regionalVolume z * x.ltlTrucks j z ∧
    (∑ i, (if d.zone i = z then (1 : ℝ) else 0) * weight d x i j ltl) ≤ d.regionalWeight z * x.ltlTrucks j z)

def objective {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  (∑ i, ∑ j, (d.directCost i * (x.trucks i j + x.emptyTrucks i j : ℝ) + d.cesPrice i (x.cesClass i j) +
    d.ltlPrice i (x.freightClass i j) * weight d x i j ltl +
    d.emptyPrice i (x.emptyClass i j) * emptyWeight d x i j ltl + (∑ m, d.dispatchCost i m * bit (x.dispatch i j m)))) +
  days p * ∑ i, (d.returnRate i * d.returnUnits i (x.frequency i) + d.inboundRate i * d.inboundUnits i (x.frequency i))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d =>
    0 < p.suppliers ∧ 0 < p.zones ∧
    (∀ z, 0 < d.regionalVolume z ∧ 0 < d.regionalWeight z) ∧
    (∀ i, 0 < d.volume i ∧ 0 < d.safety i ∧ 0 < d.density i ∧ 0 < d.emptyFactor i ∧ 0 < d.emptyDensity i ∧
      0 < d.truckVolume i ∧ 0 < d.truckWeight i ∧ 0 < d.emptyVolume i ∧ 0 < d.emptyWeightMax i ∧
      0 < p.frequencies i ∧ 0 < p.ltlClasses i ∧ 0 < p.emptyClasses i ∧
      (∃ z : Fin (p.cesClasses i), z.val = 0 ∧ d.cesLow i z = 0 ∧ d.cesHigh i z = 0 ∧ d.cesPrice i z = 0) ∧
      (∀ k, 0 ≤ d.cesLow i k ∧ d.cesLow i k ≤ d.cesHigh i k) ∧
      (∀ k, 0 ≤ d.ltlLow i k ∧ d.ltlLow i k ≤ d.ltlHigh i k) ∧
      (∀ k, 0 ≤ d.emptyLow i k ∧ d.emptyLow i k ≤ d.emptyHigh i k))
  feasible := feasible
  observe := fun _ x => x
  value := objective
  sense := .min

end
end WholeReference
