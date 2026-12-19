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
  frequencies : Nat
  zones : Nat
  resources : Nat
  ltlClasses : Nat
  cesClasses : Nat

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
  frequency : Fin p.frequencies → Nat
  directCost : Supplier p → ℝ
  dispatchCost : ℝ
  returnRate : Supplier p → ℝ
  inboundRate : Supplier p → ℝ
  returnUnits : Supplier p → Fin p.frequencies → ℝ
  inboundUnits : Supplier p → Fin p.frequencies → ℝ
  minQuantity : ℝ
  minLtlWeight : ℝ
  gateCapacity : ℝ
  workshopCapacity : ℝ
  resourceUse : Fin p.resources → Supplier p → ℝ
  resourceCapacity : Fin p.resources → ℝ
  zoneShare : Supplier p → Fin p.zones → ℝ
  truckVolume : ℝ
  truckWeight : ℝ
  cesLimit : ℝ
  ltlLow : Supplier p → Fin p.ltlClasses → ℝ
  ltlHigh : Supplier p → Fin p.ltlClasses → ℝ
  ltlPrice : Supplier p → Fin p.ltlClasses → ℝ
  cesLow : Fin p.cesClasses → ℝ
  cesHigh : Fin p.cesClasses → ℝ
  cesPrice : Fin p.cesClasses → ℝ

structure Plan (p : Parameter) where
  mode : Supplier p → Mode
  dispatch : Supplier p → Day p → Mode → Bool
  quantity : Supplier p → Day p → Mode → ℝ
  initial : Supplier p → ℝ
  stock : Supplier p → Day p → ℝ
  exceptional : Supplier p → Bool
  delivery : Supplier p → Day p → Bool
  frequency : Supplier p → Fin p.frequencies
  trucks : Supplier p → Day p → Nat
  emptyTrucks : Supplier p → Day p → Nat
  ltlTrucks : Day p → Fin p.zones → Nat
  freightClass : Supplier p → Day p → Fin p.ltlClasses
  emptyClass : Supplier p → Day p → Fin p.ltlClasses
  cesClass : Supplier p → Day p → Fin p.cesClasses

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
    (if m = ltl then bit (x.dispatch i j m) / days p else (d.minQuantity / d.volume i) * bit (x.dispatch i j m)) ≤ x.quantity i j m) ∧
  d.volume i * x.quantity i j ftl ≤ d.truckVolume * x.trucks i j ∧
  weight d x i j ftl ≤ d.truckWeight * x.trucks i j ∧
  d.emptyFactor i * d.volume i * x.quantity i j ftl ≤ d.truckVolume * x.emptyTrucks i j ∧
  emptyWeight d x i j ftl ≤ d.truckWeight * x.emptyTrucks i j ∧
  weight d x i j ces ≤ d.cesLimit ∧ d.minLtlWeight * bit (x.dispatch i j ltl) ≤ weight d x i j ltl ∧
  d.ltlLow i (x.freightClass i j) ≤ weight d x i j ltl ∧ weight d x i j ltl ≤ d.ltlHigh i (x.freightClass i j) ∧
  d.ltlLow i (x.emptyClass i j) ≤ emptyWeight d x i j ltl ∧ emptyWeight d x i j ltl ≤ d.ltlHigh i (x.emptyClass i j) ∧
  d.cesLow (x.cesClass i j) ≤ weight d x i j ces ∧ weight d x i j ces ≤ d.cesHigh (x.cesClass i j) ∧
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
  (∑ j, bit (x.delivery i j)) = d.frequency (x.frequency i) ∧
  (1-flag ≤ ∑ j : Day p, if j.val < half then ∑ m, bit (x.dispatch i j m) else 0) ∧
  (1-flag ≤ ∑ j : Day p, if half ≤ j.val then ∑ m, bit (x.dispatch i j m) else 0) ∧
  (1 ≤ ∑ j, bit (x.dispatch i j (x.mode i)))

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i j, shipping d x i j) ∧ (∀ i, supplierOk d x i) ∧
  (∀ j, ((∑ i, (x.trucks i j : ℝ)) + ∑ z, (x.ltlTrucks j z : ℝ)) ≤ d.gateCapacity ∧
    (∑ i, bit (x.dispatch i j ces)) ≤ d.workshopCapacity) ∧
  (∀ h j, (∑ i, d.resourceUse h i * d.volume i * x.stock i j) ≤ d.resourceCapacity h) ∧
  (∀ j z, (∑ i, d.zoneShare i z * d.volume i * x.quantity i j ltl) ≤ d.truckVolume * x.ltlTrucks j z ∧
    (∑ i, d.zoneShare i z * weight d x i j ltl) ≤ d.truckWeight * x.ltlTrucks j z)

def objective {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  (∑ i, ∑ j, (d.directCost i * (x.trucks i j + x.emptyTrucks i j : ℝ) + d.cesPrice (x.cesClass i j) +
    d.ltlPrice i (x.freightClass i j) * weight d x i j ltl +
    d.ltlPrice i (x.emptyClass i j) * emptyWeight d x i j ltl + d.dispatchCost * ∑ m, bit (x.dispatch i j m))) +
  days p * ∑ i, (d.returnRate i * d.returnUnits i (x.frequency i) + d.inboundRate i * d.inboundUnits i (x.frequency i))

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ i, 0 < d.volume i) ∧ (∀ k, d.cesLow k = 0 → d.cesHigh k = 0 → d.cesPrice k = 0)
  feasible := feasible
  observe := fun _ x => x
  value := objective
  sense := .min

end
end WholeReference
