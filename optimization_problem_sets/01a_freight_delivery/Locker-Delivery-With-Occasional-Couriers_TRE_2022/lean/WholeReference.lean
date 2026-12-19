import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  homes : Nat
  lockers : Nat
  collectors : Nat

abbrev Node (n : Nat) := Option (Fin n)
abbrev Arcs (n : Nat) (α : Type) := Node n → Node n → α
structure Fleet (n : Nat) where
  used : Arcs n Bool
  load : Arcs n ℝ
  visit : Fin n → Bool

structure Input (p : Parameter) where
  homeDemand : Fin p.homes → ℝ
  collectDemand : Fin p.collectors → ℝ
  pickup : Fin p.collectors → Node p.lockers
  willing : Fin p.homes → Fin p.collectors → Bool
  compensation : Fin p.homes → Fin p.collectors → ℝ
  storage : Fin p.lockers → ℝ
  professionalCapacity : ℝ
  supplyCapacity : ℝ
  localCapacity : Fin p.lockers → ℝ
  professionalCost : Arcs p.homes ℝ
  supplyCost : Arcs p.lockers ℝ
  localCost : Fin p.lockers → Arcs p.homes ℝ

structure Plan (p : Parameter) where
  professional : Fleet p.homes
  supply : Fleet p.lockers
  localFleet : Fin p.lockers → Fleet p.homes
  occasional : Fin p.homes → Fin p.collectors → Bool

abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0

def legal {p : Parameter} (d : Input p) : Prop :=
  (∀ i, 0 < d.homeDemand i) ∧ (∀ k, 0 < d.collectDemand k) ∧
  (∀ i j, i ≠ j → 0 ≤ d.professionalCost i j) ∧
  (∀ i j, i ≠ j → 0 ≤ d.supplyCost i j) ∧ (∀ l i j, i ≠ j → 0 ≤ d.localCost l i j)

def loadDemand {p : Parameter} (d : Input p) (x : Plan p) (l : Fin p.lockers) : ℝ :=
  (∑ k, if d.pickup k = some l then
    d.collectDemand k + ∑ c, d.homeDemand c * bit (x.occasional c k) else 0) +
  ∑ c, d.homeDemand c * bit ((x.localFleet l).visit c)

def fleetOk {n : Nat} (f : Fleet n) (capacity : ℝ) (drop : Fin n → ℝ) : Prop :=
  (∀ i, f.used i i = false ∧ f.load i i = 0) ∧
  (∀ i, (∑ j, bit (f.used (some i) j)) = bit (f.visit i) ∧
    (∑ j, bit (f.used j (some i))) = bit (f.visit i)) ∧
  (∑ j : Fin n, bit (f.used none (some j))) = (∑ j : Fin n, bit (f.used (some j) none)) ∧
  (∀ i, (∑ j, (f.load j (some i) - f.load (some i) j)) = drop i) ∧
  (∑ i : Fin n, (f.load (some i) none - f.load none (some i))) = -(∑ i, drop i) ∧
  (∀ i j, i ≠ j → 0 ≤ f.load i j ∧ f.load i j ≤ capacity * bit (f.used i j)) ∧
  (∀ i, f.load (some i) none = 0)

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ c k, x.occasional c k = true → d.willing c k = true) ∧
  (∀ c, bit (x.professional.visit c) + (∑ k, bit (x.occasional c k)) +
    (∑ l, bit ((x.localFleet l).visit c)) = 1) ∧
  (∀ k, (∑ c, bit (x.occasional c k)) ≤ 1) ∧
  (∀ l, loadDemand d x l ≤ d.storage l * bit (x.supply.visit l)) ∧
  fleetOk x.professional d.professionalCapacity (fun c => d.homeDemand c * bit (x.professional.visit c)) ∧
  fleetOk x.supply d.supplyCapacity (loadDemand d x) ∧
  (∀ l, fleetOk (x.localFleet l) (d.localCapacity l) (fun c => d.homeDemand c * bit ((x.localFleet l).visit c)))

def fleetCost {n : Nat} (f : Fleet n) (c : Arcs n ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * bit (f.used i j)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => fleetCost x.supply d.supplyCost + fleetCost x.professional d.professionalCost +
    (∑ l, fleetCost (x.localFleet l) (d.localCost l)) +
    (∑ c, ∑ k, d.compensation c k * bit (x.occasional c k))
  sense := .min

end
end WholeReference
