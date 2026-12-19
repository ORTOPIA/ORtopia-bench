import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  groups : Nat
  drones : Nat
  roadInterior : Nat
  customers : Nat

abbrev Group (p : Parameter) := Fin p.groups
abbrev Drone (p : Parameter) := Fin p.drones
abbrev Road (p : Parameter) := Fin (p.roadInterior+2)
abbrev Customer (p : Parameter) := Fin p.customers
abbrev Node (p : Parameter) := Sum (Road p) (Customer p)
def depot (p : Parameter) : Road p := 0
def terminal (p : Parameter) : Road p := Fin.last (p.roadInterior+1)

structure Input (p : Parameter) where
  roadArc : Road p → Road p → Bool
  launch : Road p → Customer p → Bool
  land : Customer p → Road p → Bool
  roadTime : Road p → Road p → ℝ
  airTime : Road p → Customer p → ℝ
  activationCost : ℝ
  drivingCost : ℝ
  flyingCost : ℝ
  waitingCost : ℝ
  demand : Customer p → ℝ
  capacity : ℝ
  due : Customer p → ℝ
  bigM : ℝ

structure Route (p : Parameter) where
  truck : Road p → Road p → Bool
  drone : Drone p → Node p → Node p → Bool
  active : Bool
  clock : Node p → ℝ
  truckOrder : Node p → Nat
  droneOrder : Drone p → Node p → Nat
  late : Customer p → ℝ
  early : Customer p → ℝ

abbrev Plan (p : Parameter) := Group p → Route p
abbrev Value (_ : Parameter) := ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def airArc {p : Parameter} (d : Input p) : Node p → Node p → Bool
  | .inl i, .inl j => d.roadArc i j
  | .inl i, .inr c => d.launch i c
  | .inr c, .inl j => d.land c j
  | .inr _, .inr _ => false

def served {p : Parameter} (r : Route p) (u : Drone p) (c : Customer p) : ℝ :=
  ∑ i : Road p, bit (r.drone u (.inl i) (.inr c))

def legal {p : Parameter} (d : Input p) : Prop :=
  0 ≤ d.activationCost ∧ 0 ≤ d.drivingCost ∧ 0 ≤ d.flyingCost ∧ 0 ≤ d.waitingCost ∧
  d.roadArc (depot p) (terminal p) = true ∧ d.roadTime (depot p) (terminal p) = 0 ∧
  (∀ i, d.roadArc i i = false ∧ d.roadArc i (depot p) = false ∧ d.roadArc (terminal p) i = false) ∧
  (∀ c, d.launch (terminal p) c = false ∧ d.land c (depot p) = false)

def routeOk {p : Parameter} (d : Input p) (r : Route p) : Prop :=
  let o := depot p
  let e := terminal p
  let roadCount : ℝ := p.roadInterior+2
  let total : ℝ := roadCount+p.customers
  (∀ i j, r.truck i j = true → d.roadArc i j = true) ∧
  (∀ u i j, r.drone u i j = true → airArc d i j = true) ∧
  (∑ j, bit (r.truck o j)) = 1 ∧ (∑ i, bit (r.truck i e)) = 1 ∧
  (∀ j, j ≠ o → j ≠ e → (∑ i, bit (r.truck i j)) = (∑ i, bit (r.truck j i)) ∧ (∑ i, bit (r.truck j i)) ≤ 1) ∧
  (∀ u, (∑ j, bit (r.drone u (.inl o) j)) = 1 ∧ (∑ i, bit (r.drone u i (.inl e))) = 1) ∧
  (∀ u j, j ≠ .inl o → j ≠ .inl e → (∑ i, bit (r.drone u i j)) = (∑ i, bit (r.drone u j i)) ∧
    (∑ i, bit (r.drone u j i)) ≤ 1) ∧
  (∀ i u, (∑ c : Customer p, bit (r.drone u (.inl i) (.inr c))) ≤ 1 ∧
    (∑ c : Customer p, bit (r.drone u (.inr c) (.inl i))) ≤ 1) ∧
  (∀ n, 0 ≤ r.clock n ∧ (r.truckOrder n : ℝ) ≤ roadCount ∧ ∀ u, (r.droneOrder u n : ℝ) ≤ total) ∧
  r.clock (.inl o) = 0 ∧
  (∀ i j, d.roadArc i j = true →
    r.clock (.inl i) + d.roadTime i j - d.bigM*(1-bit (r.truck i j)) ≤ r.clock (.inl j) ∧
    (r.truckOrder (.inl i) - r.truckOrder (.inl j) : ℝ) ≤ roadCount*(1-bit (r.truck i j))-1 ∧
    ∀ u, let used := bit (r.drone u (.inl i) (.inl j))
         used ≤ bit (r.truck i j) ∧ r.clock (.inl i) + d.roadTime i j - d.bigM*(1-used) ≤ r.clock (.inl j)) ∧
  (∀ i c u, d.launch i c = true →
    let used := bit (r.drone u (.inl i) (.inr c))
    used ≤ (∑ j, bit (r.truck i j)) ∧ r.clock (.inl i) + d.airTime i c - d.bigM*(1-used) ≤ r.clock (.inr c)) ∧
  (∀ c j u, d.land c j = true →
    let used := bit (r.drone u (.inr c) (.inl j))
    used ≤ (∑ i, bit (r.truck i j)) ∧ r.clock (.inr c) + d.airTime j c - d.bigM*(1-used) ≤ r.clock (.inl j)) ∧
  (∀ i j c u, d.launch i c = true → d.land c j = true →
    r.clock (.inl i) - d.bigM*(2-bit (r.drone u (.inl i) (.inr c))-bit (r.drone u (.inr c) (.inl j))) ≤ r.clock (.inl j)) ∧
  (∀ u i j, airArc d i j = true → (r.droneOrder u i - r.droneOrder u j : ℝ) ≤
    total*(1-bit (r.drone u i j))-1) ∧
  (∑ c, ∑ u, d.demand c * served r u c) ≤ d.capacity ∧ bit (r.truck o e) = 1-bit r.active ∧
  (∀ c u, served r u c ≤ bit r.active) ∧
  (∀ c, 0 ≤ r.late c ∧ 0 ≤ r.early c ∧ r.clock (.inr c) - d.due c*(∑ u, served r u c) = r.late c-r.early c)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := fun d x => (∀ k, routeOk d (x k)) ∧
    ∀ c, (∑ k, ∑ u, served (x k) u c) = 1 ∧
      (∑ k, ∑ u, ∑ j : Road p, bit ((x k).drone u (.inr c) (.inl j))) = 1
  observe := fun _ x => x
  value := fun d x => ∑ k, (d.activationCost * bit (x k).active +
    (∑ i, ∑ j, d.drivingCost * d.roadTime i j * bit ((x k).truck i j)) +
    (∑ i, ∑ c, ∑ u, d.flyingCost*d.airTime i c *
      (bit ((x k).drone u (.inl i) (.inr c)) + bit ((x k).drone u (.inr c) (.inl i)))) +
    ∑ c, d.waitingCost * (x k).late c)
  sense := .min

end
end WholeReference
