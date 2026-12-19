import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  customers : Nat
  periods : Nat
  vehicles : Nat
  scenarios : Nat
abbrev I (p : Parameter) := Fin p.customers
abbrev N (p : Parameter) := Fin (p.customers + 1)
abbrev T (p : Parameter) := Fin p.periods
abbrev K (p : Parameter) := Fin p.vehicles
abbrev S (p : Parameter) := Fin p.scenarios
abbrev Edge (p : Parameter) := {e : N p × N p // e.1 < e.2}
structure Input (p : Parameter) where
  probability : S p → ℝ
  demand : I p → T p → S p → ℝ
  productionCap : ℝ
  vehicleCap : ℝ
  storageCap : N p → ℝ
  initialStock : N p → ℝ
  productionCost : ℝ
  setupCost : ℝ
  travelCost : Edge p → ℝ
  holdingCost : N p → ℝ
  shortageCost : I p → ℝ
structure Plan (p : Parameter) where
  setup : T p → Bool
  visited : N p → K p → T p → Bool
  passes : Edge p → K p → T p → Nat
  production : T p → S p → ℝ
  inventory : N p → T p → S p → ℝ
  delivered : I p → K p → T p → S p → ℝ
  shortfall : I p → T p → S p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def remaining {p : Parameter} (d : Input p) (i : I p) (t : T p) (s : S p) : ℝ :=
  ∑ u, if t ≤ u then d.demand i u s else 0
private def previous {p : Parameter} (d : Input p) (x : Plan p) (i : N p) (t : T p) (s : S p) : ℝ :=
  if t.val = 0 then d.initialStock i else x.inventory i ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le ..) t.isLt⟩ s
private def prefixWeight {p : Parameter} (x : Plan p) (k : K p) (j : I p) (t : T p) : ℝ :=
  ∑ i : I p, if i ≤ j then (2 : ℝ)^(j.val-i.val) * bit (x.visited i.succ k t) else 0

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ s, 0 ≤ d.probability s) ∧ (∑ s, d.probability s) = 1 ∧
    (∀ i t s, 0 ≤ d.demand i t s) ∧ 0 ≤ d.setupCost ∧ 0 ≤ d.productionCost ∧
    (∀ e, 0 ≤ d.travelCost e) ∧ (∀ i, 0 ≤ d.holdingCost i) ∧ (∀ i, 0 ≤ d.shortageCost i)
  feasible := fun d x =>
    (∀ t s, previous d x 0 t s + x.production t s = (∑ i, ∑ k, x.delivered i k t s) + x.inventory 0 t s ∧
      x.inventory 0 t s ≤ d.storageCap 0 ∧ 0 ≤ x.production t s ∧
      x.production t s ≤ min d.productionCap (∑ i, remaining d i t s) * bit (x.setup t)) ∧
    (∀ i t s, previous d x i.succ t s + (∑ k, x.delivered i k t s) + x.shortfall i t s =
      d.demand i t s + x.inventory i.succ t s ∧ x.inventory i.succ t s + d.demand i t s ≤ d.storageCap i.succ ∧
      0 ≤ x.shortfall i t s) ∧
    (∀ i t s, 0 ≤ x.inventory i t s) ∧
    (∀ k t s, (∑ i, x.delivered i k t s) ≤ d.vehicleCap * bit (x.visited 0 k t)) ∧
    (∀ i k t s, 0 ≤ x.delivered i k t s ∧ x.delivered i k t s ≤
      min (min (d.storageCap i.succ) d.vehicleCap) (remaining d i t s) * bit (x.visited i.succ k t)) ∧
    (∀ i : I p, ∀ t, (∑ k, bit (x.visited i.succ k t)) ≤ 1) ∧
    (∀ i k t, (∑ e : Edge p, if e.val.1 = i ∨ e.val.2 = i then (x.passes e k t : ℝ) else 0) =
      2 * bit (x.visited i k t)) ∧
    (∀ (group : Finset (N p)) j k t, 0 ∉ group → 2 ≤ group.card → j ∈ group →
      (∑ e : Edge p, if e.val.1 ∈ group ∧ e.val.2 ∈ group then (x.passes e k t : ℝ) else 0) ≤
      (∑ i ∈ group, bit (x.visited i k t)) - bit (x.visited j k t)) ∧
    (∀ i : I p, ∀ k t, bit (x.visited i.succ k t) ≤ bit (x.visited 0 k t)) ∧
    (∀ e k t, ((x.passes e k t : Nat) ≤ if e.val.1 = 0 then 2 else 1) ∧ (e.val.1 ≠ 0 →
      (x.passes e k t : ℝ) ≤ bit (x.visited e.val.1 k t) ∧ (x.passes e k t : ℝ) ≤ bit (x.visited e.val.2 k t))) ∧
    (∀ k l : K p, l.val = k.val + 1 → ∀ t, bit (x.visited 0 l t) ≤ bit (x.visited 0 k t) ∧
      ∀ j : I p, prefixWeight x l j t ≤ prefixWeight x k j t)
  observe := fun _ x => x
  value := fun d x => (∑ t, (d.setupCost * bit (x.setup t) +
    ∑ e, ∑ k, d.travelCost e * (x.passes e k t : ℝ))) +
    ∑ t, ∑ s, d.probability s * (d.productionCost * x.production t s +
      (∑ i, d.holdingCost i * x.inventory i t s) + ∑ i, d.shortageCost i * x.shortfall i t s)
  sense := .min
end
end WholeReference
