import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  orders : Nat
  future : Nat
  drivers : Nat
abbrev I (p : Parameter) := Fin p.orders
abbrev N (p : Parameter) := Option (I p)
abbrev T (p : Parameter) := Fin p.future
abbrev K (p : Parameter) := Fin (p.drivers+1)
structure Input (p : Parameter) where
  demand : I p → Nat
  capacity : ℝ
  now : ℝ
  time : T p → ℝ
  transit : N p → N p → ℝ
  service : ℝ
  deadline : ℝ
  busyNow : K p
  busyLater : T p → K p
  -- none represents an infinite/inadmissible future cost.
  predictedCost : T p → K p → Option ℝ
  predictedBusy : T p → T p → K p → ℝ
structure Plan (p : Parameter) where
  routes : Finset (List (I p))
  dispatch : T p → K p
  reserved : T p → K p
abbrev Value (_ : Parameter) := ℝ
structure Journey where
  deliveries : List ℝ
  returnTime : ℝ
private def journey {p : Parameter} (d : Input p) (prev : N p) (elapsed : ℝ) : List (I p) → Journey
  | [] => ⟨[], elapsed + prev.elim 0 (fun _ => d.service) + d.transit prev none⟩
  | i :: rest =>
    let time := elapsed + prev.elim 0 (fun _ => d.service) + d.transit prev (some i)
    let next := journey d (some i) time rest
    ⟨time :: next.deliveries, next.returnTime⟩
private def countRoutes {p : Parameter} (x : Plan p) (f : List (I p) → Prop) : Nat := by
  classical
  exact (x.routes.filter f).card

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.capacity ∧ (∀ i, 0 < d.demand i ∧ (d.demand i : ℝ) ≤ d.capacity) ∧
    (∀ t, d.now < d.time t) ∧ StrictMono d.time ∧ 0 ≤ d.service ∧ (∀ i j, i ≠ j → 0 ≤ d.transit i j) ∧
    (∀ m t k, m ≤ t → 0 ≤ d.predictedBusy m t k) ∧
    (∀ t k, d.predictedBusy t t k = (k.val : ℝ)) ∧ (∀ m t, m ≤ t → d.predictedBusy m t 0 = 0)
  feasible := fun d x =>
    (∀ r ∈ x.routes, r ≠ [] ∧ r.Nodup ∧ ((r.map d.demand).sum : ℝ) ≤ d.capacity ∧
      ∀ a ∈ (journey d none 0 r).deliveries, a ≤ d.deadline) ∧
    x.routes.card + d.busyNow.val ≤ p.drivers ∧ (∀ i, countRoutes x (fun r => i ∈ r) = 1) ∧
    (∀ t, (d.predictedCost t (x.dispatch t)).isSome = true ∧
      countRoutes x (fun r => d.time t - d.now < (journey d none 0 r).returnTime) ≤ (x.reserved t).val ∧
      (∑ m, if m ≤ t then d.predictedBusy m t (x.dispatch m) else 0) ≤
        (p.drivers : ℝ) - (d.busyLater t).val - (x.reserved t).val)
  observe := fun _ x => x
  value := fun d x => (∑ r ∈ x.routes, (journey d none 0 r).deliveries.sum) +
    ∑ t, (d.predictedCost t (x.dispatch t)).getD 0
  sense := .min
end
end WholeReference
