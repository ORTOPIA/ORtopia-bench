import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  centers : Nat
  suppliers : Nat
  groups : Nat
  finalDay : Nat
  firstEnd : Nat
  known : Nat
  scenarios : Nat
  newRequests : Fin scenarios → Nat
abbrev L (p : Parameter) := Fin p.centers
abbrev S (p : Parameter) := Fin p.suppliers
abbrev G (p : Parameter) := Fin p.groups
abbrev T (p : Parameter) := Fin (p.finalDay+1)
abbrev O (p : Parameter) := Fin p.scenarios
structure Demand (p : Parameter) (n : Nat) where
  compatibleCenter : Fin n → L p → Bool
  compatibleSupplier : Fin n → S p → Bool
  dockingCost : Fin n → T p → ℝ
  unfilledCost : Fin n → ℝ
  shippingCost : Fin n → S p → ℝ
structure Allocation (p : Parameter) (n : Nat) where
  dock : Fin n → L p → T p → Bool
  ship : Fin n → S p → Bool
structure Input (p : Parameter) where
  known : Demand p p.known
  future : (w : O p) → Demand p (p.newRequests w)
  member : G p → L p → Bool
  limited : G p → T p → Bool
  throughput : G p → T p → Nat
  freeRows : L p → Nat
  capacity : L p → Nat
  inventory : S p → Nat
  buildCost : L p → ℝ
  alpha : ℝ
structure Plan (p : Parameter) where
  build : L p → Nat
  known : Allocation p p.known
  future : (w : O p) → Allocation p (p.newRequests w)
  freeRows : L p → ℝ
  inventory : S p → ℝ
  throughput : G p → T p → ℝ
  scenarioCost : O p → ℝ
  excess : O p → ℝ
  threshold : ℝ
  tailCost : ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def summed {p : Parameter} {n : Nat} (a : Allocation p n) (i : Fin n) :=
  ∑ l, ∑ t, bit (a.dock i l t)
private def allowed {p : Parameter} {n : Nat} (d : Demand p n) (a : Allocation p n) : Prop :=
  ∀ i, summed a i ≤ 1 ∧ summed a i = (∑ s, bit (a.ship i s)) ∧
    (∀ l t, d.compatibleCenter i l = false → a.dock i l t = false) ∧
    (∀ s, d.compatibleSupplier i s = false → a.ship i s = false)
private def groupUse {p : Parameter} {n : Nat} (d : Input p) (a : Allocation p n) (g : G p) (t : T p) :=
  ∑ i, ∑ l, if d.member g l then bit (a.dock i l t) else 0
private def cost {p : Parameter} {n : Nat} (d : Demand p n) (a : Allocation p n) :=
  ∑ i, ((∑ l, ∑ t, d.dockingCost i t*bit (a.dock i l t)) +
    d.unfilledCost i*(1-summed a i) + ∑ s, d.shippingCost i s * bit (a.ship i s))
private def validCost {p : Parameter} {n : Nat} (d : Demand p n) :=
  ∀ i, 0 ≤ d.unfilledCost i ∧ (∀ t, 0 ≤ d.dockingCost i t) ∧ (∀ s, 0 ≤ d.shippingCost i s)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => p.firstEnd ≤ p.finalDay ∧ 0 < p.scenarios ∧ 0 ≤ d.alpha ∧ d.alpha < 1 ∧
    validCost d.known ∧ (∀ w, validCost (d.future w))
  feasible := fun d x =>
    allowed d.known x.known ∧
    (∀ l, (∑ i : Fin p.known, ∑ t : T p, if t.val ≤ p.firstEnd then bit (x.known.dock i l t) else 0) ≤ (d.freeRows l : ℝ) ∧
      x.freeRows l = (d.freeRows l : ℝ) + (x.build l : ℝ) - ∑ i, ∑ t, bit (x.known.dock i l t) ∧
      d.freeRows l+x.build l ≤ d.capacity l ∧ 0 ≤ x.freeRows l) ∧
    (∀ s, x.inventory s = (d.inventory s : ℝ) - ∑ i, bit (x.known.ship i s) ∧ 0 ≤ x.inventory s) ∧
    (∀ g t, (d.limited g t = true → t.val ≤ p.firstEnd → groupUse d x.known g t ≤ (d.throughput g t : ℝ)) ∧
      (if d.limited g t && decide (p.firstEnd < t.val) then
        x.throughput g t = (d.throughput g t : ℝ) - groupUse d x.known g t ∧ 0 ≤ x.throughput g t
       else x.throughput g t = 0)) ∧
    (∀ w, let a := x.future w
          allowed (d.future w) a ∧ (∀ i l t, t.val ≤ p.firstEnd → a.dock i l t = false) ∧
          (∀ g t, d.limited g t = true → p.firstEnd < t.val → groupUse d a g t ≤ x.throughput g t) ∧
          (∀ l, (∑ i, ∑ t, bit (a.dock i l t)) ≤ x.freeRows l) ∧
          (∀ s, (∑ i, bit (a.ship i s)) ≤ x.inventory s) ∧
          0 ≤ x.scenarioCost w ∧ x.scenarioCost w = cost (d.future w) a ∧
          x.scenarioCost w-x.threshold ≤ x.excess w ∧ 0 ≤ x.excess w) ∧
    x.tailCost = x.threshold + (∑ w, x.excess w) / ((1-d.alpha)*(p.scenarios : ℝ))
  observe := fun _ x => x
  value := fun d x => cost d.known x.known + (∑ l, d.buildCost l*(x.build l : ℝ)) + x.tailCost
  sense := .min
end
end WholeReference
