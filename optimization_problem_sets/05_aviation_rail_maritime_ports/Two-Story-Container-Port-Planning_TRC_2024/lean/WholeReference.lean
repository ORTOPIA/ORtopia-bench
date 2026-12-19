import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false

structure Parameter where
  ships : Nat
  berths : Nat
  horizon : Nat
  scenarios : Nat
  patterns : Fin ships → Nat

abbrev Ship (p : Parameter) := Fin p.ships
abbrev Berth (p : Parameter) := Fin p.berths
abbrev Period (p : Parameter) := Fin p.horizon
abbrev Scenario (p : Parameter) := Fin p.scenarios
abbrev Stage (p : Parameter) := Option (Scenario p)
abbrev Pattern {p : Parameter} (i : Ship p) := Fin (p.patterns i)

structure Input (p : Parameter) where
  duration : (i : Ship p) → Pattern i → Nat
  upper : (i : Ship p) → Pattern i → Nat → Nat
  lower : (i : Ship p) → Pattern i → Nat → Nat
  baseArrival : Ship p → Nat
  latest : Ship p → Nat
  desiredStart : Ship p → Nat
  desiredEnd : Ship p → Nat
  arrival : Ship p → Scenario p → Nat
  totalCranes : Nat
  gap : Nat
  periodLimit : Period p → Nat
  yard : Nat
  minimum : Ship p → Nat
  blockCapacity : ℝ
  bigM : ℝ
  load : Ship p → Scenario p → ℝ
  unload : Ship p → Scenario p → ℝ
  probability : Scenario p → ℝ
  deviationCost : Ship p → ℝ
  delayCost : Ship p → ℝ
  dedicatedCost : ℝ
  ownLoadCost : ℝ
  sharedLoadCost : ℝ
  unloadCost : ℝ
  sharedCost : ℝ

-- One chosen index is exactly the indicator array with a single 1 in the
-- paper. Sharing berth across stages enforces the berth link at construction.
structure Plan (p : Parameter) where
  berth : Ship p → Berth p
  pattern : (i : Ship p) → Stage p → Pattern i
  start : Ship p → Stage p → Period p
  dedicated : Ship p → Nat
  early : Ship p → ℝ
  late : Ship p → ℝ
  delay : Ship p → Scenario p → ℝ
  usedDedicated : Ship p → Scenario p → ℝ
  shared : Ship p → Scenario p → ℝ
  loadingBranch : Ship p → Scenario p → Bool

def start {p : Parameter} (x : Plan p) (i : Ship p) (w : Stage p) :=
  (x.start i w).val + 1

def finish {p : Parameter} (d : Input p) (x : Plan p) (i : Ship p) (w : Stage p) :=
  (x.start i w).val + d.duration i (x.pattern i w)

def present {p : Parameter} (d : Input p) (x : Plan p) (i : Ship p) (w : Stage p) (t : Period p) : Bool :=
  decide (start x i w ≤ t.val + 1 ∧ t.val + 1 ≤ finish d x i w)

def cranes {p : Parameter} (d : Input p) (x : Plan p) (w : Stage p) (t : Period p)
    (use : (i : Ship p) → Pattern i → Nat → Nat) : Nat :=
  ∑ i, if present d x i w t then use i (x.pattern i w) (t.val - (x.start i w).val) else 0

noncomputable def yardRows {p : Parameter} (d : Input p) (x : Plan p) (i : Ship p) (s : Scenario p) : Prop :=
  let z := d.blockCapacity
  let m := d.bigM
  let σ : ℝ := x.dedicated i
  let π : ℝ := if x.loadingBranch i s then 1 else 0
  let τ := x.usedDedicated i s
  let shared := x.shared i s
  let diff := d.load i s - z * σ
  m * (π-1) ≤ diff ∧ diff ≤ m * π ∧ 0 ≤ τ ∧ τ ≤ m * π ∧
    τ ≤ σ ∧ σ + m * (π-1) ≤ τ ∧ 0 ≤ shared ∧ shared-1 ≤ diff/z ∧ diff/z ≤ shared

noncomputable def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  (∀ i w, finish d x i w ≤ p.horizon) ∧
  (∀ i, d.baseArrival i ≤ start x i none ∧ finish d x i none ≤ d.latest i) ∧
  (∀ i s, max (d.baseArrival i) (d.arrival i s) ≤ start x i (some s)) ∧
  (∀ w t b, (∑ i, if x.berth i = b ∧ present d x i w t = true then 1 else 0 : Nat) ≤ 1) ∧
  (∀ w t, let u := cranes d x w t d.upper; let l := cranes d x w t d.lower
          u+l ≤ min d.totalCranes (d.periodLimit t) ∧ u ≤ l+d.gap ∧ l ≤ u+d.gap) ∧
  (∀ i, d.minimum i ≤ x.dedicated i) ∧ (∑ i, x.dedicated i) ≤ d.yard ∧
  (∀ i, 0 ≤ x.early i ∧ (d.desiredStart i : ℝ) - start x i none ≤ x.early i ∧
        0 ≤ x.late i ∧ (finish d x i none : ℝ) - d.desiredEnd i ≤ x.late i) ∧
  (∀ i s, 0 ≤ x.delay i s ∧ (finish d x i (some s) : ℝ) - finish d x i none ≤ x.delay i s) ∧
  (∀ i s, yardRows d x i s) ∧
  (∀ s, (∑ i, x.shared i s) ≤ (d.yard : ℝ) - ∑ i, (x.dedicated i : ℝ))

noncomputable def cost {p : Parameter} (d : Input p) (x : Plan p) : ℝ :=
  (∑ i, (d.deviationCost i * (x.early i + x.late i) + d.dedicatedCost * x.dedicated i)) +
    ∑ s, d.probability s * ∑ i,
      (d.delayCost i * x.delay i s +
      (d.ownLoadCost - d.sharedLoadCost) * d.blockCapacity * x.usedDedicated i s +
      (d.sharedLoadCost - d.ownLoadCost) * d.load i s * (if x.loadingBranch i s then 1 else 0) +
      d.ownLoadCost * d.load i s + d.unloadCost * d.unload i s + d.sharedCost * x.shared i s)

abbrev Value (_ : Parameter) := ℝ
noncomputable def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (∀ i a, 0 < d.duration i a) ∧ 0 < d.blockCapacity ∧
    0 ≤ d.bigM ∧ (∀ s, 0 ≤ d.probability s) ∧ (∑ s, d.probability s) = 1
  feasible := feasible
  observe := fun _ x => x
  value := cost
  sense := .min

end WholeReference
