import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  nodes : Nat
  periods : Nat
  segments : Nat
abbrev N (p : Parameter) := Fin p.nodes
abbrev T (p : Parameter) := Fin p.periods
abbrev M (p : Parameter) := Fin (p.segments + 1)
structure Input (p : Parameter) where
  period : N p → T p
  parent : N p → Option (N p)
  probability : N p → ℝ
  delta : ℝ
  aheadPrice : T p → ℝ
  realtimePrice : N p → ℝ
  wind : N p → ℝ
  startup : ℝ
  shutdown : ℝ
  chargeCost : ℝ
  dischargeCost : ℝ
  minUp : Nat
  minDown : Nat
  minOutput : ℝ
  maxOutput : ℝ
  runningRamp : ℝ
  switchingRamp : ℝ
  chargeEfficiency : ℝ
  dischargeEfficiency : ℝ
  maxCharge : ℝ
  maxDischarge : ℝ
  minStorage : ℝ
  maxStorage : ℝ
  terminalStorage : Option ℝ
  initialOn : Bool
  initialOutput : ℝ
  powerBreak : M p → ℝ
  costBreak : M p → ℝ
structure Plan (p : Parameter) where
  ahead : T p → ℝ
  realtime : N p → ℝ
  online : N p → Bool
  start : N p → Bool
  output : N p → ℝ
  fuelCost : N p → ℝ
  charge : N p → ℝ
  discharge : N p → ℝ
  storage : N p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def previous {p : Parameter} {α : Type} (d : Input p) (i : N p) (f : N p → α) (initial : α) : α :=
  (d.parent i).elim initial f
private inductive Descendant {p : Parameter} (d : Input p) (i : N p) : N p → Prop
  | self : Descendant d i i
  | step {a b : N p} : Descendant d i a → d.parent b = some a → Descendant d i b
private def isLeaf {p : Parameter} (d : Input p) (i : N p) : Prop := ∀ j, d.parent j ≠ some i
private def pwl {p : Parameter} (d : Input p) (power cost : ℝ) : Prop :=
  ∃ m : Fin p.segments, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
    power = (1-a)*d.powerBreak m.castSucc + a*d.powerBreak m.succ ∧
    cost = (1-a)*d.costBreak m.castSucc + a*d.costBreak m.succ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < p.segments ∧ 0 < d.delta ∧ 0 < d.chargeEfficiency ∧ 0 < d.dischargeEfficiency ∧
    (∀ m : Fin p.segments, d.powerBreak m.castSucc < d.powerBreak m.succ) ∧
    (∀ i, (d.parent i = none ↔ (d.period i).val = 0) ∧ 0 ≤ d.probability i) ∧
    (∀ i j, d.parent j = some i → (d.period j).val = (d.period i).val + 1) ∧
    (∑ i, if d.parent i = none then d.probability i else 0) = 1 ∧
    (∀ i, ¬ isLeaf d i → (∑ j, if d.parent j = some i then d.probability j else 0) = d.probability i)
  feasible := fun d x => (∀ t, 0 ≤ x.ahead t) ∧ ∀ i,
    let now := bit (x.online i)
    let prev := bit (previous d i x.online d.initialOn)
    let active := bit (x.start i)
    let priorOutput := previous d i x.output d.initialOutput
    (∀ k, Descendant d i k → (d.period k).val < (d.period i).val + d.minUp → now-prev ≤ bit (x.online k)) ∧
    (∀ k, Descendant d i k → (d.period k).val < (d.period i).val + d.minDown → prev-now ≤ 1-bit (x.online k)) ∧
    now-prev ≤ active ∧ active ≤ now ∧ active ≤ 1-prev ∧
    d.minOutput * now ≤ x.output i ∧ x.output i ≤ d.maxOutput * now ∧
    x.output i - priorOutput ≤ d.delta * (d.runningRamp * prev + d.switchingRamp * (1-prev)) ∧
    priorOutput - x.output i ≤ d.delta * (d.runningRamp * now + d.switchingRamp * (1-now)) ∧
    x.storage i = previous d i x.storage 0 + d.delta * (d.chargeEfficiency * x.charge i -
      x.discharge i / d.dischargeEfficiency) ∧
    x.ahead (d.period i) + x.realtime i = x.output i + d.wind i - x.charge i + x.discharge i ∧
    pwl d (x.output i) (x.fuelCost i) ∧ 0 ≤ x.realtime i ∧ 0 ≤ x.charge i ∧ x.charge i ≤ d.maxCharge ∧
    0 ≤ x.discharge i ∧ x.discharge i ≤ d.maxDischarge ∧ d.minStorage ≤ x.storage i ∧ x.storage i ≤ d.maxStorage ∧
    (∀ bound, d.terminalStorage = some bound → isLeaf d i → bound ≤ x.storage i) ∧
    0 ≤ x.output i ∧ 0 ≤ x.fuelCost i
  observe := fun _ x => x
  value := fun d x => (∑ t, d.delta * d.aheadPrice t * x.ahead t) + ∑ i,
    d.probability i * (d.delta * d.realtimePrice i * x.realtime i - d.startup * bit (x.start i) -
      d.shutdown * (bit (previous d i x.online d.initialOn) - bit (x.online i) + bit (x.start i)) -
      x.fuelCost i - d.delta * d.chargeCost * x.charge i - d.delta * d.dischargeCost * x.discharge i)
  sense := .max
end
end WholeReference
