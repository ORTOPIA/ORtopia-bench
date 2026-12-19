import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  periods : Nat
  lines : Nat
abbrev T (p : Parameter) := Fin p.periods
abbrev N (p : Parameter) := Fin p.lines
structure Input (p : Parameter) where
  allowed : (T p → ℝ) → (T p → ℝ) → Prop
  bill : (T p → ℝ) → (T p → ℝ) → ℝ
  chargeCap : T p → ℝ
  dischargeCap : T p → ℝ
  high : ℝ
  low : ℝ
  initialHigh : ℝ
  initialLow : ℝ
  terminalInitialHigh : ℝ
  terminalInitialLow : ℝ
  chargeEfficiency : ℝ
  dischargeEfficiency : ℝ
  delta : ℝ
  runningBudget : ℝ
  terminalBudget : ℝ
  runningWindow : ℝ
  terminalWindow : ℝ
  drive : T p → ℝ
  slope : N p → ℝ
  intercept : N p → ℝ
structure Dual (p : Parameter) where
  level : T p → ℝ
  window : T p → ℝ
  prefixLevel : T p → T p → ℝ
  prefixWindow : T p → T p → ℝ
structure Plan (p : Parameter) where
  baseline : T p → ℝ
  regulation : T p → ℝ
  lossMargin : T p → ℝ
  terminalCost : ℝ
  upper : Dual p
  lower : Dual p
abbrev Value (_ : Parameter) := ℝ
private def nonnegative {p : Parameter} (v : Dual p) : Prop :=
  (∀ t, 0 ≤ v.level t ∧ 0 ≤ v.window t) ∧ (∀ k l, 0 ≤ v.prefixLevel k l ∧ 0 ≤ v.prefixWindow k l)
private def segmentSum {p : Parameter} (f : T p → ℝ) (a k : T p) (span : ℝ) : ℝ := by
  classical
  exact ∑ i, if a ≤ i ∧ i ≤ k ∧ (i.val : ℝ) ≤ a.val + span - 1 then f i else 0
private def endSum {p : Parameter} (f : T p → ℝ) (a : T p) (span : ℝ) : ℝ := by
  classical
  exact ∑ i, if a ≤ i ∧ (i.val : ℝ) ≤ a.val + span - 1 then f i else 0
private def prefixNet {p : Parameter} (d : Input p) (x : Plan p) (v : Dual p) (k : T p) (sign : ℝ) : ℝ :=
  ∑ l, if l ≤ k then d.delta * (d.chargeEfficiency * x.baseline l + sign * v.prefixLevel k l - d.drive l) +
    sign * d.runningBudget * v.prefixWindow k l else 0
private def terminalNet {p : Parameter} (d : Input p) (x : Plan p) (v : Dual p) (sign : ℝ) : ℝ :=
  ∑ l, (d.delta * (d.chargeEfficiency * x.baseline l + sign * v.level l - d.drive l) +
    sign * d.terminalBudget * v.window l)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 < d.delta ∧ 0 < d.chargeEfficiency ∧ 0 < d.dischargeEfficiency ∧
    0 < 1 / d.dischargeEfficiency - d.chargeEfficiency ∧
    (∃ w : Nat, 0 < w ∧ d.runningWindow = d.delta * w) ∧
    (∃ w : Nat, 0 < w ∧ d.terminalWindow = d.delta * w)
  feasible := fun d x =>
    d.allowed x.baseline x.regulation ∧ nonnegative x.upper ∧ nonnegative x.lower ∧
    (∀ k, 0 ≤ x.lossMargin k ∧ x.regulation k + x.baseline k ≤ d.chargeCap k ∧
      x.regulation k - x.baseline k ≤ d.dischargeCap k ∧
      d.chargeEfficiency * x.regulation k ≤ x.lossMargin k ∧
      x.regulation k / d.dischargeEfficiency - (1/d.dischargeEfficiency - d.chargeEfficiency) * x.baseline k ≤ x.lossMargin k) ∧
    0 ≤ d.high - d.initialHigh ∧ d.low - d.initialLow ≤ 0 ∧
    (∀ k, prefixNet d x x.upper k 1 ≤ d.high - d.initialHigh ∧
      d.low - d.initialLow ≤ prefixNet d x x.lower k (-1)) ∧
    (∀ n, (0 < d.slope n → terminalNet d x x.upper 1 ≤
       (x.terminalCost - d.intercept n) / d.slope n - d.terminalInitialHigh) ∧
      (d.slope n < 0 → (x.terminalCost - d.intercept n) / d.slope n - d.terminalInitialLow ≤
        terminalNet d x x.lower (-1)) ∧ (d.slope n = 0 → d.intercept n ≤ x.terminalCost)) ∧
    (∀ k l, l ≤ k →
      d.chargeEfficiency * x.regulation l ≤ x.upper.prefixLevel k l +
        segmentSum (x.upper.prefixWindow k) l k (d.runningWindow/d.delta) ∧
      x.lossMargin l ≤ x.lower.prefixLevel k l + segmentSum (x.lower.prefixWindow k) l k (d.runningWindow/d.delta)) ∧
    (∀ k, d.chargeEfficiency * x.regulation k ≤ x.upper.level k + endSum x.upper.window k (d.terminalWindow/d.delta) ∧
      x.lossMargin k ≤ x.lower.level k + endSum x.lower.window k (d.terminalWindow/d.delta))
  observe := fun _ x => x
  value := fun d x => d.bill x.baseline x.regulation + x.terminalCost
  sense := .min
end
end WholeReference
