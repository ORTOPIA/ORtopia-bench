import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

/- Period t is indexed by t.val+1 in equations (1a)--(1k). Each cost
   curve is the supplied ordered polyline, including endpoint ray extension.
   Nonconvex slope sequences are permitted. -/
structure Parameter where
  periods : Nat
  pieces : Fin periods → Nat
abbrev T (p : Parameter) := Fin p.periods
structure Input (p : Parameter) where
  prevOn : Bool
  initialOutput : ℝ
  upTime : Nat
  downTime : Nat
  low : ℝ
  high : ℝ
  normalRamp : ℝ
  switchRamp : ℝ
  fuelLimit : ℝ
  length : ℝ
  startupCost : ℝ
  shutdownCost : ℝ
  fixedCost : T p → ℝ
  price : T p → ℝ
  breakMW : (t : T p) → Fin (p.pieces t + 1) → ℝ
  breakCost : (t : T p) → Fin (p.pieces t + 1) → ℝ
structure Decision (p : Parameter) where
  online : T p → Bool
  startup : T p → Bool
  output : T p → ℝ
structure Raw (p : Parameter) extends Decision p where
  productionCost : T p → ℝ
abbrev Plan := Decision
abbrev Value (_ : Parameter) := ℝ

private def bit (b : Bool) : ℝ := if b then 1 else 0
private def past {p : Parameter} {A : Type} (initial : A) (x : T p → A) (t : T p) (k : Nat) : A :=
  if hk : k ≤ t.val then x ⟨t.val - k, by have := t.isLt; omega⟩ else initial
private def recent {p : Parameter} (x : T p → Bool) (t : T p) (k : Nat) : ℝ :=
  ∑ h : T p, if h.val ≤ t.val ∧ t.val < h.val + k then bit (x h) else 0
private def costGraph {p : Parameter} (d : Input p) (t : T p) (x v : ℝ) : Prop :=
  ∃ k : Fin (p.pieces t), ∃ u : ℝ,
    (k.val = 0 ∨ 0 ≤ u) ∧ (k.val + 1 = p.pieces t ∨ u ≤ 1) ∧
    x = (1-u)*d.breakMW t k.castSucc + u*d.breakMW t k.succ ∧
    v = (1-u)*d.breakCost t k.castSucc + u*d.breakCost t k.succ

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Raw p
  accepts := fun d => 0 < d.length ∧ ∀ t, 0 < p.pieces t ∧
    ∀ k : Fin (p.pieces t), d.breakMW t k.castSucc < d.breakMW t k.succ
  feasible := fun d x =>
    (∑ t, x.output t) ≤ d.fuelLimit ∧ ∀ t,
    let a := bit (x.online t)
    let ap := bit (past d.prevOn x.online t 1)
    let xp := past d.initialOutput x.output t 1
    recent x.startup t d.upTime ≤ a ∧
    recent x.startup t d.downTime ≤ 1 - bit (past d.prevOn x.online t d.downTime) ∧
    a - ap ≤ bit (x.startup t) ∧
    d.low*a ≤ x.output t ∧ x.output t ≤ d.high*a ∧
    x.output t - xp ≤ d.normalRamp*ap + d.switchRamp*(1-ap) ∧
    xp - x.output t ≤ d.normalRamp*a + d.switchRamp*(1-a) ∧
    0 ≤ x.output t ∧ 0 ≤ x.productionCost t ∧
    ∃ y, costGraph d t (x.output t) y ∧ x.productionCost t = d.length*y
  observe := fun _ x => x.toDecision
  value := fun d x => ∑ t, (x.productionCost t + d.fixedCost t*bit (x.online t) +
    d.startupCost*bit (x.startup t) +
    d.shutdownCost*(bit (past d.prevOn x.online t 1) - bit (x.online t) + bit (x.startup t)) -
    d.price t*x.output t)
  sense := .min
end
end WholeReference
