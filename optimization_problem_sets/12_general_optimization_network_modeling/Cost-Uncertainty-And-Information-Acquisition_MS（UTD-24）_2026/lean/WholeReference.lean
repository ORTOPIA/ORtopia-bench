import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
set_option autoImplicit false
noncomputable section

structure Parameter where
  actions : Nat
  signals : Nat
  recourse : Nat
  policies : Nat
  uncertaintyRows : Nat
  requirements : Nat
abbrev X (p : Parameter) := Fin p.actions
abbrev U (p : Parameter) := Fin p.signals
abbrev Y (p : Parameter) := Fin p.recourse
abbrev K (p : Parameter) := Fin p.policies
abbrev R (p : Parameter) := Fin p.uncertaintyRows
abbrev H (p : Parameter) := Fin p.requirements
structure Input (p : Parameter) where
  allowedX : (X p → Bool) → Prop
  allowedW : (U p → Bool) → Prop
  allowedY : (Y p → Bool) → Prop
  a : R p → U p → ℝ
  b : R p → ℝ
  firstCost : U p → X p → ℝ
  signalCost : U p → U p → ℝ
  recourseCost : U p → Y p → ℝ
  firstUse : H p → X p → ℝ
  signalUse : H p → U p → ℝ
  recourseUse : H p → Y p → ℝ
  capacity : H p → ℝ
  bigM : ℝ
structure Plan (p : Parameter) where
  first : X p → Bool
  acquire : U p → Bool
  recourse : K p → Y p → Bool
  alpha : K p → ℝ
  beta : R p → ℝ
  policyBeta : K p → R p → ℝ
  gamma : K p → U p → ℝ
  activeGamma : K p → U p → ℝ
  weightedFirst : K p → X p → ℝ
  weightedAcquire : K p → U p → ℝ
  weightedRecourse : K p → Y p → ℝ
abbrev Value (_ : Parameter) := ℝ
private def bit (b : Bool) : ℝ := if b then 1 else 0
private def weightRow (v a : ℝ) (b : Bool) : Prop :=
  0 ≤ v ∧ v ≤ bit b ∧ v ≤ a ∧ a - 1 + bit b ≤ v

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => 0 ≤ d.bigM
  feasible := fun d x =>
    d.allowedX x.first ∧ d.allowedW x.acquire ∧ (∀ k, d.allowedY (x.recourse k)) ∧
    (∀ k, 0 ≤ x.alpha k) ∧ (∀ r, 0 ≤ x.beta r) ∧ (∀ k r, 0 ≤ x.policyBeta k r) ∧
    (∑ k, x.alpha k) = 1 ∧
    (∀ i, (∑ r, d.a r i * x.beta r) = ∑ k, x.activeGamma k i) ∧
    (∀ k i, (∑ r, d.a r i * x.policyBeta k r) + x.activeGamma k i =
      (∑ j, d.firstCost i j * x.weightedFirst k j) +
      (∑ j, d.signalCost i j * x.weightedAcquire k j) +
      ∑ j, d.recourseCost i j * x.weightedRecourse k j) ∧
    (∀ k h, (∑ j, d.firstUse h j * bit (x.first j)) +
      (∑ j, d.signalUse h j * bit (x.acquire j)) +
      (∑ j, d.recourseUse h j * bit (x.recourse k j)) ≤ d.capacity h) ∧
    (∀ k j, weightRow (x.weightedFirst k j) (x.alpha k) (x.first j)) ∧
    (∀ k j, weightRow (x.weightedAcquire k j) (x.alpha k) (x.acquire j)) ∧
    (∀ k j, weightRow (x.weightedRecourse k j) (x.alpha k) (x.recourse k j)) ∧
    (∀ k i, let a := bit (x.acquire i)
            let v := x.activeGamma k i
            v ≤ x.gamma k i + d.bigM * (1 - a) ∧ v ≤ d.bigM * a ∧
            -(d.bigM * a) ≤ v ∧ x.gamma k i - d.bigM * (1 - a) ≤ v)
  observe := fun _ x => x
  value := fun d x => (∑ r, d.b r * x.beta r) + ∑ k, ∑ r, d.b r * x.policyBeta k r
  sense := .min
end
end WholeReference
