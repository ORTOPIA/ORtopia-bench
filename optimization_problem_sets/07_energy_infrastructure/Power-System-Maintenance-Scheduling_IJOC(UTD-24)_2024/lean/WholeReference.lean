import ModelJudge
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false

structure Parameter where
  maintained : Nat
  others : Nat
  extraPeriods : Nat
  scenarios : Nat
  reliabilityCuts : Nat
  costCuts : Nat

abbrev Period (p : Parameter) := Fin (p.extraPeriods+1)
abbrev Choice (p : Parameter) := Fin (p.extraPeriods+2)
abbrev Component (p : Parameter) := Fin p.maintained
abbrev Schedule (p : Parameter) := Component p → Choice p
abbrev UnitId (p : Parameter) := Sum (Component p) (Fin p.others)
abbrev Scenario (p : Parameter) := Fin p.scenarios
structure Input (p : Parameter) where
  probability : Scenario p → ℝ
  cost : Scenario p → Component p → Choice p → ℝ
  lower : Scenario p → ℝ
  alpha : ℝ
  generator : UnitId p → Bool
  failure : UnitId p → Period p → ℝ
  reliabilityEvent : Nat → Nat → Bool
  bad : Finset (Schedule p)
  cover : Fin p.reliabilityCuts → Schedule p
  extended : Fin p.reliabilityCuts → Bool
  assignCoef : Fin p.costCuts → Component p → Choice p → ℝ
  recourseCoef : Fin p.costCuts → Scenario p → ℝ
  constant : Fin p.costCuts → ℝ

structure Plan (p : Parameter) where
  schedule : Schedule p
  recourse : Scenario p → ℝ

abbrev Value (_ : Parameter) := ℝ

def evaluationPeriod {p : Parameter} (s : Schedule p) : UnitId p → Period p
  | .inl h => ⟨min (s h).val p.extraPeriods, Nat.lt_succ_of_le (min_le_right _ _)⟩
  | .inr _ => Fin.last p.extraPeriods

def reliability {p : Parameter} (d : Input p) (s : Schedule p) : ℝ :=
  ∑ failed : Finset (UnitId p),
    if d.reliabilityEvent (failed.filter fun h => d.generator h = true).card
      (failed.filter fun h => d.generator h = false).card then
      ∏ h, if h ∈ failed then d.failure h (evaluationPeriod s h) else 1-d.failure h (evaluationPeriod s h)
    else 0

def legal {p : Parameter} (d : Input p) : Prop :=
  (∀ k, 0 ≤ d.probability k) ∧ (∑ k, d.probability k) = 1 ∧ 0 ≤ d.alpha ∧ d.alpha ≤ 1 ∧
  (∀ h t, 0 ≤ d.failure h t ∧ d.failure h t ≤ 1) ∧
  (∀ s, s ∈ d.bad ↔ reliability d s < 1-d.alpha) ∧ (∀ j, d.cover j ∈ d.bad)

def feasible {p : Parameter} (d : Input p) (x : Plan p) : Prop :=
  x.schedule ∉ d.bad ∧
  (∀ j, ∃ h, if d.extended j then x.schedule h < d.cover j h else x.schedule h ≠ d.cover j h) ∧
  (∀ k, d.lower k ≤ x.recourse k) ∧
  (∀ r, d.constant r + (∑ h, d.assignCoef r h (x.schedule h)) ≤ ∑ k, d.recourseCoef r k * x.recourse k)

def model (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := legal
  feasible := feasible
  observe := fun _ x => x
  value := fun d x => ∑ k, d.probability k * ((∑ h, d.cost k h (x.schedule h)) + x.recourse k)
  sense := .min

end
end WholeReference
