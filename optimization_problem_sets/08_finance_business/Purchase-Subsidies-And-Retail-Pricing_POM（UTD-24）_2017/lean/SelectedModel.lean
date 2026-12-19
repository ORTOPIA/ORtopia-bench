import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.Stieltjes

namespace SubsidyEconomicResponse
open MeasureTheory
noncomputable section

/- Selects the uncapped expected-profit formulation (1). At r>c it demands
an attained maximum, so a nonexistent response cannot create a sponsor plan.
General bounded price-dependent demand and the explicitly stated uniform
submission family are separate input scopes of this same formulation. -/
inductive Scope | boundedDemand | uniformDescription
structure Input where
  cost : ℝ
  budget : ℝ
  low : ℝ
  high : ℝ
  demand : ℝ → Measure ℝ
structure Plan where
  subsidy : ℝ
  price : ℝ
  quantity : ℝ
private def sales (d : Input) (p q : ℝ) := ∫ x, min q x ∂(d.demand p)
private def profit (d : Input) (r p q : ℝ) := p*sales d p q-(d.cost-r)*q
private def domain (d : Input) (p q : ℝ) := d.low ≤ p ∧ p ≤ d.high ∧ 0 ≤ q
private def maximizing (d : Input) (r p q : ℝ) : Prop :=
  domain d p q ∧ ∀ p' q', domain d p' q' → profit d r p' q' ≤ profit d r p q
private def general (d : Input) : Prop :=
  0 ≤ d.budget ∧ d.low ≤ d.high ∧ ∀ p ∈ Set.Icc d.low d.high,
    IsProbabilityMeasure (d.demand p) ∧ ∃ u : ℝ, 0 ≤ u ∧ ∀ᵐ x ∂(d.demand p), x ∈ Set.Icc 0 u
private def concrete (d : Input) : Prop :=
  0 < d.cost ∧ d.cost < d.low ∧ ∃ a b : ℝ, 0 < b ∧ b*d.high<a ∧
    ∀ p ∈ Set.Icc d.low d.high, ∀ z : ℝ, ((d.demand p) (Set.Iic z)).toReal =
      max 0 (min 1 (z/(a-b*p)))
def model (scope : Scope) : ModelJudge.Model Input Plan ℝ where
  Raw := fun _ => Plan
  accepts := fun d => general d ∧ (match scope with | .boundedDemand => True | .uniformDescription => concrete d)
  feasible := fun d x => 0 ≤ x.subsidy ∧ x.subsidy*x.quantity ≤ d.budget ∧
    maximizing d x.subsidy x.price x.quantity ∧
    ∀ p q, maximizing d x.subsidy p q → x.price ≤ p ∧ (p=x.price → x.quantity ≤ q)
  observe := fun _ x => x
  value := fun d x => sales d x.price x.quantity
  sense := .max
end
end SubsidyEconomicResponse
