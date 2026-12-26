import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Analysis.Calculus.Deriv.Basic
namespace WholeReference
open MeasureTheory
noncomputable section
abbrev Parameter := Unit
structure Input (_ : Parameter) where
  netDomain : Set ℝ
  nominal : ℝ → ℝ
  noise : Measure ℝ
  cost : ℝ
  target : ℝ
structure Plan (_ : Parameter) where
  subsidy : ℝ
  price : ℝ
  units : ℝ
abbrev Value (_ : Parameter) := ℝ
variable {a : Parameter}
def primitive (d : Input a) : Prop :=
  0 ≤ d.cost ∧ d.cost ∈ d.netDomain ∧ d.nominal d.cost < d.target ∧
  (∀ z ∈ d.netDomain, 0 < d.nominal z) ∧ StrictAntiOn d.nominal d.netDomain ∧
  DifferentiableOn ℝ d.nominal d.netDomain ∧
  DifferentiableOn ℝ (derivWithin d.nominal d.netDomain) d.netDomain ∧
  IsProbabilityMeasure d.noise ∧ Integrable (fun e : ℝ => e) d.noise ∧ (∫ e : ℝ, e ∂d.noise) = 0
def admissible (d : Input a) (r p q : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ p-r ∈ d.netDomain ∧ ∀ᵐ e ∂d.noise, 0 ≤ d.nominal (p-r)+e
def sales (d : Input a) (r p q : ℝ) : ℝ := ∫ e, min q (d.nominal (p-r)+e) ∂d.noise
def profit (d : Input a) (r p q : ℝ) := p * sales d r p q - d.cost*q
def promotion (d : Input a) (x : Plan a) := d.target ≤ sales d x.subsidy x.price x.units
def model (a : Parameter) : ModelJudge.Model (Input a) (Plan a) (Value a) where
  Raw := fun _ => Plan a
  accepts := primitive
  feasible := fun d x => 0 ≤ x.subsidy ∧ admissible d x.subsidy x.price x.units ∧
    promotion d x ∧ ∀ p q, admissible d x.subsidy p q →
      profit d x.subsidy p q ≤ profit d x.subsidy x.price x.units
  observe := fun _ x => x
  value := fun d x => x.subsidy * sales d x.subsidy x.price x.units
  sense := .min
end
end WholeReference
