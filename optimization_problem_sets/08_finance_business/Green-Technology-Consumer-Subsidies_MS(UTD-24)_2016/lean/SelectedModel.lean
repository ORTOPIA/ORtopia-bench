import ModelJudge
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace ConsumerSubsidyScopes
open MeasureTheory
noncomputable section
/- The operative model is (1)–(2). Quantity and price domains are explicit
parameters of this comparison because (1) prints neither. Theorem 1's
strict curvature premise (9) may be selected on its defined interior. Its
optimality equations (10)–(11) are not constraints on arbitrary plans. -/
inductive Quantity | signed | nonnegative
inductive Price | signed | nonnegative
inductive Regularity | operative | theoremOneInterior
structure Input where
  nominal : ℝ → ℝ
  noise : Measure ℝ
  density : ℝ → ℝ
  cost : ℝ
  target : ℝ
structure Plan where
  subsidy : ℝ
  price : ℝ
  units : ℝ
private def permitPrice (s : Price) (v : ℝ) := match s with | .signed => True | .nonnegative => 0≤v
private def permitQuantity (s : Quantity) (v : ℝ) := match s with | .signed => True | .nonnegative => 0≤v
private def sales (d : Input) (r p q : ℝ) : ℝ :=
  ∫ e, min q (d.nominal (p-r)+e) ∂d.noise
private def supplier (d : Input) (r p q : ℝ) := p*sales d r p q-d.cost*q
private def primitive (d : Input) : Prop :=
  IsProbabilityMeasure d.noise ∧ Integrable (fun e : ℝ => e) d.noise ∧
  (∫ e : ℝ, e ∂d.noise)=0 ∧ (∀ z, 0<d.nominal z) ∧ StrictAnti d.nominal ∧
  Differentiable ℝ d.nominal ∧ Differentiable ℝ (deriv d.nominal) ∧ d.nominal d.cost<d.target
private def curvature (ps : Price) (d : Input) : Prop :=
  Measurable d.density ∧ Integrable d.density StieltjesFunction.id.measure ∧
  (∀ᵐ e ∂StieltjesFunction.id.measure, 0≤d.density e) ∧
  (∀ x, (d.noise (Set.Iic x)).toReal = ∫ e in Set.Iic x, d.density e ∂StieltjesFunction.id.measure) ∧
  ∀ r p : ℝ, 0≤r → permitPrice ps p → 0<p →
    let u := (p-d.cost)/p
    0<u → u<1 →
    let e := sInf {e : ℝ | u ≤ (d.noise (Set.Iic e)).toReal}
    0<d.density e ∧ 2*deriv d.nominal (p-r)+(p-d.cost)*deriv (deriv d.nominal) (p-r)+
      d.cost^2/(p^3*d.density e)<0
def model (qs : Quantity) (ps : Price) (reg : Regularity) : ModelJudge.Model Input Plan ℝ where
  Raw := fun _ => Plan
  accepts := fun d => primitive d ∧ (match reg with | .operative => True | .theoremOneInterior => curvature ps d)
  feasible := fun d x => 0≤x.subsidy ∧ permitPrice ps x.price ∧ permitQuantity qs x.units ∧
    d.target≤sales d x.subsidy x.price x.units ∧
    ∀ p q, permitPrice ps p → permitQuantity qs q →
      supplier d x.subsidy p q ≤ supplier d x.subsidy x.price x.units
  observe := fun _ x => x
  value := fun d x => x.subsidy*sales d x.subsidy x.price x.units
  sense := .min
end
end ConsumerSubsidyScopes
