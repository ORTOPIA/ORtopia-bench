import WholeReference
open MeasureTheory WholeReference
noncomputable section
-- baseline / law / shock, choices / sales / profit and induced / promotion / spending
def submitted (a : Parameter) : ModelJudge.Model (Input a) (Plan a) (Value a) where
  Raw := fun _ => ℝ × ℝ × ℝ
  accepts := fun d => 0 ≤ d.cost ∧ d.cost ∈ d.netDomain ∧ d.nominal d.cost < d.target ∧
    (∀ z ∈ d.netDomain, 0 < d.nominal z) ∧ StrictAntiOn d.nominal d.netDomain ∧
    DifferentiableOn ℝ d.nominal d.netDomain ∧
    DifferentiableOn ℝ (derivWithin d.nominal d.netDomain) d.netDomain ∧
    IsProbabilityMeasure d.noise ∧ Integrable (fun e : ℝ => e) d.noise ∧ (∫ e : ℝ, e ∂d.noise) = 0
  feasible := fun d t =>
    let r := t.1
    let p := t.2.1
    let q := t.2.2
    let A := fun h k : ℝ => 0 ≤ h ∧ 0 ≤ k ∧ h-r ∈ d.netDomain ∧ ∀ᵐ e ∂d.noise, 0 ≤ d.nominal (h-r)+e
    let S := fun h k : ℝ => ∫ e, min k (d.nominal (h-r)+e) ∂d.noise
    0 ≤ r ∧ A p q ∧ (∀ h k, A h k → p*S p q-d.cost*q ≥ h*S h k-d.cost*k) ∧ S p q ≥ d.target
  observe := fun _ t => ⟨t.1,t.2.1,t.2.2⟩
  value := fun d t => t.1 * ∫ e, min t.2.2 (d.nominal (t.2.1-t.1)+e) ∂d.noise
  sense := .min
end
