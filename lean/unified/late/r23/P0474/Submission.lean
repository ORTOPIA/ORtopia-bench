import WholeReference
open WholeReference MeasureTheory
noncomputable section
def candidateG (d : Data) (a : ℝ → ℝ) (y : ℝ) : ℝ :=
  let f := Real.sqrt (marketPrecision d * signalPrecision d / totalPrecision d) * density (standardized d y)
  let S := 1 - cdf (standardized d y)
  (d.efficiency*(d.wholesale-d.cost)*a y - (d.efficiency/2)*(a y)^2)*f - share d*S*a y
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Menu × ℝ
  accepts := fun d => 0 < d.cost ∧ d.cost < d.wholesale ∧ d.wholesale < d.retail ∧
    0 < d.marketVariance ∧ 0 < d.signalVariance ∧ 0 < d.efficiency
  feasible := fun d x =>
    cdf x.2 = (d.retail-d.wholesale)/d.retail ∧
    (∀ y, 0 ≤ x.1.commission y ∧ Integrable x.1.commission (volume.restrict (Set.Iic y)) ∧
      0 ≤ x.1.constant + share d * ∫ u in Set.Iic y, x.1.commission u) ∧
    SignedIntegral.pos volume (candidateG d x.1.commission) ≠ ⊤
  observe := fun _ x => x.1
  value := fun d x =>
    (((d.wholesale-d.cost)*(x.2 / Real.sqrt (totalPrecision d) + d.marketMean) - x.1.constant : ℝ) : EReal)
      + SignedIntegral.integral volume (candidateG d x.1.commission)
  sense := .max
end
