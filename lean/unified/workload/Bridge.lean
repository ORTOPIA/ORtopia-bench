import CompleteReflection
import Charfun
import BrownianMotion.Gaussian.BrownianMotion

/- The benchmark uses real time, but the driver tests use nonnegative times only.
   Constant extension to negative times keeps every Brownian path continuous. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem standard_brownian_driver_exists :
    ∃ (p : WholeReference.Parameter)
      (μ : Measure p.Sample) (B : WorkloadDiffusionScopes.Process p),
      WorkloadWitness.standardDriver μ B := by
  have h := isBrownianReal_brownian.toIsPreBrownianReal
  have ok : WorkloadWitness.standardDriver gaussianLimit
      (fun ω t => brownian t.toNNReal ω) := by
    refine ⟨h.isGaussianProcess.isProbabilityMeasure, ?_, ?_, brownian_characteristic h⟩
    · intro t _
      exact measurable_brownian t.toNNReal
    · filter_upwards [h.eval_zero_ae_eq_zero] with ω hω
      refine ⟨?_, ?_⟩
      · simpa only [Real.toNNReal_zero] using hω
      · exact ((continuous_brownian ω).comp continuous_real_toNNReal).continuousOn
  exact ⟨⟨1, ℝ≥0 → ℝ, inferInstance⟩, gaussianLimit, (fun ω t => brownian t.toNNReal ω), ok⟩

theorem strict_refutation_0485 :
    ¬ (∀ p : _root_.WholeReference.Parameter,
      _root_.PlanGraph.Equivalent
        (_root_.WholeReference.model p) (_root_.submitted p)) :=
  refutation_iff_standard_driver.mpr standard_brownian_driver_exists

#print axioms standard_brownian_driver_exists
#print axioms strict_refutation_0485
