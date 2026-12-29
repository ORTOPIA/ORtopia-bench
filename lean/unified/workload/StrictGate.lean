import Bridge
open MeasureTheory
theorem verifiedP0485Existence :
    ∃ (p : _root_.WholeReference.Parameter)
      (μ : Measure p.Sample) (B : _root_.WorkloadDiffusionScopes.Process p),
      _root_.WorkloadWitness.standardDriver μ B :=
  _root_.standard_brownian_driver_exists

theorem verifiedP0485Difference :
    ¬ (∀ p : _root_.WholeReference.Parameter,
         _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) :=
  _root_.strict_refutation_0485

#print axioms verifiedP0485Existence
#print axioms verifiedP0485Difference
