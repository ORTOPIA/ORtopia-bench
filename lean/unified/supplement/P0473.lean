import Submission
import PlanGraph
import Mathlib.MeasureTheory.Integral.SetIntegral
set_option linter.unusedVariables false
set_option maxRecDepth 3600
open WholeReference MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

private theorem zeroRisk (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    (∫ y : ℝ, if u+y < 0 then (1 : ℝ) else 0 ∂μ) = 0 ↔ ∀ᵐ y ∂μ, 0 ≤ u+y := by
  have hm : MeasurableSet {y : ℝ | u+y < 0} :=
    measurableSet_lt (measurable_const.add measurable_id) measurable_const
  have e : (fun y : ℝ => if u+y < 0 then (1 : ℝ) else 0) =
      Set.indicator {y : ℝ | u+y < 0} (fun _ => (1 : ℝ)) := by
    funext y
    simp [Set.indicator]
  rw [e, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, ENNReal.toReal_eq_zero_iff, ae_iff]
  simp [measure_ne_top, not_le]

private theorem sameBusiness (p : Parameter) :
    PlanGraph.Equivalent (model p) (submitted p) := by
  have eq (d : Input p) (hd : (model p).accepts d) (x : Plan p) :
      (model p).feasible d x ↔ (submitted p).feasible d x := by
    letI : IsProbabilityMeasure d.noise := hd.2.2.2.2.2.2.2.1
    simp only [model, submitted, admissible, profit, promotion, sales, div_one,
      ge_iff_le, zeroRisk, and_assoc, and_comm, and_left_comm]
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x hx
    exact ⟨x, (eq d hd x).mp hx, rfl, rfl⟩
  · intro d hd x hx
    exact ⟨x, (eq d hd x).mpr hx, rfl, rfl⟩
end

theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := sameBusiness
#print axioms verified
