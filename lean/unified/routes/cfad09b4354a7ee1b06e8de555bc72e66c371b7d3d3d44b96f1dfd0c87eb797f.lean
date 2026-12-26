import Repair
set_option autoImplicit false
namespace Audit82
open WholeReference MeasureTheory Trace82
open scoped ENNReal
-- Isolate the expectation-domain test in the manuscript. The two
-- arguments are the integrals of the positive and negative parts.
def defined (pos neg : ℝ≥0∞) := min pos neg < ⊤
theorem one_sided :
    defined ⊤ 0 ∧ ¬ (⊤ < (⊤ : ℝ≥0∞)) := by
  simp [defined]
-- On nonnegative costs the negative part vanishes. This proves what
-- happens at the boundary, without assuming such a policy exists.
theorem boundary {p : GParam} (d : GInput p) (x : GPlan p)
    (nn : ∀ w, 0 ≤ cost d w (direct x w))
    (inf : (∫⁻ w, ENNReal.ofReal (cost d w (direct x w)) ∂d.law) = ⊤) :
    defined (∫⁻ w, ENNReal.ofReal (cost d w (direct x w)) ∂d.law)
      (∫⁻ w, ENNReal.ofReal (-(cost d w (direct x w))) ∂d.law) ∧
    ¬ (R15.historyModel p).feasible d x := by
  constructor
  · have e : ∀ w, ENNReal.ofReal (-(cost d w (direct x w))) = 0 :=
      fun w => ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (nn w))
    simp [e,defined]
  · intro h
    have a := h.2.2.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at a
    have e : ∀ w, ‖cost d w (direct x w)‖ = cost d w (direct x w) :=
      fun w => Real.norm_of_nonneg (nn w)
    simp only [e,inf] at a
    exact lt_irrefl _ a
#print axioms Audit82.boundary
#check Audit82.boundary
end Audit82
