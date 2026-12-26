"""Diagnostic P0019 subtheorems, to be loaded after the actual Submission.

The interval endpoints agree up to a volume-null set, even when the total
Bochner integrals represent nonintegrable functions.  These arguments
address the source clocks and the absence rule f8 only. They give no
whole-model verdict and do not replace any separate integrability premise.
"""

IMPORTS = (
    "Mathlib.MeasureTheory.Integral.SetIntegral",
    "Mathlib.MeasureTheory.Measure.Lebesgue.Basic",
)

HELPERS = r"""
namespace OrtopiaStochasticClock
open MeasureTheory WholeReference

/-- The left endpoint is a null set. This equality is about Lean's total
    Bochner integral and requires neither measurability nor integrability. -/
theorem clock_eq (f : ℝ → ℝ) (t : ℝ) :
    (∫ s in Set.Ioc 0 t, f s ∂StieltjesFunction.id.measure) =
    ∫ s : ℝ, (if s ≥ 0 ∧ s ≤ t then f s else 0) ∂volume := by
  rw [← Real.volume_eq_stieltjes_id]
  calc
    _ = ∫ s in Set.Icc 0 t, f s ∂volume := integral_Icc_eq_integral_Ioc.symm
    _ = ∫ s : ℝ, (Set.Icc 0 t).indicator f s ∂volume :=
      (integral_indicator measurableSet_Icc).symm
    _ = _ := by
      congr 1
      funext s
      by_cases hs : 0 ≤ s ∧ s ≤ t <;> simp [Set.indicator, Set.mem_Icc, ge_iff_le, hs]

variable {p : Parameter}

/-- A source can be a driver arrival, an exit, or a passenger arrival.
    The rate argument may itself depend on a realized queue trajectory. -/
theorem counts_eq (d : Input p) (source : Source p) (ω : p.Sample) (f : ℝ → ℝ) (t : ℝ) :
    d.counts source ω (∫ s in Set.Ioc 0 t, f s ∂StieltjesFunction.id.measure) =
    d.counts source ω (∫ s : ℝ, (if s ≥ 0 ∧ s ≤ t then f s else 0) ∂volume) := by
  rw [clock_eq]

/-- Counts may be evaluated at the same time argument under either notation. -/
theorem riders_eq (d : Input p) (j : J p) (ω : p.Sample) (t : ℝ) :
    d.counts (.inr j) ω (∫ s in Set.Ioc 0 t, d.riderRate j s ∂StieltjesFunction.id.measure) =
    d.counts (.inr j) ω (∫ s : ℝ, (if s ≥ 0 ∧ s ≤ t then d.riderRate j s else 0) ∂volume) := by
  rw [clock_eq]

def referenceAbsent (d : Input p) (x : Plan p) : Prop :=
  ∀ (j : J p) (k : ℕ) (ω : p.Sample),
    d.counts (.inr j) ω
      (∫ s in Set.Ioc 0 d.horizon, d.riderRate j s ∂StieltjesFunction.id.measure) ≤ k →
    x.recommendation j k ω = none

def f8 (d : Input p) (x : Plan p) : Prop :=
  ∀ (j : J p) (k : ℕ) (ω : p.Sample),
    ¬ (d.counts (.inr j) ω
      (∫ s : ℝ, (if s ≥ 0 ∧ s ≤ d.horizon then d.riderRate j s else 0) ∂volume) > k) →
    x.recommendation j k ω = none

/-- Equivalence only of the restriction on passengers absent by the horizon. -/
theorem f8_iff (d : Input p) (x : Plan p) : referenceAbsent d x ↔ f8 d x := by
  simp only [referenceAbsent, f8, riders_eq, gt_iff_lt, not_lt]

theorem reference_implies_f8 (d : Input p) (x : Run p)
    (hx : (WholeReference.model p).feasible d x) : f8 d x.policy :=
  (f8_iff d x.policy).mp (fun j k ω => ((hx.2 j k).2 ω).1)

/-- This direction also checks that f8 is the actual submission's first
    conjunct, and that its observed policy is the same policy used there. -/
theorem submission_implies_absent (p : GParam) (d : GInput p) (x : (submitted p).Raw d)
    (hx : (submitted p).feasible d x) :
    referenceAbsent d ((submitted p).observe d x) :=
  (f8_iff d _).mpr hx.1

end OrtopiaStochasticClock
"""

