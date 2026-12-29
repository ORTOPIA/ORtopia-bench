import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false

open MeasureTheory
open scoped ENNReal

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro hequiv
  -- Use fair binary demand and an artificial negative supplied stock, ignored by the reference.
  let μ : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  haveI hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hzero : μ {0} = 1 / 2 := by
    simp [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.indicator]
  have hone : μ {1} = 1 / 2 := by
    simp [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.indicator]
  have hnonneg : ∀ᵐ z ∂μ, 0 ≤ z := by
    rw [ae_iff]
    simp [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.indicator]
  have hfin : (1 / 2 : ℝ≥0∞) ≠ ∞ := by
    rw [← hzero]
    exact measure_ne_top μ _
  have hpiece (r : ℝ) :
      Integrable (fun z : ℝ => z ^ 3)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac r) := by
    have hd : Integrable (fun z : ℝ => z ^ 3) (Measure.dirac r) := by
      have hc : Integrable (fun _ : ℝ => r ^ 3) (Measure.dirac r) :=
        integrable_const _
      apply hc.congr
      change ∀ᵐ z ∂(Measure.dirac r), r ^ 3 = z ^ 3
      rw [ae_iff]
      simp [Measure.dirac_apply, Set.indicator]
    apply hd.smul_measure
    exact hfin
  have hmoment : Integrable (fun z : ℝ => z ^ 3) μ :=
    (hpiece 0).add_measure (hpiece 1)
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ 1 := by
    intro h
    have hs := ENNReal.add_halves (1 : ℝ≥0∞)
    rw [h] at hs
    have hr := congrArg ENNReal.toReal hs
    rw [ENNReal.toReal_add ENNReal.one_ne_top ENNReal.one_ne_top] at hr
    have hz : (1 : ℝ≥0∞).toReal = 0 :=
      add_right_cancel (hr.trans (zero_add _).symm)
    have he := congrArg ENNReal.ofReal hz
    rw [ENNReal.ofReal_toReal ENNReal.one_ne_top, ENNReal.ofReal_zero] at he
    exact one_ne_zero he
  have hsingle : ∀ z : ℝ, μ {z} ≠ 1 := by
    intro z
    by_cases hz : z = 0
    · subst z
      rw [hzero]
      exact hhalf
    by_cases ho : z = 1
    · subst z
      rw [hone]
      exact hhalf
    simp [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.indicator, hz, ho, Ne.symm hz, Ne.symm ho]
  let p : WholeReference.Parameter := ⟨2, 1⟩
  let d : WholeReference.Input p :=
    ⟨1, 1, μ, ((-1 : ℝ), fun _ => 0)⟩
  let u : WholeReference.Plan p := ⟨fun _ _ => μ⟩
  have hd : (WholeReference.model p).accepts d := by
    exact ⟨⟨Nat.zero_lt_succ 0, Nat.lt_succ_self 1,
      zero_lt_one, zero_lt_one, hprob, hnonneg, hmoment, hsingle,
      True.intro⟩, rfl, (1 : ℝ), zero_lt_one, hzero, hone⟩
  have hu : (WholeReference.model p).feasible d u := by
    change ∀ _ : Fin p.horizon,
      (∀ A : Set ℝ, MeasurableSet A →
        Measurable (fun _ : PipelineInitializationScopes.State p => μ A)) ∧
      ∀ _ : PipelineInitializationScopes.State p,
        IsProbabilityMeasure μ ∧ (∀ᵐ q ∂μ, 0 ≤ q)
    exact fun _ => ⟨fun _ _ => measurable_const,
      fun _ => ⟨hprob, hnonneg⟩⟩
  -- Every submitted lift requires nonnegative stock at time zero on every path.
  refine PlanGraph.refOnly (a := WholeReference.model p) (b := submitted p)
    d u hd hu ?_ (hequiv p)
  rintro ⟨y, hy, _, _⟩
  have hpath := hy.2.2.1.1
  have hstep := hpath (⟨0, Nat.zero_lt_succ 2⟩ : Fin 3)
    (fun _ => 0, fun _ => 0)
  have hbad : (0 : ℝ) ≤ -1 := hstep.2.1.1
  norm_num at hbad

#print axioms verified
