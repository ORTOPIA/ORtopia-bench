import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 4200000
set_option maxRecDepth 4500
set_option linter.unusedVariables false
set_option autoImplicit false

open MeasureTheory WholeReference
open scoped ENNReal

namespace In490
noncomputable section

abbrev State (p : Parameter) := PipelineInitializationScopes.State p
def physical {p : Parameter} (s : State p) : Prop :=
  0 ≤ s.1 ∧ ∀ i, 0 ≤ s.2 i

def originalInput {p : Parameter} (d : Input p) : Prop :=
  (model p).accepts d ∧ d.first = (0,fun _ => 0)

def atInput {p : Parameter} (d : Input p) : Prop :=
  ∀ (x : Plan p) (v : Value p),
    PlanGraph.Reachable (model p) d x v ↔ PlanGraph.Reachable (submitted p) d x v

/-- Constant ordering kernel is admissible, including on every real state
    in the public decision type. This does not use a negative initial stock. -/
def ones (p : Parameter) : Plan p :=
  ⟨fun _ _ => Measure.dirac 1⟩

theorem referenceOnes {p : Parameter} (d : Input p) :
    (model p).feasible d (ones p) := by
  intro t
  refine ⟨fun _ _ => measurable_const,?_⟩
  intro s
  refine ⟨inferInstanceAs (IsProbabilityMeasure (Measure.dirac (1:ℝ))),?_⟩
  change ∀ᵐ z ∂(Measure.dirac (1:ℝ)), 0 ≤ z
  rw [ae_iff]
  simp [Measure.dirac_apply,Set.indicator]

/-- Extract the canonical extension rule directly from C_feedback and
    C_observe of the bound compiled candidate, for *any* nonphysical state. -/
theorem canonical {p : Parameter} {d : Input p} {x : Plan p} {v : Value p}
    (h : PlanGraph.Reachable (submitted p) d x v)
    (t : Fin p.horizon) (s : State p) (hs : ¬ physical s) :
    x.orders t s = Measure.dirac 0 := by
  obtain ⟨y,hy,he,_⟩ := h
  change y.1 = x at he
  subst x
  have hzero : (fun r : ℝ => y.2 t (s,r)) = (fun _ : ℝ => (0:ℝ)) := by
    funext r
    exact ((hy.1 t).2 (s,r)).2 (fun h => hs h.1)
  rw [hy.2.1 t s,hzero]
  change Measure.map (fun _ : ℝ => (0:ℝ)) (volume.restrict (Set.Icc (0:ℝ) 1)) =
    Measure.dirac 0
  rw [Measure.map_const,Measure.restrict_apply_univ,Real.volume_Icc]
  simp

theorem excluded {p : Parameter} (d : Input p) (ht : 0 < p.horizon)
    (v : Value p) : ¬ PlanGraph.Reachable (submitted p) d (ones p) v := by
  intro h
  let bad : State p := (-1,fun _ => 0)
  have hn : ¬ physical bad := by
    intro hp
    have k : (0:ℝ) ≤ -1 := hp.1
    norm_num at k
  have he : Measure.dirac (1:ℝ) = Measure.dirac (0:ℝ) := canonical h ⟨0,ht⟩ bad hn
  have k := congrArg (fun μ : Measure ℝ => μ {1}) he
  simp [Measure.dirac_apply, Set.indicator] at k

theorem everyAccepted {p : Parameter} (d : Input p) (hd : (model p).accepts d) :
    ¬ atInput d := by
  intro h
  have ht : 0 < p.horizon := Nat.lt_trans hd.1.1 hd.1.2.1
  exact excluded d ht _ ((h (ones p) ((model p).value d (ones p))).mp
    ⟨ones p,referenceOnes d,rfl,rfl⟩)

theorem everyOriginal {p : Parameter} (d : Input p) (hd : originalInput d) :
    ¬ atInput d := everyAccepted d hd.1

/-- No nonempty extra input relation can fix this graph equality without
    also addressing the domain of the observed public policy. -/
theorem noInputRestriction (scope : (p : Parameter) → Input p → Prop)
    (inh : ∃ p d, originalInput d ∧ scope p d) :
    ¬ (∀ p d, originalInput d → scope p d → atInput d) := by
  obtain ⟨p,d,hd,hs⟩ := inh
  exact fun h => everyOriginal d hd (h p d hd hs)

end
end In490

open In490

theorem actualData :
    ∃ (p : Parameter) (d : Input p), p.horizon = 3 ∧ p.lead = 1 ∧
      d.holding = 1 ∧ d.lost = 1 ∧ d.demand =
       (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
       (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) ∧
      originalInput d ∧ ¬ atInput d := by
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
  let p : WholeReference.Parameter := ⟨3, 1⟩
  let d : WholeReference.Input p :=
    ⟨1, 1, μ, ((0 : ℝ), fun _ => 0)⟩
  have hd : (WholeReference.model p).accepts d := by
    exact ⟨⟨Nat.zero_lt_succ 0, by decide,
      zero_lt_one, zero_lt_one, hprob, hnonneg, hmoment, hsingle,
      True.intro⟩, rfl, (1 : ℝ), zero_lt_one, hzero, hone⟩

  exact ⟨p,d,rfl,rfl,rfl,rfl,rfl,⟨hd,rfl⟩,everyAccepted d hd⟩

theorem originalRefutation :
    ¬ (∀ p : WholeReference.Parameter, ∀ d : WholeReference.Input p,
      originalInput d → atInput d) := by
  obtain ⟨p,d,_,_,_,_,_,hd,hn⟩ := actualData
  exact fun h => hn (h p d hd)

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter,
    _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  apply originalRefutation
  intro p d hd
  exact (h p).2 d hd.1

#print axioms In490.referenceOnes
#print axioms In490.canonical
#print axioms In490.excluded
#print axioms In490.everyAccepted
#print axioms In490.everyOriginal
#print axioms In490.noInputRestriction
#print axioms actualData
#print axioms originalRefutation
#print axioms verified
theorem ortopiaRoundTwoverified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := _root_.verified
#print axioms ortopiaRoundTwoverified
