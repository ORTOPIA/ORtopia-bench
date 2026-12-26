import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
set_option maxHeartbeats 320000
open ArrivalLearning MeasureTheory Set
open scoped Interval
def quote (x : ℝ) := -Real.log x
def rate (x : ℝ) := Real.exp (- (max (quote x) 0))
theorem measurableQuote : Measurable quote := Real.measurable_log.neg
theorem positive (x : ℝ) : 0 < rate x := Real.exp_pos _
theorem upper {x : ℝ} (hx : 0 < x) : rate x ≤ x := by
  calc
    _ ≤ Real.exp (Real.log x) := by
      apply Real.exp_le_exp.mpr
      simpa [quote] using neg_le_neg (le_max_left (quote x) 0)
    _ = x := Real.exp_log hx
theorem impossible (f : ℝ → ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → f t = ∫ u in (0:ℝ)..t, rate (f u)) : False := by
  obtain ⟨t,ht,hb,hne⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧ f t ≠ 0 := by
    by_contra! z
    have eq : (∫ u in (0:ℝ)..(1/2:ℝ), rate (f u)) = ∫ _ in (0:ℝ)..(1/2:ℝ), (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hu
      simp [z u hu.1 hu.2, rate,quote]
    have q := h (1/2) (by norm_num)
    rw [eq,z _ (by norm_num) (by norm_num)] at q
    norm_num at q
  let g := fun u => rate (f u)
  have hI : IntervalIntegrable g volume 0 t := by
    by_contra bad
    exact hne ((h t ht).trans (intervalIntegral.integral_undef bad))
  have hm : ∀ u ∈ Icc (0:ℝ) t, f u ≤ f t := by
    intro u hu
    rw [h u hu.1,h t ht]
    exact intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
      (Filter.eventually_of_forall fun v => (positive (f v)).le) hI
  have hp : ∀ u ∈ Ioc (0:ℝ) t, 0 < f u := by
    intro u hu
    have hIu : IntegrableOn g (Ioc (0:ℝ) u) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) (f:=g) ht).mp hI).mono_set
        (Ioc_subset_Ioc_right hu.2)
    rw [h u hu.1.le,intervalIntegral.integral_of_le hu.1.le]
    apply (integral_pos_iff_support_of_nonneg (fun v => (positive (f v)).le) hIu).mpr
    have hs : Function.support g = Set.univ := Set.eq_univ_of_forall fun v => (positive (f v)).ne'
    rw [hs,Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hu.1)
  have hcomp : (∫ u in (0:ℝ)..t, g u) ≤ ∫ _ in (0:ℝ)..t, f t := by
    rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
    apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) (f:=g) ht).mp hI)
      (integrableOn_const.mpr (.inr measure_Ioc_lt_top))
    exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
      (upper (hp u hu)).trans (hm u ⟨hu.1.le,hu.2⟩)
  have ht' : 0 < t := lt_of_le_of_ne ht (by
    rintro rfl
    apply hne
    simpa using h 0 le_rfl)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hcomp
  have htq : f t = ∫ u in (0:ℝ)..t, g u := h t ht
  rw [← htq] at hcomp
  exact (not_lt.mpr hcomp) (mul_lt_of_lt_one_left (hp t ⟨ht',le_rfl⟩) (by linarith))
abbrev p : Parameter := ⟨1,1⟩
def d : Input p where
  discount := 1
  willingnessRate := 1
  shape := fun _ => 1
  rate := fun _ => 1
  weight := fun _ => 1
  valid := by norm_num
  sumWeight := by simp [p,Fin.sum_univ_one]
  homogeneous := by simp
theorem noFlow : Measurable quote ∧
    ¬ ∃ r : Realization p, (gold p).feasible d r ∧ r.price 0 = quote := by
  refine ⟨measurableQuote,?_⟩
  rintro ⟨r,hr,he⟩
  apply impossible (r.exposure 0 0)
  intro t ht
  have heq := (hr 0).2.2.1 0 t le_rfl ht
  simpa [he,d,rate] using heq
theorem typedExclusion :
    ¬∃ y, (submitted p).feasible d y ∧
      ∀ b : Set.Ici (0:ℝ), (submitted p).observe d y 0 b = quote b.val := by
  rintro ⟨y,hy,hq⟩
  let f := y.2.1 0 0
  have hn : ∀ u : ℝ, 0 ≤ u → 0 ≤ f u := fun u hu => (hy.2.2.1 0 0 u ⟨hu,le_rfl⟩).2
  apply impossible f
  intro t ht
  have e := (hy.2.2.1 0 0 t ⟨ht, le_rfl⟩).1
  rw [zero_add] at e
  rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  refine e.trans ?_
  congr 1
  funext u
  by_cases h : u ∈ Icc (0:ℝ) t
  · rw [Set.indicator_of_mem h, if_pos (show u ≥ 0 ∧ u ≤ t from h)]
    have hv : 0 ≤ y.2.1 0 0 u := hn u h.1
    rw [dif_pos hv]
    have q : y.1 0 ⟨f u,hv⟩ = quote (f u) := hq ⟨f u,hv⟩
    simp [f] at q
    simp [q,d,f,rate]
  · rw [Set.indicator_of_not_mem h,if_neg (show ¬ (u ≥ 0 ∧ u ≤ t) from h)]
#print axioms R14.typedExclusion
#check R14.typedExclusion

namespace Trace
open Mixture
abbrev TraceData (n : GParam) := Fin n.units → ℝ → ℝ → ℝ
variable {n : GParam}
def byExposure (n : GParam)
    (valid : Mixture.Input n → Mixture.Plan n → TraceData n → Prop) :
    ModelJudge.Model (Mixture.Input n) (Mixture.PublishedPolicy n) EReal where
  Raw := fun _ => Mixture.Realization n
  accepts := fun _ => True
  feasible := fun z r =>
    (∀ i, Measurable (r.price i)) ∧ valid z r.price r.exposure
  observe := fun _ r i u => r.price i u.val
  value := fun z r => (Mixture.expectedPart z r 1 : EReal) - (Mixture.expectedPart z r (-1) : EReal)
  sense := .max
def byStock (n : GParam)
    (valid : Mixture.Input n → Mixture.Plan n → TraceData n → Prop) :
    ModelJudge.Model (Mixture.Input n) (Mixture.PublishedPolicy n) EReal where
  Raw := fun _ => Mixture.Rule n
  accepts := fun _ => True
  feasible := fun z a =>
    (∀ m, Measurable (a.action m)) ∧ valid z
      (fun i u => a.action (n.units-i.val) (Mixture.update z i.val u)) a.flow
  observe := fun z a i u => a.action (n.units-i.val) (Mixture.update z i.val u.val)
  value := fun z a => (Mixture.parts z a 1 : EReal) - (Mixture.parts z a (-1) : EReal)
  sense := .max
theorem admissibleExpansion (z : Mixture.Input n) (r : Mixture.Realization n)
    (hr : ∀ i, Measurable (r.price i)) : ∀ m, Measurable ((Mixture.expand z r).action m) := by
  intro m
  unfold Mixture.expand
  dsimp only
  split
  · exact (hr _).comp (((measurable_pi_apply _).comp measurable_snd.fst).sub measurable_const)
  · exact measurable_const
def exposureEquation (z : Mixture.Input n) (price : Mixture.Plan n) (f : TraceData n) :=
  ∀ i b t, 0 ≤ b → 0 ≤ t →
    f i b t = b + ∫ u in (0:ℝ)..t, z.acceptance (price i (f i b u))
end Trace
open Trace
theorem representation (n : GParam)
    (K : Mixture.Input n → Mixture.Plan n → TraceData n → Prop) :
    PlanGraph.Equivalent (byExposure n K) (byStock n K) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro z _ r hr
    have ret := Mixture.retraction z r
    refine ⟨Mixture.expand z r,⟨admissibleExpansion z r hr.1,?_⟩,?_,?_⟩
    · change K z (Mixture.compressed z (Mixture.expand z r)).price
        (Mixture.compressed z (Mixture.expand z r)).exposure
      rw [ret]
      exact hr.2
    · change (Mixture.model n).observe z (Mixture.compressed z (Mixture.expand z r)) = _
      rw [ret]
      rfl
    · change (Mixture.model n).value z (Mixture.compressed z (Mixture.expand z r)) = _
      rw [ret]
      rfl
  · intro z _ a ha
    exact ⟨Mixture.compressed z a,⟨fun i => (ha.1 _).comp (Mixture.updating z i.val),ha.2⟩,rfl,rfl⟩
theorem exposurePair (n : GParam) :
    PlanGraph.Equivalent (byExposure n exposureEquation) (byStock n exposureEquation) :=
  representation n _
#print axioms R14.representation
#check R14.representation
#print axioms R14.exposurePair
#check R14.exposurePair
end R14
end
#print axioms R14.noFlow
#check R14.noFlow

