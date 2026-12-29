import Submission
import PlanGraph
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open WholeReference MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000


private lemma gauss (y : ℝ) :
    density y = Real.exp (-(1/2:ℝ)*y^2) / Real.sqrt (2*Real.pi) := by
  unfold density
  rw [show (-(y^2)/2) = -(1/2:ℝ)*y^2 by ring]

private lemma posD (y : ℝ) : 0 < density y := by
  unfold density
  have hp := Real.pi_pos
  positivity

private lemma intD : Integrable density volume := by
  have he : density = fun y : ℝ => Real.exp (-(1/2:ℝ)*y^2) / Real.sqrt (2*Real.pi) :=
    funext gauss
  rw [he]
  exact (integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))).div_const _

private lemma normD : (∫ y : ℝ, density y) = 1 := by
  simp only [gauss,integral_div,integral_gaussian]
  rw [show Real.pi / (1/2) = 2*Real.pi by ring]
  have hp := Real.pi_pos
  exact div_self (by positivity)

private lemma boundCDF (y : ℝ) : cdf y ≤ 1 := by
  rw [← normD]
  exact setIntegral_le_integral intD (ae_of_all _ fun i => (posD i).le)

private lemma cdfDiff (a b : ℝ) : cdf b - cdf a = (∫ y in a..b, density y) :=
  intervalIntegral.integral_Iic_sub_Iic intD.integrableOn intD.integrableOn

private lemma cdfDeriv (y : ℝ) : HasDerivAt cdf (density y) y := by
  have c : Continuous density := by unfold density; simp_rw [div_eq_mul_inv];fun_prop
  have h := ((c.integral_hasStrictDerivAt 0 y).hasDerivAt.add_const (cdf 0))
  have he : (fun z => (∫ a in (0:ℝ)..z, density a) + cdf 0) = cdf := by
    funext z; rw [← cdfDiff,sub_add_cancel]
  rw [he] at h
  exact h

private lemma strictCDF : StrictMono cdf :=
  strictMono_of_deriv_pos (fun y => by rw [(cdfDeriv y).deriv]; exact posD _)

private lemma hasQuantile (z : ℝ) (hz : 0 < z) (hz' : z < 1) : ∃ a, cdf a = z := by
  have ht : Tendsto cdf atTop (𝓝 1) := by
    have g := intervalIntegral_tendsto_integral_Ioi 0
      (intD.integrableOn (s:=Ioi 0)) (tendsto_id (x:=atTop))
    have h := g.const_add (cdf 0)
    have he : cdf 0 + (∫ y in Ioi (0:ℝ), density y) = 1 :=
      (intervalIntegral.integral_Iic_add_Ioi intD.integrableOn intD.integrableOn).trans normD
    rw [he] at h
    convert h using 1
    funext y
    change cdf y = cdf 0 + ∫ t in (0:ℝ)..y, density t
    rw [← cdfDiff,add_sub_cancel]
  have hb : Tendsto cdf atBot (𝓝 0) := by
    have g := intervalIntegral_tendsto_integral_Iic 0
      (intD.integrableOn (s:=Iic 0)) (tendsto_id (x:=atBot))
    have h := g.const_sub (cdf 0)
    have he : cdf 0 - (∫ y in Iic (0:ℝ), density y) = 0 := sub_self _
    rw [he] at h
    convert h using 1
    funext y
    change cdf y = cdf 0 - ∫ t in y..(0:ℝ), density t
    rw [← cdfDiff,sub_sub_cancel]
  obtain ⟨a,ha⟩ := (hb.eventually (gt_mem_nhds hz)).exists
  obtain ⟨b,hb'⟩ := (ht.eventually (lt_mem_nhds hz')).exists
  exact intermediate_value_univ a b (continuous_iff_continuousAt.mpr fun y =>
    (cdfDeriv y).continuousAt) (show z ∈ Icc (cdf a) (cdf b) from ⟨le_of_lt ha,le_of_lt hb'⟩)

private def altCDF (z : ℝ) :=
  ∫ y : ℝ, if y ≤ z then Real.exp (-(y*y/2))/Real.sqrt (2*Real.pi) else 0

private lemma alt_eq (z : ℝ) : altCDF z = cdf z := by
  unfold altCDF cdf
  rw [← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp [Set.indicator,density,pow_two,neg_div]

private def frac (d : Data) := (d.retail-d.wholesale)/d.retail
private def ok (d : Data) := (model ()).accepts d
private lemma total_pos (d : Data) (hd : ok d) : 0 < totalPrecision d := by
  have hm := hd.2.2.2.1
  have hs := hd.2.2.2.2.1
  unfold totalPrecision marketPrecision signalPrecision
  positivity

private lemma q_eq (d : Data) (hd : ok d) :
    sSup {y : ℝ | altCDF y = frac d} / Real.sqrt (totalPrecision d) = orderQuantile d := by
  have hw : 0 < d.wholesale := hd.1.trans hd.2.1
  have hr := hw.trans hd.2.2.1
  have ha : 0 < frac d := div_pos (sub_pos.mpr hd.2.2.1) hr
  have hb : frac d < 1 := (div_lt_one hr).mpr (by linarith)
  obtain ⟨y,hy⟩ := hasQuantile (frac d) ha hb
  have hset : {z : ℝ | altCDF z = frac d} = {y} := by
    ext z
    simp only [mem_setOf_eq,mem_singleton_iff,alt_eq,← hy,strictCDF.injective.eq_iff]
  rw [hset,csSup_singleton]
  have ht := Real.sqrt_pos.mpr (total_pos d hd)
  symm
  apply IsLeast.csInf_eq
  constructor
  · change frac d ≤ cdf _
    rw [div_mul_cancel₀ _ ht.ne',hy]
  · intro z hz
    change frac d ≤ cdf (z * Real.sqrt (totalPrecision d)) at hz
    exact (div_le_iff ht).mpr (strictCDF.le_iff_le.mp (hy.trans_le hz))

private lemma scale_eq (d : Data) (hd : ok d) :
    Real.sqrt (marketPrecision d*signalPrecision d/totalPrecision d) =
    1 / Real.sqrt (d.marketVariance + d.signalVariance) := by
  have hm := hd.2.2.2.1
  have hs := hd.2.2.2.2.1
  rw [← Real.sqrt_one,← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]
  congr 1
  unfold totalPrecision marketPrecision signalPrecision
  field_simp
  ring

private lemma intStd (d : Data) (hd : ok d) :
    Integrable (fun y => density (standardized d y)) volume := by
  let s := Real.sqrt (d.marketVariance+d.signalVariance)
  have hs : 0 < s := Real.sqrt_pos.mpr (add_pos hd.2.2.2.1 hd.2.2.2.2.1)
  have h := ((integrable_exp_neg_mul_sq (by positivity : 0 < 1/(2*s^2))).comp_sub_right d.marketMean).div_const (Real.sqrt (2*Real.pi))
  refine h.congr (ae_of_all _ fun y => ?_)
  change Real.exp (-(1/(2*s^2)) * (y-d.marketMean)^2) / _ =
    Real.exp (-(((y-d.marketMean)/s)^2)/2) / _
  rw [div_pow]
  congr 2
  ring

private lemma finitePositive (d : Data) (hd : ok d) (x : Menu) (hn : ∀ y, 0 ≤ x.commission y) :
    SignedIntegral.pos volume (earningsDensity d x) ≠ ⊤ := by
  let k := d.efficiency
  let w := d.wholesale-d.cost
  let q := Real.sqrt (marketPrecision d * signalPrecision d / totalPrecision d)
  have hk : 0 ≤ k := le_of_lt hd.2.2.2.2.2
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hh : 0 ≤ share d := div_nonneg
    (div_nonneg zero_le_one hd.2.2.2.2.1.le) (total_pos _ hd).le
  have hc := ((intStd d hd).const_mul (k/2*w^2*q)).lintegral_lt_top
  apply ne_of_lt
  refine lt_of_le_of_lt (lintegral_mono ?_) hc
  intro y
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (sub_le_self _ (mul_nonneg (mul_nonneg hh
    (sub_nonneg.mpr (boundCDF (standardized d y)))) (hn y))) ?_
  apply mul_le_mul_of_nonneg_right _ (posD _).le
  apply mul_le_mul_of_nonneg_right _ hq
  change k*w*x.commission y - k/2*(x.commission y)^2 ≤ k/2*w^2
  apply sub_nonneg.mp
  rw [show k/2*w^2 - (k*w*x.commission y - k/2*(x.commission y)^2) =
      k/2*(w-x.commission y)^2 by ring]
  exact mul_nonneg (by positivity) (sq_nonneg _)

open Classical
attribute [local instance] Classical.propDecidable

private lemma nullEq (S : Set ℝ) (hS : MeasurableSet S) :
    (∫⁻ y : ℝ, ENNReal.ofReal (if y ∈ S then (1:ℝ) else 0)) = volume S := by
  rw [← lintegral_indicator_one hS]
  apply lintegral_congr
  intro y
  by_cases h : y ∈ S <;> simp [h,Set.indicator]

private lemma globalMeasure (f : ℝ → ℝ) (h : ∀ y,Integrable f (volume.restrict (Iic y))) :
    AEMeasurable f volume := by
  have hu : (⋃ n : ℕ, Iic (n:ℝ)) = univ := by
    ext y
    simp only [mem_iUnion,mem_Iic,mem_univ,iff_true]
    exact exists_nat_ge y
  have hi := (aemeasurable_iUnion_iff (s:=fun n : ℕ => Iic (n:ℝ))).mpr (fun n => (h n).aemeasurable)
  rw [hu,Measure.restrict_univ] at hi
  exact hi

private def mass (f : ℝ → ℝ) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : ℝ, ENNReal.ofReal (if y ≤ z then f y else 0)

private lemma massEq (f : ℝ → ℝ) (z : ℝ) :
    mass f z = ∫⁻ y in Iic z, ENNReal.ofReal (f y) := by
  rw [← lintegral_indicator _ measurableSet_Iic]
  apply lintegral_congr
  intro y
  by_cases h : y ≤ z <;> simp [h,Set.indicator]

private lemma massInt (f : ℝ → ℝ) (z : ℝ) (hn : ∀ y,0 ≤ f y)
    (hm : AEMeasurable f volume) :
    (mass f z).toReal = ∫ y in Iic z, f y := by
  rw [massEq]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.restrict.aestronglyMeasurable).symm

private lemma toInt (f : ℝ → ℝ) (z : ℝ) (hn : ∀ y,0 ≤ f y)
    (hm : AEMeasurable f volume) (hf : mass f z < ⊤) :
    Integrable f (volume.restrict (Iic z)) := by
  rw [massEq] at hf
  have h := integrable_toReal_of_lintegral_ne_top (hm.restrict.ennreal_ofReal) hf.ne
  exact h.congr (ae_of_all _ (fun y => ENNReal.toReal_ofReal (hn y)))

private lemma feasEq (d : Data) (hd : ok d) (x : Menu) :
    (model ()).feasible d x ↔ (submitted ()).feasible d x := by
  constructor
  · rintro ⟨h,_⟩
    have hm := globalMeasure x.commission fun y => (h y).2.2
    obtain ⟨S,hs,hS,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hm.ae_eq_mk)
    refine ⟨⟨hm.mk x.commission,S,hm.measurable_mk,hS,(nullEq S hS).trans hn,?_⟩,
      fun y => (h y).1,?_,?_⟩
    · intro y hy
      exact Classical.byContradiction fun he => hy (hs he)
    · intro y
      change mass x.commission y < ⊤
      rw [massEq]
      exact (h y).2.2.lintegral_lt_top
    · intro y
      change 0 ≤ x.constant + share d * (mass x.commission y).toReal
      rw [massInt _ _ (fun u => (h u).1) hm]
      exact (h y).2.1
  · rintro ⟨⟨g,S,hg,hS,hn,he⟩,hp,hf,hb⟩
    have hz : volume S = 0 := (nullEq S hS).symm.trans hn
    have hm : AEMeasurable x.commission volume := by
      apply hg.aemeasurable.congr
      apply ae_iff.mpr
      apply measure_mono_null _ hz
      intro y h
      exact Classical.byContradiction fun hs => h (he y hs).symm
    refine ⟨fun y => ⟨hp y,?_,toInt _ y hp hm (hf y)⟩,finitePositive d hd x hp⟩
    unfold envelope
    rw [← massInt _ _ hp hm]
    exact hb y

private def altEarnings (d : Data) (x : Menu) (y : ℝ) :=
  let a := x.commission y
  let z := standardized d y
  (d.efficiency*(d.wholesale-d.cost)*a - (d.efficiency/2)*(a*a)) *
    ((Real.exp (-(z*z/2))/Real.sqrt (2*Real.pi)) / Real.sqrt (d.marketVariance+d.signalVariance)) -
    share d*(1-altCDF z)*a

private lemma earnEq (d : Data) (hd : ok d) (x : Menu) :
    altEarnings d x = earningsDensity d x := by
  funext y
  unfold altEarnings earningsDensity density
  simp only [alt_eq,scale_eq d hd,pow_two,neg_div]
  ring

private lemma valEq (d : Data) (hd : ok d) (x : Menu) :
    (model ()).value d x = (submitted ()).value d x := by
  change ((-x.constant + (d.wholesale-d.cost)*(orderQuantile d+d.marketMean) : ℝ) : EReal) +
    SignedIntegral.integral volume (earningsDensity d x) =
    (((d.wholesale-d.cost)*((sSup {y : ℝ | altCDF y = frac d}) / Real.sqrt (totalPrecision d) +
      d.marketMean) - x.constant : ℝ) : EReal) + SignedIntegral.integral volume (altEarnings d x)
  rw [q_eq d hd,earnEq d hd,add_comm (-x.constant),← sub_eq_add_neg]

theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  cases p
  apply PlanGraph.equivalentOfTransfers (a := model ()) (b := submitted ()) rfl
  · intro d hd x hx
    exact ⟨x,(feasEq d hd x).mp hx,rfl,(valEq d hd x).symm⟩
  · intro d hd x hx
    exact ⟨x,(feasEq d hd x).mpr hx,rfl,valEq d hd x⟩
#print axioms verified
end
