import Reverse
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open MeasureTheory Set ArrivalLearning
open scoped ENNReal
namespace Live491
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

-- Change from a unit exponential clock to calendar time, then
-- integrate the willingness mark on each side of the quoted price.
namespace WaitMark

theorem scale {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal a * f (a*x)) = ∫⁻ y, f y := by
  have m : Measurable (fun x : ℝ => a*x) := measurable_const.mul measurable_id
  have e : Measure.map (fun x : ℝ => a*x) volume = ENNReal.ofReal a⁻¹ • volume := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply m hs,Real.volume_preimage_mul_left ha.ne',
        abs_of_pos (inv_pos.mpr ha),Measure.smul_apply]
    rfl
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_map hf m,e,lintegral_smul_measure,
    ←mul_assoc,ENNReal.ofReal_inv_of_pos ha,ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,one_mul]

def density (r y : ℝ) := ENNReal.ofReal (r * Real.exp (-r*y))
theorem densityM (r : ℝ) : Measurable (density r) :=
  (measurable_const.mul (measurable_const.mul measurable_id).exp).ennreal_ofReal

theorem tail {r : ℝ} (hr : 0 < r) (q : ℝ) :
    (∫⁻ y in Ici q, density r y) = ENNReal.ofReal (Real.exp (-r*q)) := by
  let f := fun x : ℝ => ENNReal.ofReal (Real.exp (-x))
  have m : Measurable f := measurable_id.neg.exp.ennreal_ofReal
  have ex := integral_exp_neg_Ioi (r*q)
  have g : Integrable (fun x : ℝ => Real.exp (-x)) (volume.restrict (Ioi (r*q))) := by
    by_contra h
    exact (Real.exp_pos _).ne' (ex.symm.trans (integral_undef h))
  have val : (∫⁻ x in Ici (r*q), f x) = ENNReal.ofReal (Real.exp (-r*q)) := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,neg_mul,← ex]
    exact (ofReal_integral_eq_lintegral_ofReal g
      (Filter.eventually_of_forall (fun x => (Real.exp_pos _).le))).symm
  rw [← val,←lintegral_indicator f measurableSet_Ici,
      ←scale hr _ (m.indicator measurableSet_Ici),←lintegral_indicator _ measurableSet_Ici]
  apply lintegral_congr
  intro x
  by_cases h : q ≤ x
  · rw [Set.indicator_of_mem (show x ∈ Ici q from h),
      Set.indicator_of_mem (show r*x ∈ Ici (r*q) from mul_le_mul_of_nonneg_left h hr.le)]
    simp only [density,f,neg_mul,ENNReal.ofReal_mul hr.le]
  · rw [Set.indicator_of_not_mem (show x ∉ Ici q from h),
      Set.indicator_of_not_mem (show r*x ∉ Ici (r*q) from fun z => h ((mul_le_mul_left hr).mp z)),mul_zero]

theorem cut {r : ℝ} (hr : 0 < r) (q : ℝ) (a b : ℝ≥0∞) :
    (∫⁻ y in Ici (0:ℝ), density r y * (if q ≤ y then a else b)) =
      ENNReal.ofReal (Real.exp (-r * max q 0)) * a +
      ENNReal.ofReal (1-Real.exp (-r * max q 0)) * b := by
  let μ := volume.restrict (Ici (0:ℝ))
  have left : (∫⁻ y in Ici q, density r y ∂μ) = ENNReal.ofReal (Real.exp (-r * max q 0)) := by
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Ici,Ici_inter_Ici]
    exact tail hr _
  have right : (∫⁻ y in (Ici q)ᶜ, density r y ∂μ) =
      ENNReal.ofReal (1 - Real.exp (-r * max q 0)) := by
    have t : (∫⁻ y, density r y ∂μ) = 1 := by simpa using tail hr 0
    have h := lintegral_add_compl (μ:=μ) (density r) (measurableSet_Ici (a:=q))
    rw [left,t] at h
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le,ENNReal.ofReal_one,← h,
      ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  rw [←lintegral_add_compl _ (measurableSet_Ici (a:=q)), ←left,←right,
      ←lintegral_mul_const a (densityM r),←lintegral_mul_const b (densityM r)]
  congr 1
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=μ) (measurableSet_Ici (a:=q))] with y hy
    rw [if_pos (show q ≤ y from hy)]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=μ) (measurableSet_Ici (a:=q)).compl] with y hy
    rw [if_neg (show ¬q ≤ y from hy)]


theorem mixed {p : Parameter} (d : Input p) (g : ℝ × ℝ → ℝ≥0∞) (x q : ℝ) (a b c : ℝ≥0∞)
    (hx : 0 ≤ x) (hc : c ≠ ⊤) (e : ∀ y, 0 ≤ y → g (x,y) = c * if q ≤ y then a else b) :
    (∫⁻ y, markDensity d (x,y) * g (x,y)) =
      ENNReal.ofReal (Real.exp (-x)) * c *
      (ENNReal.ofReal (Real.exp (-d.willingnessRate * max q 0)) * a +
        ENNReal.ofReal (1 - Real.exp (-d.willingnessRate * max q 0)) * b) := by
  rw [← cut d.valid.2.1 q a b,← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc),
      ← lintegral_indicator _ measurableSet_Ici]
  apply lintegral_congr
  intro y
  by_cases hy : 0 ≤ y
  · rw [Set.indicator_of_mem (show y ∈ Ici (0:ℝ) from hy),e y hy]
    simp only [markDensity,if_pos (And.intro hx hy),density,mul_assoc,ENNReal.ofReal_mul (Real.exp_pos _).le]
    ac_rfl
  · simp [markDensity,hy,Set.indicator]

end WaitMark

theorem mark_split {p : Parameter} (d : Input p) {h : ℝ} (hh : 0 < h)
    (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g)
    (P : ℝ → ℝ) (A B : ℝ → ℝ≥0∞)
    (heq : ∀ u : ℝ, 0 < u → ∀ y : ℝ, 0 ≤ y →
      g (h*u,y) = ENNReal.ofReal (Real.exp (-d.discount*u)) * (if P u ≤ y then A u else B u)) :
    (∫⁻ z, markDensity d z * g z) =
      ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (h*Real.exp (-(h+d.discount)*u)) *
        (ENNReal.ofReal (Real.exp (-d.willingnessRate * max (P u) 0)) * A u +
         ENNReal.ofReal (1 - Real.exp (-d.willingnessRate * max (P u) 0)) * B u) := by
  have a : Measurable (fun z : ℝ × ℝ => z.1) := measurable_fst
  have b : Measurable (fun z : ℝ × ℝ => z.2) := measurable_snd
  have md : Measurable (markDensity d) :=
    Measurable.ite ((measurableSet_le measurable_const a).inter (measurableSet_le measurable_const b))
      (((a.neg.exp.mul measurable_const).mul (measurable_const.mul b).exp).ennreal_ofReal) measurable_const
  let f (x : ℝ) := ∫⁻ y : ℝ, markDensity d (x,y) * g (x,y)
  have mf : Measurable f := Measurable.lintegral_prod_right
    (f:=fun x y => markDensity d (x,y) * g (x,y)) (md.mul hg)
  rw [Measure.volume_eq_prod,lintegral_prod _ (md.mul hg).aemeasurable]
  change (∫⁻ x, f x) = _
  rw [← WaitMark.scale hh f mf]
  have zero : (∫⁻ u, ENNReal.ofReal h * f (h*u)) =
      ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal h * f (h*u) := by
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici, ← lintegral_indicator _ measurableSet_Ici]
    apply lintegral_congr
    intro u
    by_cases hu : 0 ≤ u
    · rw [Set.indicator_of_mem (show u ∈ Ici (0:ℝ) from hu)]
    · rw [Set.indicator_of_not_mem (show u ∉ Ici (0:ℝ) from hu)]
      have neg : ¬0 ≤ h*u := (mul_neg_of_pos_of_neg hh (not_le.mp hu)).not_le
      simp [f,markDensity,neg]
  rw [zero]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
  have pos : 0 < u := hu
  dsimp only [f]
  rw [WaitMark.mixed d g _ (P u) (A u) (B u) _ (mul_pos hh pos).le ENNReal.ofReal_ne_top (heq u pos),
      ← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul hh.le,
      ←Real.exp_add,show -(h*u)+ -d.discount*u = -(h+d.discount)*u by ring]

#print axioms mark_split
end
end Live491
