import Start
import Mathlib
open MeasureTheory Set Classical
open scoped ENNReal Interval
namespace Live491
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

theorem mapFlow (f g : ℝ → ℝ) (hf : Measurable f) (hm : StrictMonoOn f (Ici 0))
    (a t : ℝ) (ht : 0 ≤ t) (hg : ∀ v, 0 < g v)
    (i : ∀ l r : ℝ, IntervalIntegrable g volume l r)
    (e : ∀ v, 0 ≤ v → f v = a + ∫ u in (0:ℝ)..v, g u) :
    volume.restrict (Ioc a (f t)) =
      Measure.map f ((volume.restrict (Ioc 0 t)).withDensity (fun u => ENNReal.ofReal (g u))) := by
  have h0 : f 0 = a := by simpa using e 0 le_rfl
  have hcont : ContinuousOn f (Icc 0 t) := by
    refine ((continuous_const (y:=a)).add (intervalIntegral.continuous_primitive i 0)).continuousOn.congr ?_
    exact fun v hv => e v hv.1
  have low : a ≤ f t := h0 ▸ hm.monotoneOn (show (0:ℝ) ≤ 0 from le_rfl) ht ht
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.restrict_apply measurableSet_Iic, Measure.map_apply hf measurableSet_Iic,
      withDensity_apply _ (hf measurableSet_Iic), Measure.restrict_restrict (hf measurableSet_Iic)]
  by_cases hy : y < a
  · rw [show Iic y ∩ Ioc a (f t) = ∅ by
          exact eq_empty_of_forall_not_mem (fun z hz => (not_lt_of_ge (show z ≤ y from hz.1)) (hy.trans hz.2.1)),
        show f ⁻¹' Iic y ∩ Ioc 0 t = ∅ by
          exact eq_empty_of_forall_not_mem fun z hz =>
            (not_lt_of_ge (show f z ≤ y from hz.1)) (hy.trans
              (h0 ▸ hm (show (0:ℝ) ≤ 0 from le_rfl) hz.2.1.le hz.2.1))]
    simp
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc ht hcont
    (show min y (f t) ∈ Icc (f 0) (f t) from
      ⟨by rw [h0];exact le_min (le_of_not_gt hy) low,min_le_right _ _⟩)
  have pre : f ⁻¹' Iic y ∩ Ioc 0 t = Ioc 0 v := by
    ext u
    constructor
    · rintro ⟨hu,hu0,hut⟩
      exact ⟨hu0,(hm.le_iff_le hu0.le hv.1).mp
        (ev.symm ▸ le_min (show f u ≤ y from hu) (hm.monotoneOn hu0.le ht hut))⟩
    · rintro ⟨hu0,hu⟩
      refine ⟨?_,hu0,hu.trans hv.2⟩
      exact (hm.monotoneOn hu0.le hv.1 hu).trans (ev.le.trans (min_le_left _ _))
  rw [pre,show Iic y ∩ Ioc a (f t) = Ioc a (f v) by
        rw [ev];ext u; change (u ≤ y ∧ a < u ∧ u ≤ f t) ↔ (a < u ∧ u ≤ min y (f t)); rw [le_min_iff];tauto,
      Real.volume_Ioc, e v hv.1,add_sub_cancel_left,intervalIntegral.integral_of_le hv.1]
  exact ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1).mp (i 0 v))
    (Filter.eventually_of_forall fun u => (hg u).le)
end
end Live491
