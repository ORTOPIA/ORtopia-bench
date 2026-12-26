import Reverse
open MeasureTheory Set Classical
open scoped ENNReal Interval
namespace Live491
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

theorem exposureMap (g : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) (hg : ∀ v, 0 ≤ g v)
    (i : ∀ l r : ℝ, IntervalIntegrable g volume l r) :
    let f := fun v => ∫ u in (0:ℝ)..v, g u
    volume.restrict (Ioc 0 (f t)) =
      Measure.map f ((volume.restrict (Ioc 0 t)).withDensity (fun u => ENNReal.ofReal (g u))) := by
  intro f
  have h0 : f 0 = 0 := by simp [f]
  have hc : Continuous f := intervalIntegral.continuous_primitive i 0
  have hm : MonotoneOn f (Ici 0) := fun a ha b _ ab =>
    intervalIntegral.integral_mono_interval le_rfl ha ab (Filter.eventually_of_forall hg) (i 0 b)
  have low : 0 ≤ f t := h0 ▸ hm (show (0:ℝ) ≤ 0 from le_rfl) ht ht
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.restrict_apply measurableSet_Iic, Measure.map_apply hc.measurable measurableSet_Iic,
      withDensity_apply _ (hc.measurable measurableSet_Iic),
      Measure.restrict_restrict (hc.measurable measurableSet_Iic)]
  by_cases hy : y < 0
  · rw [show Iic y ∩ Ioc 0 (f t) = ∅ by
          exact eq_empty_of_forall_not_mem (fun z hz => (not_lt_of_ge (show z ≤ y from hz.1)) (hy.trans hz.2.1)),
        show f ⁻¹' Iic y ∩ Ioc 0 t = ∅ by
          exact eq_empty_of_forall_not_mem fun z hz =>
            (not_lt_of_ge (show f z ≤ y from hz.1)) (hy.trans_le
              (h0 ▸ hm (show (0:ℝ) ≤ 0 from le_rfl) hz.2.1.le hz.2.1.le))]
    simp
  obtain ⟨s,hs,es⟩ := intermediate_value_Icc ht hc.continuousOn
    (show min y (f t) ∈ Icc (f 0) (f t) from
      ⟨by rw [h0];exact le_min (le_of_not_gt hy) low,min_le_right _ _⟩)
  let S := Icc 0 t ∩ (f ⁻¹' Iic y)
  have hcS : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage hc)
  have ms : s ∈ S := ⟨hs,es.le.trans (min_le_left _ _)⟩
  obtain ⟨v,hv,mx⟩ := hcS.exists_isMaxOn ⟨s,ms⟩ continuous_id.continuousOn
  have ev : f v = min y (f t) := le_antisymm
    (le_min hv.2 (hm hv.1.1 ht hv.1.2)) (es ▸ hm hs.1 hv.1.1 (mx ms))
  have pre : f ⁻¹' Iic y ∩ Ioc 0 t = Ioc 0 v := by
    ext u
    constructor
    · rintro ⟨hu,hu0,hut⟩
      exact ⟨hu0,mx (show u ∈ S from ⟨⟨hu0.le,hut⟩,hu⟩)⟩
    · rintro ⟨hu0,hu⟩
      refine ⟨?_,hu0,hu.trans hv.1.2⟩
      exact (hm hu0.le hv.1.1 hu).trans (ev.le.trans (min_le_left _ _))
  rw [pre,show Iic y ∩ Ioc 0 (f t) = Ioc 0 (f v) by
        rw [ev];ext u; change (u ≤ y ∧ 0 < u ∧ u ≤ f t) ↔ (0 < u ∧ u ≤ min y (f t)); rw [le_min_iff];tauto,
      Real.volume_Ioc,sub_zero,show f v = ∫ u in (0:ℝ)..v,g u from rfl,intervalIntegral.integral_of_le hv.1.1]
  exact ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1.1).mp (i 0 v))
    (Filter.eventually_of_forall hg)

def cumulative (g : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t,g u
def weightAt (m : ℕ) (y : ℝ) := ENNReal.ofReal (y^m/(m.factorial:ℝ))

theorem weightMeasurable (m : ℕ) : Measurable (weightAt m) :=
  ((measurable_id.pow_const m).div_const _).ennreal_ofReal

theorem powerStep (g : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) (hg : ∀ v, 0 ≤ g v)
    (i : ∀ l r : ℝ, IntervalIntegrable g volume l r) (mg : Measurable g) (m : ℕ) :
    (∫⁻ u in Ioi (0:ℝ), if u < t then ENNReal.ofReal (g u) * weightAt m (cumulative g u) else 0) =
    weightAt (m+1) (cumulative g t) := by
  have mc : Measurable (cumulative g) := (intervalIntegral.continuous_primitive i 0).measurable
  have hx : 0 ≤ cumulative g t := intervalIntegral.integral_nonneg ht (fun u _ => hg u)
  let z := cumulative g t
  let mG := volume.restrict (Ioc (0:ℝ) t)
  have map : volume.restrict (Ioc 0 z) = Measure.map (cumulative g)
      (mG.withDensity (ENNReal.ofReal ∘ g)) := exposureMap g t ht hg i
  have aux : (∫⁻ x in Ioc (0:ℝ) z, weightAt m x) = weightAt (m+1) z := by
    have cont : Continuous (fun x : ℝ => x^m/(m.factorial:ℝ)) := (continuous_id.pow m).div_const _
    unfold weightAt
    rw [← ofReal_integral_eq_lintegral_ofReal (cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono (fun u hu => div_nonneg (pow_nonneg hu.1.le _) (by positivity))),
      ← intervalIntegral.integral_of_le hx,intervalIntegral.integral_div,integral_pow,
      Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one,zero_pow (by omega : m+1 ≠ 0),
      sub_zero]
    simp only [z,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [← aux,map,lintegral_map (weightMeasurable m) mc]
  have q := lintegral_withDensity_eq_lintegral_mul mG mg.ennreal_ofReal ((weightMeasurable m).comp mc)
  refine Eq.trans ?_ q.symm
  change (∫⁻ u in Ioi (0:ℝ), (Iio t).indicator
    (fun v => ENNReal.ofReal (g v) * weightAt m (cumulative g v)) u) = _
  rw [lintegral_indicator _ measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    inter_comm, Ioi_inter_Iio, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rfl

theorem sumWeight (y : ℝ) (hy : 0 ≤ y) :
    ∑' m : ℕ, weightAt m y = ENNReal.ofReal (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ, (NormedSpace.expSeries_div_hasSum_exp ℝ y).tsum_eq.symm,
      ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (NormedSpace.expSeries_div_hasSum_exp ℝ y).summable]
  rfl


theorem staircase (V U : ℕ → ℕ → ℝ≥0∞)
    (base : ∀ m, V m 0 = U m 0) (step : ∀ m n, V m (n+1) = U m (n+1) + V (m+1) n) :
    ∑' n, V 0 n = ∑' m, ∑' n, U m n := by
  have eq (m n : ℕ) : V m n = ∑' j : ℕ, if j ≤ n then U (m+j) (n-j) else 0 := by
    induction n generalizing m with
    | zero =>
      rw [base,tsum_eq_zero_add' ENNReal.summable]
      simp
    | succ n ih =>
      rw [step,ih (m+1),tsum_eq_zero_add' (f:=fun j => if j ≤ n+1 then U (m+j) (n+1-j) else 0) ENNReal.summable]
      simp only [Nat.zero_le,if_true,add_zero,Nat.sub_zero,Nat.succ_le_succ_iff,
        Nat.succ_sub_succ_eq_sub]
      congr 1
      apply tsum_congr
      intro j
      rw [show m+1+j=m+(j+1) by omega]
  simp_rw [eq 0,Nat.zero_add]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro m
  rw [← sum_add_tsum_nat_add' (k:=m) ENNReal.summable]
  rw [Finset.sum_eq_zero (fun j hj => if_neg (Nat.not_le.mpr (Finset.mem_range.mp hj))),zero_add]
  simp
end
end Live491
