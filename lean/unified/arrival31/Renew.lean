import Thin
open MeasureTheory Set Classical
open scoped ENNReal Interval
namespace Live491
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

def weighted (g : ℝ → ℝ) : ℕ → (ℝ → ℝ≥0∞) → ℝ≥0∞
| 0, f => f 0
| m+1, f => ∫⁻ t in Ioi (0:ℝ), (ENNReal.ofReal (g t) * weightAt m (cumulative g t)) * f t

def collect (g : ℝ → ℝ) (m : ℕ) (a : ℝ → ℝ≥0∞) :=
    ∫⁻ t in Ioi (0:ℝ), weightAt m (cumulative g t) * a t

theorem weightedOfTail (g : ℝ → ℝ) (hg : ∀ v, 0 ≤ g v)
    (i : ∀ l r : ℝ, IntervalIntegrable g volume l r) (mg : Measurable g) (m : ℕ)
    (a f : ℝ → ℝ≥0∞) (ma : Measurable a)
    (e : ∀ s, 0 ≤ s → f s = ∫⁻ t in Ioi s, a t) : weighted g m f = collect g m a := by
  cases m with
  | zero => simp [weighted,e 0 le_rfl,collect,weightAt]
  | succ m =>
    let u := fun s => ENNReal.ofReal (g s) * weightAt m (cumulative g s)
    have mu : Measurable u := mg.ennreal_ofReal.mul ((weightMeasurable m).comp
        (intervalIntegral.continuous_primitive i 0).measurable)
    let v := fun s t : ℝ => (if s < t then u s else 0) * a t
    have mv : Measurable (Function.uncurry v) :=
      (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (mu.comp measurable_fst) measurable_const).mul (ma.comp measurable_snd)
    calc
      _ = ∫⁻ s in Ioi (0:ℝ), ∫⁻ t in Ioi (0:ℝ), v s t := by
        rw [weighted]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
        rw [e _ (show 0 < s from hs).le, ← lintegral_const_mul _ ma]
        have w : Ioi s ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi (show 0 < s from hs).le
        rw [← inter_eq_self_of_subset_left w, ← Measure.restrict_restrict measurableSet_Ioi,
          ← lintegral_indicator _ measurableSet_Ioi]
        congr 1
        funext t
        by_cases h : s < t
        · rw [Set.indicator_of_mem (show t ∈ Ioi s from h)]
          simp [v,h,u]
        · rw [Set.indicator_of_not_mem (show t ∉ Ioi s from h)]
          simp [v,h]
      _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ s in Ioi (0:ℝ), v s t := lintegral_lintegral_swap mv.aemeasurable
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
        have mt : Measurable (fun s => if s < t then u s else 0) :=
          Measurable.ite measurableSet_Iio mu measurable_const
        exact (lintegral_mul_const (a t) mt).trans (congrArg (· * a t) (powerStep g t (show 0 < t from ht).le hg i mg m))

theorem renew (g : ℝ → ℝ) (hg : ∀ v, 0 ≤ g v)
    (i : ∀ l r : ℝ, IntervalIntegrable g volume l r) (mg : Measurable g)
    (Q B : ℕ → ℝ → ℝ≥0∞) (mq : ∀ n, Measurable (Q n)) (mb : ∀ n, Measurable (B n))
    (base : ∀ s, 0 ≤ s → B 0 s = ∫⁻ t in Ioi s, Q 0 t)
    (step : ∀ n s, 0 ≤ s → B (n+1) s =
      ∫⁻ t in Ioi s, Q (n+1) t + ENNReal.ofReal (g t) * B n t) :
    (∑' n, B n 0) =
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (cumulative g t)) * (∑' n, Q n t) := by
  let U := fun m n => collect g m (Q n)
  let V := fun m n => weighted g m (B n)
  have h0 (m : ℕ) : V m 0 = U m 0 :=
    weightedOfTail g hg i mg m _ _ (mq 0) base
  have mw (m : ℕ) : Measurable (fun t => weightAt m (cumulative g t)) :=
    (weightMeasurable m).comp (intervalIntegral.continuous_primitive i 0).measurable
  have h1 (m n : ℕ) : V m (n+1) = U m (n+1) + V (m+1) n := by
    dsimp only [V,U]
    rw [weightedOfTail g hg i mg m _ _ ((mq (n+1)).add (mg.ennreal_ofReal.mul (mb n))) (step n)]
    unfold collect
    simp_rw [mul_add]
    rw [lintegral_add_left ((mw m).mul (mq (n+1))),weighted]
    congr 1
    apply lintegral_congr
    intro t
    ac_rfl
  refine (staircase V U h0 h1).trans ?_
  change (∑' m, ∑' n, ∫⁻ t in Ioi (0:ℝ), weightAt m (cumulative g t) * Q n t) = _
  have hsum (m : ℕ) : Measurable (fun t => ∑' n, weightAt m (cumulative g t) * Q n t) :=
    Measurable.ennreal_tsum (fun n => (mw m).mul (mq n))
  simp_rw [← lintegral_tsum (fun n => ((mw _).mul (mq n)).aemeasurable)]
  rw [← lintegral_tsum (fun m => (hsum m).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right,sumWeight (cumulative g t) (intervalIntegral.integral_nonneg (show 0 < t from ht).le (fun u _ => hg u))]
end
end Live491
