import Clock
open MeasureTheory Set Classical
open scoped ENNReal Interval
namespace Live491
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

def duration (k : ℝ → ℝ≥0∞) (a b : ℝ) := ∫⁻ y in Ioc a b, k y

theorem sumDuration {k : ℝ → ℝ≥0∞} {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) :
    duration k a c = duration k a b + duration k b c := by
  unfold duration
  rw [← lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr
    (fun _ hx hy => hy.1.not_le hx.2)),Ioc_union_Ioc_eq_Ioc ab bc]

theorem durationOrder {k : ℝ → ℝ≥0∞} (hk : ∀ y, 1 ≤ k y) {a b c : ℝ}
    (hab : a ≤ b) (hac : a ≤ c) (hb : duration k a b ≠ ⊤) :
    duration k a b ≤ duration k a c ↔ b ≤ c := by
  constructor
  · intro le
    by_contra! lt
    have ne : duration k a c ≠ ⊤ := ne_top_of_le_ne_top hb
      (by rw [sumDuration hac lt.le];exact le_add_right le_rfl)
    have pos : 0 < duration k c b := by
      apply lt_of_lt_of_le _ (lintegral_mono (μ:=volume.restrict (Ioc c b)) (f:=fun _ => 1) hk)
      simpa [Real.volume_Ioc, ENNReal.ofReal_pos] using sub_pos.mpr lt
    rw [sumDuration hac lt.le] at le
    exact (not_lt_of_ge le) (by simpa using ENNReal.add_lt_add_left ne pos)
  · intro bc; rw [sumDuration hab bc];exact le_add_right le_rfl

theorem clockMeasurable {k : ℝ → ℝ≥0∞} (hk : Measurable k) (c : ℝ) :
    Measurable (fun b => duration k b c) := by
  have m : Measurable (fun z : ℝ × ℝ => if z.1 < z.2 ∧ z.2 ≤ c then k z.2 else 0) :=
    Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) (hk.comp measurable_snd) measurable_const
  convert Measurable.lintegral_prod_right' (ν:=volume) m using 1
  funext b
  rw [duration,← lintegral_indicator _ measurableSet_Ioc]
  congr 1
  funext y
  by_cases h : b < y ∧ y ≤ c
  · exact (Set.indicator_of_mem (show y ∈ Ioc b c from h) _).trans (if_pos h).symm
  · exact (Set.indicator_of_not_mem (show y ∉ Ioc b c from h) _).trans (if_neg h).symm

variable {p : ArrivalLearning.Parameter} (d : ArrivalLearning.Input p)
def intensity (x : Price p) (i : Fin p.units) (a : ℝ) :=
  ENNReal.ofReal (Real.exp (-d.willingnessRate * max (atExposure x i a) 0))

variable (x : Price p) (f : Flow p) (w : Table p)
def wait (i : Fin p.units) (a : ℝ) := (intensity d x i a)⁻¹

theorem measurableRate (h : (submitted p).feasible d (x,f,w)) (i : Fin p.units) :
    Measurable (intensity d x i) := by
  have q : Measurable (atExposure x i) :=
    Measurable.dite (s:=Ici (0:ℝ)) (f:=x i) (g:=fun _ => 0) (h.1 i)
      measurable_const measurableSet_Ici
  exact (measurable_const.mul (q.max measurable_const)).exp.ennreal_ofReal

theorem waitBound (i : Fin p.units) (a : ℝ) : 1 ≤ wait d x i a := by
  unfold wait intensity
  rw [← ENNReal.inv_le_inv, inv_inv, inv_one]
  exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.valid.2.1.le) (le_max_right _ _)))

theorem inverse (h : (submitted p).feasible d (x,f,w)) (i : Fin p.units)
    (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    duration (wait d x i) a (f i a t) = ENNReal.ofReal t := by
  have hf := pathMeasurable d x f w h i a ha
  have hm : StrictMonoOn (path f i a) (Ici 0) := by
    intro s hs u hu su
    simpa [path,max_eq_left (show 0 ≤ s from hs),max_eq_left (show 0 ≤ u from hu)]
      using pathStrict d x f w h i a ha hs hu su
  have e := mapFlow (path f i a) (speed d x f i a) hf hm a t ht
    (fun v => Real.exp_pos _) (realIntegral d x f w h i a ha)
    (fun v hv => by simpa only [max_eq_left hv] using equation d x f w h i a ha v)
  have m := measurableRate d x f w h i
  have mi : Measurable (wait d x i) := m.inv
  rw [show path f i a t = f i a t by simp [path,max_eq_left ht] ] at e
  unfold duration
  rw [e,lintegral_map mi hf]
  refine (lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioc 0 t)) (m.comp hf) (mi.comp hf)).trans ?_
  have eq : (intensity d x i ∘ path f i a) * (wait d x i ∘ path f i a) = (fun _ => 1) := by
    funext u
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  change (∫⁻ u in Ioc (0:ℝ) t, ((intensity d x i ∘ path f i a) * (wait d x i ∘ path f i a)) u) = _
  rw [eq]
  simp [Real.volume_Ioc]
end
end Live491
