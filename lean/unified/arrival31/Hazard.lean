import Renew
open MeasureTheory Set Classical
open scoped ENNReal Interval
namespace Live491
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500

theorem shift (s : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioi s, F t) = ∫⁻ u in Ioi (0:ℝ), F (s + u) := by
  have mp := (measurePreserving_add_left volume s).restrict_preimage (measurableSet_Ioi (a:=s))
  rw [show (fun x => s + x) ⁻¹' Ioi s = Ioi (0:ℝ) by ext; simp] at mp
  exact (mp.lintegral_comp_emb (MeasurableEquiv.addLeft s).measurableEmbedding F).symm

def discountAt (h δ t : ℝ) := ENNReal.ofReal (Real.exp (-(h+δ)*t))
def intensityAt (h δ t : ℝ) := ENNReal.ofReal (h * Real.exp (-(h+δ)*t))
def rejected (h : ℝ) (q : ℝ → ℝ) (t : ℝ) := h * (1-q t)

theorem shiftIntensity (h δ s t : ℝ) :
    discountAt h δ s * intensityAt h δ t = intensityAt h δ (s+t) := by
  unfold discountAt intensityAt
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_add,Real.exp_add]
  ring_nf

theorem shiftRejection (h δ s t a : ℝ) (hh : 0 < h) :
    intensityAt h δ (s+t) * ENNReal.ofReal (1-a) =
    ENNReal.ofReal (h*(1-a)) * discountAt h δ (s+t) := by
  unfold intensityAt discountAt
  rw [ENNReal.ofReal_mul hh.le,ENNReal.ofReal_mul hh.le]
  ac_rfl

theorem hazard (h δ : ℝ) (hh : 0 < h) (q : ℝ → ℝ)
    (mq : Measurable q) (bounds : ∀ t, 0 ≤ q t ∧ q t ≤ 1)
    (A T : ℕ → ℝ → ℝ≥0∞) (ma : ∀ n, Measurable (A n)) (mt : ∀ n, Measurable (T n))
    (base : ∀ s, 0 ≤ s → T 0 s = ∫⁻ u in Ioi (0:ℝ), intensityAt h δ u *
       (ENNReal.ofReal (q (s+u)) * A 0 (s+u)))
    (step : ∀ n s, 0 ≤ s → T (n+1) s = ∫⁻ u in Ioi (0:ℝ), intensityAt h δ u *
       (ENNReal.ofReal (q (s+u)) * A (n+1) (s+u) +
        ENNReal.ofReal (1-q (s+u)) * T n (s+u))) :
    (∑' n, T n 0) = ∫⁻ t in Ioi (0:ℝ),
      ENNReal.ofReal ((h * Real.exp (- (cumulative q t)*h)) * (Real.exp (-δ*t) * q t)) *
      (∑' n, A n t) := by
  let Q := fun n t => intensityAt h δ t * (ENNReal.ofReal (q t) * A n t)
  let B := fun n t => discountAt h δ t * T n t
  let g := rejected h q
  have gm : Measurable g := measurable_const.mul (measurable_const.sub mq)
  have gn (t : ℝ) : 0 ≤ g t := mul_nonneg hh.le (sub_nonneg.mpr (bounds t).2)
  have iq (a b : ℝ) : IntervalIntegrable q volume a b := by
    apply (intervalIntegrable_const (c:=(1:ℝ))).mono_fun mq.aestronglyMeasurable
    apply Filter.eventually_of_forall
    intro t
    change ‖q t‖ ≤ ‖(1:ℝ)‖
    rw [Real.norm_eq_abs,abs_of_nonneg (bounds t).1,norm_one]
    exact (bounds t).2
  have ig (a b : ℝ) : IntervalIntegrable g volume a b :=
    ((intervalIntegrable_const (c:=(1:ℝ))).sub (iq a b)).const_mul h
  have md : Measurable (discountAt h δ) := (measurable_const.mul measurable_id).exp.ennreal_ofReal
  have mi : Measurable (intensityAt h δ) :=
    (measurable_const.mul (measurable_const.mul measurable_id).exp).ennreal_ofReal
  have start (s : ℝ) (hs : 0 ≤ s) : B 0 s = ∫⁻ t in Ioi s, Q 0 t := by
    dsimp only [B,Q]
    rw [base s hs,shift s,← lintegral_const_mul' (discountAt h δ s) _ (show discountAt h δ s ≠ ⊤ from ENNReal.ofReal_ne_top)]
    apply lintegral_congr
    intro u
    rw [← mul_assoc,shiftIntensity]
  have follow (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      B (n+1) s = ∫⁻ t in Ioi s, Q (n+1) t + ENNReal.ofReal (g t) * B n t := by
    dsimp only [B,Q]
    rw [step n s hs,shift s,← lintegral_const_mul' (discountAt h δ s) _ (show discountAt h δ s ≠ ⊤ from ENNReal.ofReal_ne_top)]
    apply lintegral_congr
    intro u
    rw [← mul_assoc,shiftIntensity,mul_add,← mul_assoc _ (ENNReal.ofReal (1-_)),shiftRejection _ _ _ _ _ hh,
      mul_assoc]
    dsimp [g,rejected]
  have key := renew g gn ig gm Q B
    (fun n => mi.mul (mq.ennreal_ofReal.mul (ma n))) (fun n => md.mul (mt n)) start follow
  have v (n : ℕ) : B n 0 = T n 0 := by simp [B,discountAt]
  simp_rw [v] at key
  refine key.trans ?_
  apply lintegral_congr
  intro t
  have expId : cumulative g t = h * (t - cumulative q t) := by
    unfold cumulative
    dsimp only [g,rejected]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const (iq 0 t)]
    simp
  have factor : ENNReal.ofReal (Real.exp (cumulative g t)) * intensityAt h δ t =
      ENNReal.ofReal ((h * Real.exp (-cumulative q t*h)) * Real.exp (-δ*t)) := by
    unfold intensityAt
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,expId]
    congr 1
    rw [mul_left_comm,← Real.exp_add,mul_assoc h,← Real.exp_add]
    ring_nf
  simp only [Q,ENNReal.tsum_mul_left]
  rw [← mul_assoc,factor,← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (h * Real.exp (-cumulative q t*h)) * Real.exp (-δ*t))]
  simp only [mul_assoc]
end
end Live491
