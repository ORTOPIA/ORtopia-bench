import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

private theorem centered_increment_exp {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0}
    (h : HasLaw Y (gaussianReal 0 v) μ) (b : ℝ) :
    (∫ w, Complex.exp (↑b * ↑(Y w) * Complex.I) ∂μ) =
        Complex.exp (-(v : ℂ) * (b : ℂ)^2 / 2) := by
  let F : ℝ → ℂ := fun y => Complex.exp (↑b * ↑y * Complex.I)
  have hF : Continuous F := by unfold F; fun_prop
  calc
    _ = ∫ y, F y ∂gaussianReal 0 v := h.integral_comp hF.aestronglyMeasurable
    _ = charFun (gaussianReal 0 v) b := by
      rw [charFun_apply_real]
    _ = _ := by
      rw [charFun_gaussianReal]
      apply congrArg Complex.exp
      simp only [Complex.ofReal_zero]
      ring

theorem brownian_characteristic {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal B μ)
    (n : ℕ) (t : Fin (n + 1) → ℝ) (ht : 0 ≤ t 0) (hm : Monotone t)
    (a : Fin n → ℝ) :
    let x := fun w => ∑ k : Fin n,
      a k * (B (t k.succ).toNNReal w - B (t k.castSucc).toNNReal w)
    let v := ∑ k : Fin n, (a k) ^ 2 * (t k.succ - t k.castSucc)
    (∫ w, Real.cos (x w) ∂μ) = Real.exp (-(1 : ℝ) * v / 2) ∧
    (∫ w, Real.sin (x w) ∂μ) = 0 := by
  intro x v
  let s : Fin (n+1) → ℝ≥0 := fun i => (t i).toNNReal
  have hs (i) : ↑(s i) = t i := Real.coe_toNNReal _ (le_trans ht (hm (Fin.zero_le i)))
  have hmono : Monotone s := by
    intro i j hij
    change (s i : ℝ) ≤ (s j : ℝ)
    rw [hs, hs]
    exact hm hij
  let Y : Fin n → Ω → ℝ := fun k w => B (s k.succ) w - B (s k.castSucc) w
  let V : Fin n → ℝ≥0 := fun k => nndist (s k.succ : ℝ) (s k.castSucc : ℝ)
  have hV (k) : (V k : ℝ) = t k.succ - t k.castSucc := by
    have hle : k.castSucc ≤ k.succ := Nat.le_succ k.val
    change dist (s k.succ : ℝ) (s k.castSucc : ℝ) = _
    rw [Real.dist_eq, hs, hs, abs_of_nonneg (sub_nonneg.mpr (hm hle))]
  have hl (k) : HasLaw (Y k) (gaussianReal 0 (V k)) μ :=
    h.hasLaw_sub (s k.succ) (s k.castSucc)
  have hind : iIndepFun Y μ := h.hasIndepIncrements n s hmono
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hY : ∀ k, AEMeasurable (Y k) μ := fun k => (hl k).aemeasurable
  let F : Fin n → ℝ → ℂ := fun k y => Complex.exp (↑(a k) * ↑y * Complex.I)
  have hF (k) : Continuous (F k) := by unfold F; fun_prop
  let Z := fun w => Complex.exp (↑(x w) * Complex.I)
  have hZ : Integrable Z μ := by
    have hx : AEMeasurable x μ := by
      change AEMeasurable (fun w => ∑ k : Fin n, a k * Y k w) μ
      fun_prop
    exact (integrable_const (1 : ℝ)).mono (by unfold Z; fun_prop) (by simp [Z])
  have hchar : (∫ w, Z w ∂μ) = ↑(Real.exp (-(1 : ℝ) * v / 2)) := by
    calc
      _ = ∫ w, ∏ k, F k (Y k w) ∂μ := by
        apply integral_congr_ae
        filter_upwards with w
        simp only [Z, x, Y, s, F, Complex.ofReal_sum, Finset.sum_mul,
          Complex.exp_sum, Complex.ofReal_mul]
      _ = ∏ k, ∫ w, F k (Y k w) ∂μ :=
        hind.integral_fun_prod_comp hY (fun k => (hF k).aestronglyMeasurable)
      _ = ∏ k, Complex.exp (-(V k : ℂ) * (a k : ℂ)^2 / 2) := by
        apply Finset.prod_congr rfl
        exact fun k _ => centered_increment_exp (hl k) (a k)
      _ = _ := by
        rw [← Complex.exp_sum, Complex.ofReal_exp]
        apply congrArg Complex.exp
        simp only [v, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_pow,
          Complex.ofReal_ofNat, Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        rw [hV, Complex.ofReal_sub]
        ring
  have hr : (∫ w, (Z w).re ∂μ) = (∫ w, Z w ∂μ).re := integral_re hZ
  have hi : (∫ w, (Z w).im ∂μ) = (∫ w, Z w ∂μ).im := integral_im hZ
  rw [hchar] at hr hi
  exact ⟨by simpa only [Z, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] using hr,
         by simpa only [Z, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] using hi⟩

#print axioms brownian_characteristic
end
