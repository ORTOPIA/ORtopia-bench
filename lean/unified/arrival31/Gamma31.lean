import Start
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
namespace Live491.Gamma
open ArrivalLearning MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
variable {p : Parameter} (d : Input p)

-- Use the normalization integral over the whole real line, exactly
-- as in ArrivalLearning.prior. The kernel vanishes off (0, ∞).
def mass (a r : ℝ) : ℝ := ∫ x, gammaKernel a r x

theorem evalMass {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    mass a r = Real.Gamma a / r ^ a := by
  have eq : gammaKernel a r = (Ioi (0:ℝ)).indicator
      (fun x => x ^ (a-1) * Real.exp (-(r*x))) := by
    funext x
    simp only [gammaKernel,Set.indicator,Set.mem_Ioi,neg_mul]
  rw [mass,eq,integral_indicator measurableSet_Ioi,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr,
    Real.div_rpow zero_le_one hr.le,Real.one_rpow]
  ring

theorem massPos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    0 < mass a r := by
  rw [evalMass ha hr]
  exact div_pos (Real.Gamma_pos_of_pos ha) (Real.rpow_pos_of_pos hr _)

theorem signs (n : Nat) {b : ℝ} (hb : 0 ≤ b) :
    0 < shape d + (n:ℝ) ∧ 0 < rate d + b := by
  obtain ⟨i,hi⟩ := active d
  obtain ⟨r,a⟩ := homogeneous d i hi
  rw [r,a]
  exact ⟨add_pos_of_pos_of_nonneg (d.valid.2.2 i).1 (Nat.cast_nonneg _),
    add_pos_of_pos_of_nonneg (d.valid.2.2 i).2.1 hb⟩

theorem kernelNonneg (a r x : ℝ) : 0 ≤ gammaKernel a r x := by
  unfold gammaKernel
  split
  · rename_i h
    exact mul_nonneg (Real.rpow_nonneg h.le _) (Real.exp_pos _).le
  · exact le_rfl

def posterior (n : Nat) (b x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gammaKernel (shape d + n) (rate d+b) x / mass (shape d+n) (rate d+b))

theorem normalized (n : Nat) {b : ℝ} (hb : 0 ≤ b) :
    (∫⁻ x : ℝ, posterior d n b x) = 1 := by
  obtain ⟨a,r⟩ := signs d n hb
  have pos := massPos a r
  have hi : Integrable (gammaKernel (shape d+n) (rate d+b)) volume := by
    by_contra h
    exact pos.ne' (integral_undef h)
  unfold posterior
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (Filter.eventually_of_forall
      (fun x => div_nonneg (kernelNonneg _ _ x) pos.le)), integral_div]
  change ENNReal.ofReal (mass (shape d+n) (rate d+b) / mass (shape d+n) (rate d+b)) = 1
  rw [div_self pos.ne',ENNReal.ofReal_one]

theorem starts (x : ℝ) : prior d x = posterior d 0 0 x := by
  unfold prior posterior
  simp only [Nat.cast_zero,add_zero]
  have nn (i : Fin p.components) : 0 ≤ d.weight i * gammaKernel (d.shape i) (d.rate i) x /
      (∫ y, gammaKernel (d.shape i) (d.rate i) y) :=
    div_nonneg (mul_nonneg (d.valid.2.2 i).2.2 (kernelNonneg _ _ _))
      (massPos (d.valid.2.2 i).1 (d.valid.2.2 i).2.1).le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => nn i)]
  congr 1
  calc
    _ = ∑ i, d.weight i * (gammaKernel (shape d) (rate d) x / mass (shape d) (rate d)) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases (d.valid.2.2 i).2.2.eq_or_lt with z|h
      · simp [← z]
      · obtain ⟨e,f⟩ := homogeneous d i h
        rw [e,f,← mul_div_assoc]
        rfl
    _ = _ := by rw [← Finset.sum_mul,d.sumWeight,one_mul]

def prediction (n : Nat) (b u : ℝ) : ℝ :=
  ((rate d+b)/(rate d+b+u-b)) ^ (shape d+(n:ℝ)) *
    (shape d+(n:ℝ)) / (rate d+b+u-b)

theorem massRatio {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) :
    mass (a+1) s / mass a r = (r/s)^a * a / s := by
  rw [evalMass (by linarith : 0 < a+1) hs,evalMass ha hr,Real.Gamma_add_one ha.ne',
      Real.rpow_add_one hs.ne',Real.div_rpow hr.le hs.le]
  have g := (Real.Gamma_pos_of_pos ha).ne'
  have r' := (Real.rpow_pos_of_pos hr a).ne'
  have s' := (Real.rpow_pos_of_pos hs a).ne'
  field_simp [g,r',s']
  ring

theorem kernelStep (a r e x : ℝ) :
    gammaKernel a r x * (x * Real.exp (-e*x)) = gammaKernel (a+1) (r+e) x := by
  by_cases hx : 0 < x
  · simp only [gammaKernel,if_pos hx]
    rw [show a + 1 - 1 = a - 1 + 1 by ring,Real.rpow_add_one hx.ne',
        show -(r+e)*x = -r*x + -e*x by ring,Real.exp_add]
    ring
  · simp [gammaKernel,hx]

theorem ratio (n : Nat) {b u : ℝ} (hb : 0 ≤ b) (hu : b ≤ u) :
    prediction d n b u =
      mass (shape d + (n:ℝ) + 1) (rate d + u) / mass (shape d + n) (rate d + b) := by
  obtain ⟨a,r⟩ := signs d n hb
  rw [massRatio a r (signs d n (hb.trans hu)).2,prediction,
    show rate d + b + u - b = rate d + u by ring]

theorem positive (n : Nat) {b u : ℝ} (hb : 0 ≤ b) (hu : b ≤ u) :
    0 < prediction d n b u := by
  obtain ⟨a,r⟩ := signs d n hb
  rw [ratio d n hb hu]
  exact div_pos (massPos (by linarith) (signs d n (hb.trans hu)).2) (massPos a r)

-- The jump likelihood uses the exposure increment, not calendar time.
-- Pointwise disintegration also handles x ≤ 0, where the prior vanishes.
theorem update (n : Nat) {b u : ℝ} (hb : 0 ≤ b) (hu : b ≤ u) (x : ℝ) :
    posterior d n b x * ENNReal.ofReal (x * Real.exp (-(u-b)*x)) =
      ENNReal.ofReal (prediction d n b u) * posterior d (n+1) u x := by
  obtain ⟨a,r⟩ := signs d n hb
  have m := massPos a r
  have k := massPos (by linarith : 0 < shape d + n + 1) (signs d n (hb.trans hu)).2
  have pos := positive d n hb hu
  unfold posterior
  rw [← ENNReal.ofReal_mul (div_nonneg (kernelNonneg _ _ _) m.le),
      ← ENNReal.ofReal_mul pos.le,ratio d n hb hu]
  congr 1
  rw [div_mul_eq_mul_div,kernelStep,
      show rate d + b + (u-b) = rate d + u by ring,Nat.cast_add,Nat.cast_one,
      ← add_assoc (shape d)]
  field_simp [k.ne',m.ne']
  ring

theorem predictiveDensity (n : Nat) {b u : ℝ} (hb : 0 ≤ b) (hu : b ≤ u) :
    (∫⁻ x : ℝ, posterior d n b x * ENNReal.ofReal (x * Real.exp (-(u-b)*x))) =
      ENNReal.ofReal (prediction d n b u) := by
  simp only [update d n hb hu]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, normalized d (n+1) (hb.trans hu), mul_one]

theorem bayes (n : Nat) {b u : ℝ} (hb : 0 ≤ b) (hu : b ≤ u) (c : ℝ) (hc : 0 ≤ c)
    (v : ℝ → ℝ≥0∞) :
    (∫⁻ x : ℝ, posterior d n b x * ENNReal.ofReal (x * Real.exp (-(u-b)*x) * c) * v x) =
      ENNReal.ofReal (prediction d n b u * c) * ∫⁻ x, posterior d (n+1) u x * v x := by
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_mul' hc, ← mul_assoc,update d n hb hu,ENNReal.ofReal_mul' hc]
  ac_rfl

-- Accumulated likelihood after n accepted arrivals and total exposure b.
def weight (n : Nat) (b x : ℝ) := prior d x * ENNReal.ofReal (x^n * Real.exp (-b*x))

theorem evidenceFactor (n : Nat) (b : ℝ) (hb : 0 ≤ b) (x : ℝ) :
    weight d n b x =
      ENNReal.ofReal (mass (shape d+n) (rate d+b) / mass (shape d) (rate d)) *
      posterior d n b x := by
  obtain ⟨a,r⟩ := signs d 0 (le_refl (0:ℝ))
  simp only [Nat.cast_zero,add_zero] at a r
  have m := massPos a r
  have k := massPos (signs d n hb).1 (signs d n hb).2
  have e : gammaKernel (shape d) (rate d) x * (x^n * Real.exp (-b*x)) =
      gammaKernel (shape d+n) (rate d+b) x := by
    by_cases hx : 0 < x
    · simp only [gammaKernel,if_pos hx]
      rw [show shape d + n - 1 = shape d - 1 + n by ring,
          Real.rpow_add hx, Real.rpow_natCast,
          show -(rate d+b)*x = -rate d*x + -b*x by ring,Real.exp_add]
      ring
    · simp [gammaKernel,hx]
  rw [weight,starts]
  simp only [posterior,Nat.cast_zero,add_zero]
  rw [← ENNReal.ofReal_mul (div_nonneg (kernelNonneg _ _ _) m.le),
      ← ENNReal.ofReal_mul (div_nonneg k.le m.le)]
  congr 1
  rw [div_mul_eq_mul_div,e]
  field_simp [k.ne',m.ne']
  ring

def evidence (n : Nat) (b : ℝ) := ∫⁻ x, weight d n b x

theorem evidenceMass (n : Nat) {b : ℝ} (hb : 0 ≤ b) :
    evidence d n b =
      ENNReal.ofReal (mass (shape d+n) (rate d+b) / mass (shape d) (rate d)) := by
  simp only [evidence,evidenceFactor d n b hb]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,normalized d n hb,mul_one]

theorem evidenceRatio (n : Nat) {b u : ℝ} (hb : 0 ≤ b) (hu : b ≤ u) :
    evidence d (n+1) u / evidence d n b = ENNReal.ofReal (prediction d n b u) := by
  obtain ⟨a,r⟩ := signs d 0 (le_refl (0:ℝ))
  simp only [Nat.cast_zero,add_zero] at a r
  have m := massPos a r
  have k := massPos (signs d n hb).1 (signs d n hb).2
  rw [evidenceMass d (n+1) (hb.trans hu),evidenceMass d n hb,
      ← ENNReal.ofReal_div_of_pos (div_pos k m),ratio d n hb hu,Nat.cast_add,Nat.cast_one,
      ← add_assoc (shape d)]
  congr 1
  field_simp [k.ne',m.ne']
  all_goals ring

-- Compute the very same Bellman operator by integrating the posterior.
-- The continuation need not be bounded or finite.
def integrateRate (x : Price p) (f : Flow p) (i : Fin p.units)
    (next : StateValue) (b : ℝ) (s : Bool) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, if t ≥ 0 then
    let u := f i b t
    let price := atExposure x i u
    ENNReal.ofReal (Real.exp (-d.discount*t)) *
      ((∫⁻ h : ℝ, posterior d i.val b h * ENNReal.ofReal (h * Real.exp (-(u-b)*h))) *
        ENNReal.ofReal (Real.exp (-d.willingnessRate * max price 0))) *
      (ENNReal.ofReal (if s=true then price else -price) + next u s)
    else 0

theorem integrate (x : Price p) (f : Flow p) (i : Fin p.units)
    (next : StateValue) (b : ℝ) (s : Bool) (hb : 0 ≤ b)
    (inc : ∀ t, 0 ≤ t → b ≤ f i b t) :
    integrateRate d x f i next b s = bellman d x f i next b s := by
  unfold integrateRate bellman
  apply lintegral_congr
  intro t
  by_cases ht : t ≥ 0
  · rw [if_pos ht, if_pos ht]
    dsimp only
    rw [predictiveDensity d i.val hb (inc t ht),
        ← ENNReal.ofReal_mul' (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  · rw [if_neg ht, if_neg ht]

theorem submittedRow (x : Price p) (f : Flow p) (w : Table p)
    (h : (submitted p).feasible d (x,f,w)) (i : Fin p.units) (b : ℝ) (s : Bool) (hb : 0 ≤ b) :
    w i.castSucc b s = integrateRate d x f i (w i.succ) b s := by
  rw [recurrence d x f w h i b s hb,integrate d x f i _ b s hb (fun t ht => (h.2.2.1 i b t ⟨ht,hb⟩).2)]

theorem referenceRow (r : Realization p) (h : (WholeReference.model p).feasible d r)
    (i : Fin p.units) (b : ℝ) (s : Bool) (hb : 0 ≤ b) :
    table d (published r) r.exposure i.castSucc b s =
      integrateRate d (published r) r.exposure i (table d (published r) r.exposure i.succ) b s :=
  submittedRow d _ _ _ (extend d r h) i b s hb

end
end Live491.Gamma
