import Mathlib.Data.Real.EReal
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Lebesgue
import Mathlib.Tactic

noncomputable section
namespace NewsvendorTail
open MeasureTheory ProbabilityTheory
open scoped ENNReal
def weights : PMF ℕ := geometricPMF (p := (1/2 : ℝ)) (by norm_num) (by norm_num)
def atom (n : ℕ) : ℝ := (geometricPMFReal (1/2 : ℝ) n)⁻¹
def law : Measure ℝ := weights.toMeasure.map atom
theorem atom_meas : Measurable atom := measurable_of_countable _
instance : IsProbabilityMeasure law := isProbabilityMeasure_map atom_meas.aemeasurable
theorem divergent : (∫⁻ x : ℝ, ENNReal.ofReal |x| ∂law) = ⊤ := by
  have measurableAbs : Measurable (fun x : ℝ => ENNReal.ofReal |x|) := ENNReal.measurable_ofReal.comp continuous_abs.measurable
  rw [law, lintegral_map measurableAbs atom_meas,
    lintegral_countable']
  have tag (n : ℕ) :
      ENNReal.ofReal |atom n| * weights.toMeasure {n} = (1 : ℝ≥0∞) := by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    change ENNReal.ofReal |(geometricPMFReal (1/2 : ℝ) n)⁻¹| *
      ENNReal.ofReal (geometricPMFReal (1/2 : ℝ) n) = 1
    have h : 0 < geometricPMFReal (1/2 : ℝ) n := geometricPMFReal_pos (by norm_num) (by norm_num)
    rw [abs_of_pos (inv_pos.mpr h), ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt h)), inv_mul_cancel (ne_of_gt h)]
    norm_num
  simp only [tag, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
theorem inputFailure : ¬ Integrable (fun x : ℝ => x) law := by
  intro h
  have hf := (hasFiniteIntegral_iff_norm _).1 h.2
  simp only [Real.norm_eq_abs, divergent] at hf
  exact lt_irrefl _ hf
def score (p : Measure ℝ) (b h q : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (b * max (x-q) 0 + h * max (q-x) 0) ∂p
def reference (p : Measure ℝ) (q : ℝ) (z : ℝ≥0∞) := 0 ≤ q ∧ score p 1 1 q = z
def candidate (p : Measure ℝ) (q : ℝ) (z : ℝ≥0∞) :=
  Integrable (fun x : ℝ => x) p ∧ reference p q z
theorem whole : reference law 0 ⊤ ∧ ¬candidate law 0 ⊤ := by
  have lossEq (x : ℝ) : 1 * max (x-0) 0 + 1 * max (0-x) 0 = |x| := by
    by_cases hx : 0 ≤ x
    · simp [hx,abs_of_nonneg hx,neg_nonpos.mpr hx]
    · have hn := le_of_not_ge hx
      simp [hn,abs_of_nonpos hn,neg_nonneg.mpr hn]
  refine ⟨⟨le_rfl,?_⟩,fun hc => inputFailure hc.1⟩
  simpa only [score,lossEq] using divergent
#print axioms whole
#print axioms divergent
#print axioms inputFailure
end NewsvendorTail
end


noncomputable section
namespace AmericanPutTail
open MeasureTheory
open NewsvendorTail
open scoped ENNReal

-- The stock and variance are always zero, K = δ = 1, no dividends.
-- Use the discrete-law branch. All three coordinates at date zero are fixed.
def rate (t : Fin 3) (x : ℝ) : ℝ := if t = 1 then - Real.log (max 1 |x|) else 0
def discount (t : Fin 3) (x : ℝ) := Real.exp (-∑ i : Fin 3, if i < t then rate i x else 0)
def exercise (t : Fin 3) (_ : ℝ) : Bool := decide (t = 2)
def reward (x : ℝ) := ∑ t : Fin 3, if exercise t x then discount t x * (1-0) else 0
def upper (x : ℝ) := ∑ t : Fin 3, discount t x * max ((1:ℝ)-0) 0
theorem known (m : MeasurableSpace ℝ) (t : Fin 3) : @Measurable ℝ Bool m _ (exercise t) := by
  change @Measurable ℝ Bool m _ (fun _ => decide (t = 2))
  exact measurable_const
theorem once (x : ℝ) : ∑ t : Fin 3, (if exercise t x then (1:ℕ) else 0) = 1 := by
  simp [Fin.sum_univ_three,exercise]
theorem dataOK (t : Fin 3) : Measurable (rate t) := by
  by_cases h : t = 1
  · change Measurable (fun x : ℝ => if t = 1 then -Real.log (max 1 |x|) else 0)
    simp only [if_pos h]
    exact ((Real.measurable_log.comp (continuous_const.max continuous_abs).measurable).neg :
      Measurable (fun x : ℝ => -Real.log (max (1:ℝ) |x|)))
  · change Measurable (fun x : ℝ => if t = 1 then -Real.log (max 1 |x|) else 0)
    simp only [if_neg h]
    exact measurable_const
theorem terminal (x : ℝ) : reward x = max 1 |x| := by
  have hx : 0 < max 1 |x| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  norm_num [reward,exercise,discount,rate,Fin.sum_univ_three,Real.exp_log hx,show (1 : Fin 3) < 2 by decide,show ¬ (2 : Fin 3) < 1 by decide]
theorem upperBound (x : ℝ) : |x| ≤ upper x := by
  have hx : 0 < max 1 |x| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  norm_num [upper,discount,rate,Fin.sum_univ_three,Real.exp_log hx,show (1 : Fin 3) < 2 by decide,show ¬ (2 : Fin 3) < 1 by decide]
  linarith [le_max_right (1:ℝ) |x|]
theorem whole :
    (∀ x, (∑ t : Fin 3, if exercise t x then (1:ℕ) else 0) = 1) ∧
    (∫⁻ x, ENNReal.ofReal (reward x) ∂law) = ⊤ ∧
    ¬ (∫⁻ x, ENNReal.ofReal (upper x) ∂law) < ⊤ := by
  refine ⟨once, top_unique ?_, not_lt_of_ge ?_⟩
  · rw [← divergent]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal |x| ≤ ENNReal.ofReal (reward x)
    rw [terminal]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · rw [← divergent]
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal (upperBound x)
#print axioms whole
#print axioms dataOK
#print axioms known
end AmericanPutTail
end


noncomputable section
namespace AmericanPrimal
open MeasureTheory
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
abbrev Policy (Ω : Type) (n : ℕ) := Ω → Fin n → Bool
def observedActions (a : Policy Ω n) (t : Fin n) (w : Ω) := fun i : {i : Fin n // i ≤ t} => a w i
def choices (F : Fin n → MeasurableSpace Ω) (a : Policy Ω n) : Prop :=
  (∀ w, (∑ i, if a w i then (1:ℕ) else 0) ≤ 1) ∧
  ∀ t, ∀ S : Set ({i : Fin n // i ≤ t} → Bool), @MeasurableSet Ω (F t) {w | observedActions a t w ∈ S}
def period (rate : Ω → Fin n → ℝ) (δ : ℝ) (w : Ω) (t : Fin n) :=
  Real.exp (-δ * (∑ i : Fin n, if i < t then rate w i else 0))
def refPay (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) (a : Policy Ω n) (w : Ω) :=
  ∑ t, if a w t then period rate δ w t * (K-stock w t) else 0
def submittedPay (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) (a : Policy Ω n) (w : Ω) :=
  ∑ t, -(period rate δ w t) * (stock w t-K) * (if a w t then 1 else 0)
def upper (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) (w : Ω) :=
  ∑ t, period rate δ w t * max (K-stock w t) 0
theorem pays (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) (a : Policy Ω n) :
    submittedPay rate stock δ K a = refPay rate stock δ K a := by
  funext w
  apply Finset.sum_congr rfl
  intro t _
  cases he : a w t <;> simp [he] <;> ring
theorem bounded (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) (a : Policy Ω n) (w : Ω) :
    refPay rate stock δ K a w ≤ upper rate stock δ K w := by
  apply Finset.sum_le_sum
  intro t _
  have hp : 0 ≤ period rate δ w t := (Real.exp_pos _).le
  cases he : a w t
  · exact mul_nonneg hp (le_max_right _ _)
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hp

def expected (P : Measure Ω) (X : Ω → ℝ) : Option EReal :=
  let pos := ∫⁻ w, ENNReal.ofReal (X w) ∂P
  let neg := ∫⁻ w, ENNReal.ofReal (-(X w)) ∂P
  if pos = ⊤ ∧ neg = ⊤ then none else some ((pos : EReal) - (neg : EReal))
theorem decline (F : Fin n → MeasurableSpace Ω) (rate stock : Ω → Fin n → ℝ) (δ K : ℝ) :
    choices F (fun _ _ => false) ∧ refPay rate stock δ K (fun _ _ => false) = (fun _ => 0) := by
  constructor
  · constructor
    · intro w; simp
    · intro t S
      change @MeasurableSet Ω (F t) ((fun _ : Ω => (fun _ : {i : Fin n // i ≤ t} => false)) ⁻¹' S)
      by_cases h : (fun _ : {i : Fin n // i ≤ t} => false) ∈ S
      · simp [h]
      · simp [h]
  · funext w; simp [refPay]
theorem whole (m : MeasurableSpace Ω) (P : @Measure Ω m) (F : Fin n → MeasurableSpace Ω) (rate stock : Ω → Fin n → ℝ)
    (δ K : ℝ) (a : Policy Ω n) (z : Option EReal) :
    (choices F a ∧ @expected Ω m P (refPay rate stock δ K a) = z) ↔
    (choices F a ∧ (∀ w, submittedPay rate stock δ K a w ≤ upper rate stock δ K w) ∧
      @expected Ω m P (submittedPay rate stock δ K a) = z) := by
  rw [pays]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h,bounded rate stock δ K a,e⟩
  · rintro ⟨h,_,e⟩
    exact ⟨h,e⟩
#print axioms whole
#print axioms decline
end AmericanPrimal
end

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AmericanAudit
-- The input contains a joint distribution of event marks and grid paths even if no SDE is supplied.
def refDates (calendar mark : ℝ) := 0 ≤ mark ∧ mark ≤ 1 ∧ mark = calendar
def submittedDates (continuous : Bool) (calendar mark : ℝ) :=
  0 ≤ calendar ∧ calendar ≤ 1 ∧ 0 ≤ mark ∧ mark ≤ 1 ∧ (continuous = true → mark = calendar)
theorem calendarWitness : submittedDates false (1/2) 1 ∧ ¬refDates (1/2) 1 := by
  norm_num [submittedDates,refDates]
-- The market has two exercise dates, unit strike, unit stock, zero short rates, zero variance,
-- a one-point probability space, and a zero dividend. All rewards and continuations are zero.
theorem allValuesZero {Ω : Type} (a : AmericanPrimal.Policy Ω 2) :
    AmericanPrimal.refPay (fun _ _ => 0) (fun _ _ => 1) 1 1 a = fun _ => 0 := by
  funext w
  simp [AmericanPrimal.refPay]
theorem calendarWhole {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin 2 → MeasurableSpace Ω) :
    submittedDates false (1/2) 1 ∧ ¬refDates (1/2) 1 ∧
    (∃ a : AmericanPrimal.Policy Ω 2, AmericanPrimal.choices F a) ∧
    ∀ a : AmericanPrimal.Policy Ω 2, @AmericanPrimal.expected Ω m P
      (AmericanPrimal.refPay (fun _ _ => 0) (fun _ _ => 1) 1 1 a) = some 0 := by
  refine ⟨calendarWitness.1,calendarWitness.2,⟨_,(AmericanPrimal.decline F (fun _ _ => 0) (fun _ _ => 1) 1 1).1⟩,?_⟩
  intro a
  simp [allValuesZero,AmericanPrimal.expected]
theorem extension (spent stop : Bool) : ((!spent || !stop) = true) ↔ (spent = true → stop = false) := by
  cases spent <;> cases stop <;> decide
-- If spent, the only continuation is zero; if unspent, stopping earns signed payoff g
-- while declining earns c. The terminal case is c=0. Extended nonnegative c is permitted.
def actions (spent : Bool) : Set Bool := {stop | spent = true → stop = false}
def actionValue (g c : EReal) (stop : Bool) := if stop then g else c
theorem unspent (g c : EReal) :
    IsGreatest (actionValue g c '' actions false) (max g c) := by
  constructor
  · rcases le_total g c with h|h
    · exact ⟨false,by simp [actions],by simp [actionValue,max_eq_right h]⟩
    · exact ⟨true,by simp [actions],by simp [actionValue,max_eq_left h]⟩
  · rintro _ ⟨t,_,rfl⟩
    cases t <;> simp [actionValue]
theorem spent (g : EReal) :
    IsGreatest (actionValue g 0 '' actions true) 0 := by
  constructor
  · exact ⟨false,by simp [actions],rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    have he : t = false := ht rfl
    simp [he,actionValue]
theorem nonnegative (g c : EReal) (h : 0 ≤ c) : 0 ≤ max g c :=
  h.trans (le_max_right _ _)
theorem expectedDomain {Ω : Type} [MeasurableSpace Ω] (p : Measure Ω) (y : Ω → ℝ) :
    (AmericanPrimal.expected p y).isSome = true ↔
      ((∫⁻ w, ENNReal.ofReal (y w) ∂p) < ⊤ ∨ (∫⁻ w, ENNReal.ofReal (-(y w)) ∂p) < ⊤) := by
  classical
  unfold AmericanPrimal.expected
  dsimp only
  split_ifs with h
  · simp_all
  · simp only [Option.isSome_some, true_iff]
    by_contra hn
    push_neg at hn
    exact h ⟨top_unique hn.1,top_unique hn.2⟩
#print axioms calendarWhole
#print axioms extension
#print axioms unspent
#print axioms spent
#print axioms nonnegative
#print axioms expectedDomain
end AmericanAudit
end
