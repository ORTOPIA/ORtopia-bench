import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Search506
-- One class, one server, one basic activity; x*=1, y=z=c=M=Pi=G=1, h=1.
-- The two offsets (both arrival and service) are +511 or -511.
def rate (o r : ℝ) := 1 + o/r
def drift (o r : ℝ) := r*(rate o r - rate o r * 1)
def variance := (((1/2:ℝ)^2 + (3/2)^2)/2 - 1)
def cov := (1:ℝ) * (1*variance + 1*variance*1) * 1

theorem projections : (∀ r : ℝ, 512 ≤ r →
      0 < rate 511 r ∧ 0 < rate (-511) r ∧ drift 511 r = 0 ∧ drift (-511) r = 0) ∧
    cov = 1/2 ∧ (1:ℝ) + |(-511:ℝ)|/1 = 512 ∧
    rate 511 512 = 1023/512 ∧ rate (-511) 512 = 1/512 ∧
    (1/2)/rate 511 512 ≤ 1/3 ∧ 2/3 < (3/2)/rate 511 512 ∧
    (1/2)/rate (-511) 512 = 256 := by
  refine ⟨?_, by norm_num [cov,variance], by norm_num, by norm_num [rate],
    by norm_num [rate], by norm_num [rate], by norm_num [rate], by norm_num [rate]⟩
  intro r hr
  have h : 0 < r := by linarith
  have e : (-1:ℝ) < -511/r := (lt_div_iff h).mpr (by linarith)
  simp only [drift,rate,mul_one,sub_self,mul_zero]
  refine ⟨by positivity, by linarith, ?_⟩
  simp

-- Physical time s = r^2 t, gamma = 2*r^2. Common positive factor 1/r^3 omitted.
-- Ioi instead of Ici changes no Lebesgue integral.
def bill (q : ℝ → ℝ) :=
  ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-2*s)*q s)

theorem fast (q : ℝ → ℝ) (h : ∀ s ∈ Icc (1/3:ℝ) (2/3), 1 ≤ q s) :
    ENNReal.ofReal (1/48) ≤ bill q := by
  let A := Icc (1/3:ℝ) (2/3)
  have incl : A ⊆ Ioi (0:ℝ) := fun _ hs => lt_of_lt_of_le (by norm_num) hs.1
  calc
    _ = ∫⁻ _s in A, ENNReal.ofReal (1/16) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      dsimp only [A]
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ ∫⁻ s in A, ENNReal.ofReal (Real.exp (-2*s)*q s) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet A)] with s hs
      have ht := hs.2
      have hu : 1/2 ≤ Real.exp (-s/2) := by linarith [Real.add_one_le_exp (-s/2)]
      have hv : 1/4 ≤ Real.exp (-s) := by
        have e := Real.exp_add (-s/2) (-s/2)
        rw [show -s/2 + -s/2 = -s by ring] at e
        nlinarith
      have hw : 1/16 ≤ Real.exp (-2*s) := by
        have e := Real.exp_add (-s) (-s)
        rw [show -s + -s = -2*s by ring] at e
        nlinarith
      exact ENNReal.ofReal_le_ofReal (by nlinarith [h s hs])
    _ ≤ bill q := lintegral_mono_set incl

theorem slow (q : ℝ → ℝ) (h : ∀ s : ℝ, 0 < s → q s ≤ s/256) :
    bill q ≤ ENNReal.ofReal (1/256) := by
  have hi : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi 0) :=
    by
      by_contra hn
      have hz : (∫ s : ℝ in Ioi (0:ℝ), Real.exp (-s)) = 0 := integral_undef hn
      rw [integral_exp_neg_Ioi_zero] at hz
      norm_num at hz
  calc
    _ ≤ ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-s)*(1/256)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with s hs
      have he : Real.exp (-2*s) * Real.exp s = Real.exp (-s) := by
        rw [← Real.exp_add]; ring_nf
      apply ENNReal.ofReal_le_ofReal
      rw [← he]
      have hx : q s ≤ Real.exp s * (1/256) := by linarith [h s hs, Real.add_one_le_exp s]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.integrable.mul_const (1/256))
        (ae_of_all _ (fun s => by dsimp; positivity))]
      have e : (fun s : ℝ => Real.exp (-s)*(1/256)) =
          fun s : ℝ => (1/256:ℝ) • Real.exp (-s) := by
        funext s
        rw [smul_eq_mul,mul_comm]
      rw [e,integral_smul,integral_exp_neg_Ioi_zero]
      norm_num

-- Mechanical consequences of the renewal clocks, valid even for anticipative allocations.
-- fast event: first arrival short AND first potential service long.
theorem forced (A S : ℝ → ℕ) (T : ℝ → ℝ)
    (arr : ∀ s, (1/2)/rate 511 512 ≤ s → 1 ≤ A s)
    (srv : ∀ s, s < (3/2)/rate 511 512 → S s = 0)
    (cap : ∀ s, 0 ≤ s → T s ≤ s) :
    ENNReal.ofReal (1/48) ≤ bill (fun s => (A s : ℝ) - S (T s)) := by
  apply fast
  intro s hs
  obtain ⟨hl,hu⟩ := hs
  have ha := arr s (by norm_num [rate]; linarith)
  have ht := cap s (by linarith)
  have hb := srv (T s) (by norm_num [rate]; linarith)
  simp only [hb,Nat.cast_zero,sub_zero]
  exact_mod_cast ha

theorem slow_count (A : ℝ → ℕ) (epoch : ℕ → ℝ) (h₀ : epoch 0 = 0)
    (gaps : ∀ n, (1/2)/rate (-511) 512 ≤ epoch (n+1)-epoch n)
    (count : ∀ s, 0 < s → epoch (A s) ≤ s) :
    bill (fun s => (A s : ℝ)) ≤ ENNReal.ofReal (1/256) := by
  have bound (n : ℕ) : (n:ℝ)*256 ≤ epoch n := by
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      have h := gaps n
      norm_num [rate] at h
      rw [Nat.cast_succ]
      linarith
  apply slow
  intro s hs
  linarith [bound (A s),count s hs]

theorem separate {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (event : Set Ω) (hm : MeasurableSet event) (hp : P event = ENNReal.ofReal (1/4))
    (a b : Ω → ℝ → ℝ) (ha : ∀ w ∈ event, ENNReal.ofReal (1/48) ≤ bill (a w))
    (hb : ∀ w, bill (b w) ≤ ENNReal.ofReal (1/256)) :
    (∫⁻ w, bill (b w) ∂P) < ∫⁻ w, bill (a w) ∂P := by
  calc
    _ ≤ ∫⁻ _w, ENNReal.ofReal (1/256) ∂P := lintegral_mono hb
    _ = ENNReal.ofReal (1/256) := by simp
    _ < ENNReal.ofReal (1/192) := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    _ = ∫⁻ _w in event, ENNReal.ofReal (1/48) ∂P := by
      rw [lintegral_const,Measure.restrict_apply_univ,hp,← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ ∫⁻ w in event, bill (a w) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm] with w hw
      exact ha w hw
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)

-- The two first-clock events are observable or not depending on the filtration.
-- The bound only uses their independence under the primitive law, never anticipative use.
def scaled (J : ℝ≥0∞) := ENNReal.ofReal (1/(512:ℝ)^3) * J
theorem finite_network_gap {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (short long : Set Ω)
    (hs : MeasurableSet short) (hl : MeasurableSet long)
    (ha : P short = ENNReal.ofReal (1/2)) (hb : P long = ENNReal.ofReal (1/2))
    (indep : P (short ∩ long) = P short * P long)
    (A S B : Ω → ℝ → ℕ) (epochs : Ω → ℕ → ℝ)
    (arr : ∀ w ∈ short, ∀ s, (1/2)/rate 511 512 ≤ s → 1 ≤ A w s)
    (srv : ∀ w ∈ long, ∀ s, s < (3/2)/rate 511 512 → S w s = 0)
    (initial : ∀ w, epochs w 0 = 0)
    (gaps : ∀ w n, (1/2)/rate (-511) 512 ≤ epochs w (n+1)-epochs w n)
    (count : ∀ w s, 0 < s → epochs w (B w s) ≤ s) :
    (∫⁻ w, bill (fun s => (B w s : ℝ)) ∂P) ≤ ENNReal.ofReal (1/256) ∧
    ENNReal.ofReal (1/256) < ENNReal.ofReal (1/192) ∧
    ∀ T : Ω → ℝ → ℝ, (∀ w s, 0 ≤ s → T w s ≤ s) →
      ENNReal.ofReal (1/192) ≤
        ∫⁻ w, bill (fun s => (A w s : ℝ) - S w (T w s)) ∂P := by
  have hp : P (short ∩ long) = ENNReal.ofReal (1/4) := by
    rw [indep,ha,hb,← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine ⟨?_,(ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num),?_⟩
  · calc
      _ ≤ ∫⁻ _w, ENNReal.ofReal (1/256) ∂P :=
        lintegral_mono (fun w => slow_count (B w) (epochs w) (initial w) (gaps w) (count w))
      _ = _ := by simp
  · intro T cap
    calc
      _ = ∫⁻ _w in short ∩ long, ENNReal.ofReal (1/48) ∂P := by
        rw [lintegral_const,Measure.restrict_apply_univ,hp,← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ ≤ ∫⁻ w in short ∩ long, bill (fun s => (A w s : ℝ) - S w (T w s)) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hs.inter hl)] with w hw
        exact forced (A w) (S w) (T w) (arr w hw.1) (srv w hw.2) (cap w)
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
#print axioms finite_network_gap
#print axioms projections
#print axioms fast
#print axioms slow
#print axioms forced
#print axioms slow_count
#print axioms separate
-- Actual two-point sequences: first index 0, true denotes a short duration.
def duration (short : Bool) : ℝ := if short then 1/2 else 3/2
def epochs (x : ℕ → Bool) (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => epochs x r n + duration (x n)/r

theorem standardized : (duration true + duration false)/2 = 1 ∧
    (duration true^2 + duration false^2)/2 = 1 + 1/4 := by
  norm_num [duration]

lemma exceed (x : ℕ → Bool) (r t : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, t < epochs x r (n+1) := by
  have b (n : ℕ) : (n:ℝ)/2 ≤ epochs x r n * r := by
    induction n with
    | zero => simp [epochs]
    | succ n ih =>
      have hn : (1:ℝ)/2 ≤ duration (x n) := by cases x n <;> norm_num [duration]
      rw [epochs, Nat.cast_succ, add_mul, div_mul_cancel₀ _ hr.ne']
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*t*r)
  have h := b (n+1)
  rw [Nat.cast_succ] at h
  exact ⟨n,lt_of_mul_lt_mul_right (by linarith : t*r < epochs x r (n+1)*r) hr.le⟩

-- First not-yet-completed epoch minus one; equivalently the number already completed.
def clock (x : ℕ → Bool) (r : ℝ) (hr : 0 < r) (t : ℝ) :=
  Nat.find (exceed x r t hr)

lemma bracket (x : ℕ → Bool) (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t) :
    epochs x r (clock x r hr t) ≤ t ∧ t < epochs x r (clock x r hr t + 1) := by
  have h := exceed x r t hr
  have lo : epochs x r (Nat.find h) ≤ t := by
    cases eq : Nat.find h with
    | zero => simpa [epochs] using ht
    | succ n =>
      have h₀ : n < Nat.find h := by omega
      exact le_of_not_gt (Nat.find_min h h₀)
  exact ⟨lo, Nat.find_spec h⟩

def fastClock (x : ℕ → Bool) := clock x (rate 511 512) (by norm_num [rate])
def slowClock (x : ℕ → Bool) := clock x (rate (-511) 512) (by norm_num [rate])
lemma first_arrival (x : ℕ → Bool) (hx : x 0 = true) (s : ℝ)
    (hs : (1/2)/rate 511 512 ≤ s) : 1 ≤ fastClock x s := by
  have he : epochs x (rate 511 512) 1 ≤ s := by simpa [epochs,hx,duration] using hs
  have h : s < epochs x (rate 511 512) (fastClock x s+1) :=
    Nat.find_spec (exceed x (rate 511 512) s (by norm_num [rate]))
  by_contra hn
  rw [show fastClock x s = 0 by omega] at h
  exact not_lt.mpr he h

lemma first_service (x : ℕ → Bool) (hx : x 0 = false) (s : ℝ)
    (hs : s < (3/2)/rate 511 512) : fastClock x s = 0 := by
  have he : s < epochs x (rate 511 512) (0+1) := by simpa [epochs,hx,duration] using hs
  have h : fastClock x s ≤ 0 :=
    Nat.find_min' (exceed x (rate 511 512) s (by norm_num [rate])) he
  omega

-- No restriction on later correlations is used; in particular this holds for
-- the specified two independent iid sequences. The slow allocation is identically zero.
theorem two_point_gap {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (a u : Ω → ℕ → Bool)
    (hs : MeasurableSet {w | a w 0 = true}) (hl : MeasurableSet {w | u w 0 = false})
    (ha : P {w | a w 0 = true} = ENNReal.ofReal (1/2))
    (hb : P {w | u w 0 = false} = ENNReal.ofReal (1/2))
    (indep : P ({w | a w 0 = true} ∩ {w | u w 0 = false}) =
      P {w | a w 0 = true} * P {w | u w 0 = false}) :
    (∫⁻ w, bill (fun s => (slowClock (a w) s : ℝ)) ∂P) ≤ ENNReal.ofReal (1/256) ∧
    ENNReal.ofReal (1/256) < ENNReal.ofReal (1/192) ∧
    ∀ T : Ω → ℝ → ℝ, (∀ w s, 0 ≤ s → T w s ≤ s) →
      ENNReal.ofReal (1/192) ≤
        ∫⁻ w, bill (fun s => (fastClock (a w) s : ℝ) - fastClock (u w) (T w s)) ∂P := by
  refine finite_network_gap P _ _ hs hl ha hb indep
    (fun w => fastClock (a w)) (fun w => fastClock (u w))
    (fun w => slowClock (a w)) (fun w => epochs (a w) (rate (-511) 512))
    (fun w hw => first_arrival (a w) hw) (fun w hw => first_service (u w) hw)
    (fun _ => rfl) ?_ ?_
  · intro w n
    change (1/2)/rate (-511) 512 ≤ epochs (a w) (rate (-511) 512) (n+1) - epochs (a w) (rate (-511) 512) n
    rw [epochs,add_sub_cancel_left]
    cases a w n <;> norm_num [rate,duration]
  · intro w s hs
    exact (bracket (a w) (rate (-511) 512) (by norm_num [rate]) s hs.le).1

#print axioms standardized
#print axioms bracket
#print axioms first_arrival
#print axioms first_service
#print axioms two_point_gap
end Search506
