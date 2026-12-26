

import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
noncomputable section
namespace Audit530
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
abbrev I (k : ℕ) := Fin (k+1)
abbrev Vec (k : ℕ) := I k → ℝ
abbrev Sample (k : ℕ) := ℝ → Vec k × Vec k × Vec k
variable {k : ℕ}
structure Data (k : ℕ) where
  routing : I k → ℝ
  service : ℝ
  arrivals : ℝ
  vari : Vec k
  beta : Vec k
  thin : Vec k
  start : Vec k
  holding : Vec k
  penalty : Vec k
  discount : ℝ
def hi (d : Data k) (i : I k) := if i=0 then d.beta 0 else d.beta i - d.routing i * d.beta 0
def lo (d : Data k) (i : I k) := hi d i - d.thin i
def covariance (d : Data k) (i j : I k) :=
  if i=0 ∧ j=0 then d.service*(d.vari 0+d.arrivals)
  else if i=0 then -d.service*d.routing j*d.vari 0
  else if j=0 then -d.service*d.routing i*d.vari 0
  else if i=j then d.service*(d.routing i*(1-d.routing i)+d.routing i^2*d.vari 0+d.routing i*d.vari i)
  else d.service*d.routing i*d.routing j*(d.vari 0-1)
def variance (d : Data k) (v : Vec k) := ∑ i, ∑ j, v i * covariance d i j * v j
def dataOK (d : Data k) :=
  0 < d.service ∧ 0 ≤ d.arrivals ∧ 0 < d.discount ∧
  (∀ i, 0 ≤ d.vari i ∧ 0 ≤ d.start i ∧ 0 ≤ d.beta i ∧ 0 ≤ d.thin i ∧
    0 ≤ d.holding i ∧ 0 ≤ d.penalty i) ∧
  (k = 0 ∨ ((∑ i : I k, if i = 0 then 0 else d.routing i) = 1 ∧
      ∀ i, i ≠ 0 → 0 < d.routing i)) ∧
  (∀ i j, covariance d i j = covariance d j i) ∧ (∀ v, v ≠ 0 → 0 < variance d v)
def filtr (s : ℝ) : MeasurableSpace (Sample k) :=
  ⨆ t : Set.Icc 0 s, MeasurableSpace.comap (fun w : Sample k => w t.val) inferInstance
def noise (d : Data k) (P : Measure (Sample k)) :=
  IsProbabilityMeasure P ∧ (∀ᵐ w ∂P, (w 0).1 = 0 ∧ ContinuousOn w (Ici 0)) ∧
  ∀ s t : ℝ, 0 ≤ s → s < t → ∀ A : Set (Sample k), MeasurableSet[filtr s] A →
    ∀ v : Vec k, ∀ B : Set ℝ, MeasurableSet B →
    P (A ∩ {w | (∑ i, v i * ((w t).1 i - (w s).1 i)) ∈ B}) =
    P A * gaussianReal 0 (Real.toNNReal ((t-s)*variance d v)) B
abbrev Policy (k : ℕ) := Vec k → Vec k
def legal (d : Data k) (u : Policy k) :=
  Measurable u ∧ ∀ x : Vec k, (∀ j, 0 ≤ x j) → ∀ i, u x i ∈ Icc (lo d i) (hi d i)
def drifted (d : Data k) (u : Policy k) (w : Sample k) (t : ℝ) (i : I k) :=
  d.start i + (w t).1 i - ∫ s in Icc 0 t, u (w s).2.1 i
def offset (d : Data k) (w : Sample k) (t : ℝ) (i : I k) :=
  if i=0 then 0 else d.routing i * (w t).2.2 0
def reflected (d : Data k) (u : Policy k) (w : Sample k) :=
  (w 0).2.1 = d.start ∧ (w 0).2.2 = 0 ∧ ∀ t : ℝ, 0 ≤ t → ∀ i : I k,
  0 ≤ (w t).2.1 i ∧
  (w t).2.1 i = drifted d u w t i + (w t).2.2 i - offset d w t i ∧
  (w t).2.2 i = sSup ((fun s => max 0 (offset d w s i - drifted d u w s i)) '' (Icc 0 t))
def law (d : Data k) (u : Policy k) (P : Measure (Sample k)) :=
  dataOK d ∧ legal d u ∧ noise d P ∧ ∀ᵐ w ∂P, reflected d u w
def rate (d : Data k) (u : Policy k) (z : Vec k) :=
  ∑ i, (d.holding i * z i + d.penalty i * u z i)
def value (d : Data k) (u : Policy k) (P : Measure (Sample k)) :=
  ∫ w, (∫ s in Ici (0:ℝ), Real.exp (-d.discount*s)*rate d u (w s).2.1) ∂P
theorem fractions (a b x : ℝ) (he : 0 ≤ b) (hx : x ∈ Icc a (a+b)) :
    ∃ q ∈ Icc (0:ℝ) 1, a+b*q=x ∧ (0 < b → ∀ y, a+b*y=x → y=q) := by
  obtain ⟨h,g⟩ := hx
  rcases he.eq_or_lt with e|e
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith,fun f => False.elim (by linarith)⟩
  refine ⟨(x-a)/b,⟨div_nonneg (by linarith) he,(div_le_iff e).mpr (by linarith)⟩,?_,?_⟩
  · rw [mul_div_cancel₀ _ e.ne']; ring
  · intro _ y hy
    rw [eq_div_iff e.ne'];nlinarith
theorem trajectory (d : Data k) (u v : Policy k) (P : Measure (Sample k))
    (h : law d u P) (g : ∀ z : Vec k, (∀ j, 0 ≤ z j) → u z = v z) :
    value d u P = value d v P := by
  apply integral_congr_ae
  filter_upwards [h.2.2.2] with w hw
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have e := g (w t).2.1 (fun i => (hw.2.2 t ht i).1)
  simp [rate,e]
#print axioms fractions
#print axioms trajectory
end Audit530
end

noncomputable section
namespace Audit530
open MeasureTheory Set
variable {k : ℕ}
def clamp (z : Vec k) : Vec k := fun i => max 0 (z i)

theorem clipLegal (d : Data k) (u : Policy k) (h : legal d u) :
    Measurable (u ∘ clamp) ∧ ∀ z i, (u ∘ clamp) z i ∈ Icc (lo d i) (hi d i) := by
  have hc : Continuous (@clamp k) :=
    continuous_pi fun i => continuous_const.max (continuous_apply i)
  exact ⟨h.1.comp hc.measurable,fun z => h.2 _ fun i => le_max_left _ _⟩

theorem lawTransfer (d : Data k) (u v : Policy k) (P : Measure (Sample k))
    (h : law d u P) (hv : Measurable v)
    (e : ∀ z : Vec k, (∀ i, 0 ≤ z i) → u z = v z) :
    law d v P ∧ value d v P = value d u P := by
  refine ⟨⟨h.1,⟨hv, fun z hz => by rw [←e z hz]; exact h.2.1.2 _ hz⟩,h.2.2.1,?_⟩,
    (trajectory d u v P h e).symm⟩
  filter_upwards [h.2.2.2] with w hw
  have eq : drifted d u w = drifted d v w := by
    funext t i
    unfold drifted
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact congrFun (e _ fun j => (hw.2.2 s hs.1 j).1) i
  unfold reflected at hw ⊢
  rw [←eq]; exact hw

theorem noExtraActions (d : Data k) (u : Policy k) (P : Measure (Sample k))
    (h : law d u P) :
    law d (u ∘ clamp) P ∧ value d (u ∘ clamp) P = value d u P := by
  apply lawTransfer d u _ _ h (clipLegal d u h.2.1).1
  intro z hz
  have he : clamp z = z := funext (fun i => max_eq_right (hz i))
  simp [he]

-- Recover complementarity from the running maximum, using only continuity
-- of the state and regulator (both coordinates of the solution).
theorem regulator (d : Data k) (u : Policy k) (w : Sample k) (i : I k)
    (hw : reflected d u w) (hc : ContinuousOn w (Ici 0))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (w s).2.2 i ≤ (w t).2.2 i ∧
    ((w s).2.2 i < (w t).2.2 i → ∃ r ∈ Ioc s t, (w r).2.1 i = 0) := by
  let f (r : ℝ) := max 0 ((w r).2.2 i - (w r).2.1 i)
  have hf : ContinuousOn f (Ici 0) := by
    have g : Continuous (fun z : Vec k × Vec k × Vec k => max 0 (z.2.2 i - z.2.1 i)) :=
      continuous_const.max (((continuous_apply i).comp continuous_snd.snd).sub
        ((continuous_apply i).comp continuous_snd.fst))
    exact g.comp_continuousOn hc
  have rep (r : ℝ) (hr : 0 ≤ r) :
      (w r).2.2 i = sSup (f '' Icc 0 r) := by
    have he : EqOn f (fun v => max 0 (offset d w v i - drifted d u w v i)) (Icc 0 r) := by
      intro v hv
      dsimp [f]
      congr 1
      linarith [(hw.2.2 v hv.1 i).2.1]
    rw [he.image_eq]
    exact (hw.2.2 r hr i).2.2
  have ht := hs.trans hst
  have hmax (r : ℝ) (hr : 0 ≤ r) : IsGreatest (f '' Icc 0 r) ((w r).2.2 i) := by
    have hn := nonempty_Icc.mpr hr
    obtain ⟨x,hx,hb⟩ := isCompact_Icc.exists_isMaxOn hn (hf.mono (Icc_subset_Ici_self))
    have htop : IsGreatest (f '' Icc 0 r) (f x) := by
      refine ⟨⟨x,hx,rfl⟩,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact hb hy
    rw [rep r hr,htop.csSup_eq]
    exact htop
  have H := hmax t ht
  obtain ⟨x,hx,ex⟩ := (hmax s hs).1
  have hn : 0 ≤ (w s).2.2 i := ex ▸ (show 0 ≤ f x from le_max_left _ _)
  refine ⟨H.2 ⟨x,⟨hx.1,hx.2.trans hst⟩,ex⟩,?_⟩
  intro h
  obtain ⟨r,hr,er⟩ := H.1
  have hr' : s < r := lt_of_not_ge fun le => h.not_le ((hmax s hs).2 ⟨r,⟨hr.1,le⟩,er⟩)
  have hrt := H.2 (Set.image_mono (Icc_subset_Icc_right hr.2) (hmax r hr.1).1)
  refine ⟨r,⟨hr',hr.2⟩,?_⟩
  have hr0 := (hw.2.2 r hr.1 i).1
  change max 0 ((w r).2.2 i - (w r).2.1 i) = (w t).2.2 i at er
  rcases max_choice (0:ℝ) ((w r).2.2 i - (w r).2.1 i) with m|m <;> linarith
#print axioms clipLegal
#print axioms lawTransfer
#print axioms noExtraActions
#print axioms regulator
end Audit530
end
noncomputable section
namespace Audit530
open MeasureTheory Set
variable {k : ℕ}

-- Characterize boundary regulation by growth intervals. This statement also
-- covers singular continuous regulators and simultaneous empty buffers.
def physical (d : Data k) (u : Policy k) (w : Sample k) :=
  (w 0).2.1 = d.start ∧ (w 0).2.2 = 0 ∧
  (∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ (w t).2.1 i ∧
    (w t).2.1 i = drifted d u w t i + (w t).2.2 i - offset d w t i) ∧
  ∀ i s t, 0 ≤ s → s ≤ t → (w s).2.2 i ≤ (w t).2.2 i ∧
    ((w s).2.2 i < (w t).2.2 i → ∃ r ∈ Ioc s t, (w r).2.1 i = 0)

theorem minimal (d : Data k) (u : Policy k) (w : Sample k)
    (hc : ContinuousOn w (Ici 0)) :
    physical d u w ↔ reflected d u w := by
  constructor
  · rintro ⟨hz,h0,hb,hg⟩
    refine ⟨hz,h0,fun t ht i => ⟨(hb t ht i).1,(hb t ht i).2,?_⟩⟩
    let f := fun s => max 0 (offset d w s i - drifted d u w s i)
    let A := f '' Icc 0 t
    have hn : A.Nonempty := (nonempty_Icc.mpr ht).image f
    have y0 : (w 0).2.2 i = 0 := congrFun h0 i
    have hy : 0 ≤ (w t).2.2 i := y0 ▸ (hg i 0 t le_rfl ht).1
    have hu : (w t).2.2 i ∈ upperBounds A := by
      rintro _ ⟨s,hs,rfl⟩
      apply max_le hy
      have h := (hg i s t hs.1 hs.2).1
      linarith [(hb s hs.1 i).1,(hb s hs.1 i).2]
    have ha (r : ℝ) (hr : r ∈ Icc 0 t) : f r ≤ sSup A :=
      le_csSup ⟨_,hu⟩ ⟨r,hr,rfl⟩
    have hj : 0 ≤ sSup A := (le_max_left _ _).trans (ha 0 ⟨le_rfl,ht⟩)
    change (w t).2.2 i = sSup A
    refine le_antisymm (le_of_not_gt ?_) (csSup_le hn hu)
    intro h
    let m := (sSup A + (w t).2.2 i) / 2
    have h1 : sSup A < m := by dsimp only [m]; linarith
    have h2 : m < (w t).2.2 i := by dsimp only [m]; linarith
    have co : ContinuousOn (fun r => (w r).2.2 i) (Icc 0 t) :=
      ((continuous_apply i).comp_continuousOn hc.snd.snd).mono Icc_subset_Ici_self
    obtain ⟨s,hs,hm⟩ := intermediate_value_Icc ht co
      (show m ∈ Icc ((w 0).2.2 i) ((w t).2.2 i) from ⟨by linarith,h2.le⟩)
    change (w s).2.2 i = m at hm
    obtain ⟨r,hr,hz⟩ := (hg i s t hs.1 hs.2).2 (hm.trans_lt h2)
    have hr0 := hs.1.trans hr.1.le
    have h3 := (hg i s r hs.1 hr.1.le).1
    have h4 := (le_max_right _ _).trans (ha r ⟨hr0,hr.2⟩)
    linarith [(hb r hr0 i).2]
  · intro h
    exact ⟨h.1,h.2.1,fun t ht i => ⟨(h.2.2 t ht i).1,(h.2.2 t ht i).2.1⟩,
      fun i => regulator d u w i h hc⟩

def closure (d : Data k) (u : Policy k) : Policy k := fun z i =>
  if d.thin i = 0 then 0 else (u z i - lo d i)/d.thin i
def realize (d : Data k) (a : Policy k) : Policy k := fun z i =>
  lo d i + d.thin i * a z i
def fractionPolicy (a : Policy k) :=
  Measurable a ∧ ∀ z : Vec k, (∀ j, 0 ≤ z j) → ∀ i, a z i ∈ Icc (0:ℝ) 1

theorem inverse (d : Data k) (hd : dataOK d) (u : Policy k) (h : legal d u) :
    fractionPolicy (closure d u) ∧
    ∀ z : Vec k, (∀ j, 0 ≤ z j) → u z = realize d (closure d u) z := by
  have claim (z : Vec k) (hz : ∀ j, 0 ≤ z j) (i : I k) :
      closure d u z i ∈ Icc (0:ℝ) 1 ∧ u z i = realize d (closure d u) z i := by
    have nn := (hd.2.2.2.1 i).2.2.2.1
    obtain ⟨l,r⟩ := h.2 z hz i
    unfold realize closure
    split
    · rename_i h0
      simp only [lo,h0] at l ⊢
      exact ⟨⟨le_rfl,zero_le_one⟩,by linarith⟩
    · rename_i hn
      have hp := lt_of_le_of_ne nn (Ne.symm hn)
      refine ⟨⟨div_nonneg (sub_nonneg.mpr l) nn,(div_le_iff hp).mpr ?_⟩,?_⟩
      · unfold lo;linarith
      · rw [mul_div_cancel₀ _ hn];ring
  refine ⟨⟨?_,fun z hz i => (claim z hz i).1⟩,fun z hz => funext fun i => (claim z hz i).2⟩
  apply measurable_pi_lambda
  intro i
  by_cases hf : d.thin i = 0
  · simp only [closure,if_pos hf];exact measurable_const
  · simp only [closure,if_neg hf]
    exact (((measurable_pi_apply i).comp h.1).sub measurable_const).div_const _

theorem forward (d : Data k) (hd : dataOK d) (a : Policy k) (h : fractionPolicy a) :
    legal d (realize d a) := by
  constructor
  · apply measurable_pi_lambda
    intro i
    exact measurable_const.add (measurable_const.mul ((measurable_pi_apply i).comp h.1))
  · intro z hz i
    obtain ⟨l,r⟩ := h.2 z hz i
    have nn := (hd.2.2.2.1 i).2.2.2.1
    unfold realize lo
    constructor <;> nlinarith

def reference (d : Data k) (a : Policy k) (P : Measure (Sample k)) :=
  dataOK d ∧ fractionPolicy a ∧ noise d P ∧ ∀ᵐ w ∂P, physical d (realize d a) w

theorem allFeedback (d : Data k) (P : Measure (Sample k)) (v : ℝ) :
    (∃ a, reference d a P ∧ value d (realize d a) P = v) ↔
    (∃ u, law d u P ∧ value d u P = v) := by
  constructor
  · rintro ⟨a,⟨hd,hp,hn,hw⟩,e⟩
    refine ⟨realize d a,⟨hd,forward d hd a hp,hn,?_⟩,e⟩
    exact (hn.2.1.and hw).mono fun w h => (minimal _ _ _ h.1.2).mp h.2
  · rintro ⟨u,h,rfl⟩
    obtain ⟨ha,he⟩ := inverse d h.1 u h.2.1
    obtain ⟨hl,hv⟩ := lawTransfer d u _ P h (forward d h.1 _ ha).1 he
    refine ⟨closure d u,⟨h.1,ha,h.2.2.1,?_⟩,hv⟩
    exact (h.2.2.1.2.1.and hl.2.2.2).mono fun w g => (minimal _ _ _ g.1.2).mpr g.2
#print axioms minimal
#print axioms inverse
#print axioms forward
#print axioms allFeedback
end Audit530
end
noncomputable section
namespace Audit530
open MeasureTheory Set
variable {k : ℕ}
-- Work at fixed stationary u, before quantifying over its induced law.
-- This disallows choosing a favorable law separately for the same feedback.
def original26 (d : Data k) (u : Policy k) (P : Measure (Sample k)) :=
  dataOK d ∧ legal d u ∧ noise d P ∧ ∀ᵐ w ∂P, physical d u w
theorem weakGraph26 (d : Data k) (u : Policy k) :
    original26 d u = law d u := by
  funext P
  apply propext
  constructor
  · rintro ⟨hd,hu,hn,hw⟩
    exact ⟨hd,hu,hn,(hn.2.1.and hw).mono fun w h => (minimal _ _ _ h.1.2).mp h.2⟩
  · rintro ⟨hd,hu,hn,hw⟩
    exact ⟨hd,hu,hn,(hn.2.1.and hw).mono fun w h => (minimal _ _ _ h.1.2).mpr h.2⟩
theorem wellPosed26 (d : Data k) (u : Policy k) :
    (∃! P, original26 d u P) ↔ ∃! P, law d u P := by rw [weakGraph26]
-- Finiteness of both integrals is checked, including the outer probability
-- integral. No zero value is assigned to an undefined payoff.
def bill26 (d : Data k) (u : Policy k) (w : Sample k) (t : ℝ) :=
  Real.exp (-d.discount*t) * rate d u (w t).2.1
def pay26 (d : Data k) (u : Policy k) (P : Measure (Sample k)) (v : ℝ) :=
  (∀ᵐ w ∂P, IntegrableOn (bill26 d u w) (Ici 0)) ∧
  Integrable (fun w => ∫ t in Ici (0:ℝ), bill26 d u w t) P ∧ value d u P = v
def choices26 (d : Data k)
    (g : Policy k → Measure (Sample k) → Prop) :=
  {r : Policy k × ℝ | ∃ P, g r.1 P ∧ (∀ Q, g r.1 Q → Q = P) ∧ pay26 d r.1 P r.2}
theorem exactProblem26 (d : Data k) :
    choices26 d (original26 d) = choices26 d (law d) := by
  rw [show original26 d = law d from funext (weakGraph26 d)]
theorem minimizers26 (d : Data k) (u : Policy k) (v : ℝ) :
    ((u,v) ∈ choices26 d (original26 d) ∧
       IsLeast (Prod.snd '' choices26 d (original26 d)) v) ↔
    ((u,v) ∈ choices26 d (law d) ∧ IsLeast (Prod.snd '' choices26 d (law d)) v) := by
  rw [exactProblem26]
#print axioms weakGraph26
#print axioms wellPosed26
#print axioms exactProblem26
#print axioms minimizers26
end Audit530
end