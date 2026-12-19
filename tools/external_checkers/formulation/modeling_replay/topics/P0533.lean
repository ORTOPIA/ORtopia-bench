import Mathlib.MeasureTheory.Integral.IntervalIntegral
open Set MeasureTheory
noncomputable section
namespace StrictVar
variable {X : Type*} [MeasurableSpace X] {G : Type*}
def direct (loss : X → ℝ) (a : ℝ) (p : Measure X) : ℝ :=
  sInf {t | 1-a < (p {x | loss x < t}).toReal}
def image (loss : X → ℝ) (a : ℝ) (p : Measure X) : ℝ :=
  sInf {t | 1-a < ((Measure.map loss p) (Iio t)).toReal}
theorem var_image (loss : X → ℝ) (h : Measurable loss) (a : ℝ) (p : Measure X) :
    image loss a p = direct loss a p := by
  simp only [image,direct,Measure.map_apply h measurableSet_Iio]; rfl

variable (domain : Measure X → Prop) (coupled : Measure X → G → Prop)
variable (cost : G → ℝ) (distance : Measure X → ℝ) (rad : ℝ)
def transportSet (p : Measure X) := cost '' {g | coupled p g}
def reference (p : Measure X) := domain p ∧ distance p ≤ rad
def withWitness (p : Measure X) (g : G) :=
  domain p ∧ sInf (transportSet coupled cost p) ≤ rad ∧ coupled p g ∧ cost g ≤ rad
variable (minimum : ∀ p, domain p → IsLeast (transportSet coupled cost p) (distance p))
theorem projection (p : Measure X) :
    reference domain distance rad p ↔ ∃ g, withWitness domain coupled cost rad p g := by
  constructor
  · rintro ⟨dom,b⟩
    have hm:=minimum p dom
    obtain ⟨g,hg,hc⟩:=hm.1
    exact ⟨g,dom,hm.csInf_eq.trans_le b,hg,hc.trans_le b⟩
  · rintro ⟨g,dom,b,_,_⟩
    exact ⟨dom,((minimum p dom).csInf_eq ▸ b)⟩
theorem entireLawScoreGraph (loss : X → ℝ) (a : ℝ) :
    {s : Measure X × ℝ | reference domain distance rad s.1 ∧ s.2=direct loss a s.1} =
    {s | ∃ g, withWitness domain coupled cost rad s.1 g ∧ s.2=direct loss a s.1} := by
  ext s; change (_ ∧ _) ↔ ∃ _, _ ∧ _
  rw [projection domain coupled cost distance rad minimum]
  exact exists_and_right.symm
theorem imageLawGraph (loss : X → ℝ) (hm : Measurable loss) (a : ℝ) :
    {s : Measure X × ℝ | reference domain distance rad s.1 ∧ s.2=direct loss a s.1} =
    {s | reference domain distance rad s.1 ∧ s.2=image loss a s.1} := by
  ext s; simp only [Set.mem_setOf_eq,var_image loss hm]
theorem aux_optimum (loss : X → ℝ) (a q : ℝ) (p : Measure X) :
    (reference domain distance rad p ∧ q=direct loss a p ∧
      ∀ n, reference domain distance rad n → direct loss a n ≤ q) ↔
    (∃ g, withWitness domain coupled cost rad p g ∧ q ≤ direct loss a p ∧
      ∀ n h t, withWitness domain coupled cost rad n h → t ≤ direct loss a n → t ≤ q) := by
  constructor
  · rintro ⟨ok,e,b⟩
    obtain ⟨g,w⟩ := (projection domain coupled cost distance rad minimum p).mp ok
    refine ⟨g,w,e.le,?_⟩
    intro n h t nw ht
    exact ht.trans (b n ((projection domain coupled cost distance rad minimum n).mpr ⟨h,nw⟩))
  · rintro ⟨g,ok,hq,all⟩
    have eq : q=direct loss a p := le_antisymm hq (all p g _ ok le_rfl)
    refine ⟨(projection domain coupled cost distance rad minimum p).mpr ⟨g,ok⟩,eq,?_⟩
    intro n hn
    obtain ⟨h,nw⟩ := (projection domain coupled cost distance rad minimum n).mp hn
    exact all n h _ nw le_rfl
theorem aux_upper_bounds (loss : X → ℝ) (a b : ℝ) :
    (∀ p, reference domain distance rad p → direct loss a p ≤ b) ↔
    (∀ p g t, withWitness domain coupled cost rad p g → t ≤ direct loss a p → t ≤ b) := by
  constructor
  · intro H p g t c ht
    exact ht.trans (H p ((projection domain coupled cost distance rad minimum p).mpr ⟨g,c⟩))
  · intro H p hp
    obtain ⟨g,hg⟩ := (projection domain coupled cost distance rad minimum p).mp hp
    exact H p g _ hg le_rfl
#print axioms entireLawScoreGraph
#print axioms imageLawGraph
#print axioms aux_optimum
#print axioms aux_upper_bounds
end StrictVar


open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace StrictQuantile
variable {X : Type*} [MeasurableSpace X] (p : Measure X) [IsProbabilityMeasure p]
variable (f : X → ℝ)
def E (t : ℝ) : Set X := {x | f x < t}
theorem monoE : Monotone (E f) := by
  intro i j h x hx; change f x < i at hx; exact lt_of_lt_of_le hx h
def good (c : ℝ≥0∞) := {t : ℝ | c < p (E f t)}
theorem predecessor (t : ℝ) (c : ℝ≥0∞) (h : c < p (E f t)) :
    ∃ r < t, c < p (E f r) := by
  let J := {r : ℚ // (r : ℝ) < t}
  let S : J → Set X := fun i => E f (i.val:ℝ)
  have he : E f t = ⋃ i, S i := by
    ext x; constructor
    · intro hx; change f x < t at hx; obtain ⟨r,hr,hr'⟩:=exists_rat_btwn hx
      exact mem_iUnion.mpr ⟨(⟨r,hr'⟩:J),hr⟩
    · intro hx; obtain ⟨i,hi⟩:=mem_iUnion.mp hx; change f x < (i.val:ℝ) at hi; exact lt_trans hi i.prop
  have hd : Directed (· ⊆ ·) S := by
    intro i j
    rcases le_total i.val j.val with hij|hji
    · exact ⟨j,monoE f (by exact_mod_cast hij),Subset.rfl⟩
    · exact ⟨i,Subset.rfl,monoE f (by exact_mod_cast hji)⟩
  rw [he,measure_iUnion_eq_iSup hd,lt_iSup_iff] at h
  obtain ⟨i,hi⟩:=h
  exact ⟨i.val,i.prop,hi⟩
theorem bounds (hf : Measurable f) (c : ℝ≥0∞) (h0 : 0<c) (h1 : c<1) :
    (good p f c).Nonempty ∧ BddBelow (good p f c) := by
  let A : ℕ → Set X := fun n => E f n
  let B : ℕ → Set X := fun n => E f (- (n:ℝ))
  have ha : Monotone A := fun i j h => monoE f (by exact_mod_cast h)
  have hb : Antitone B := fun i j h => monoE f (neg_le_neg (by exact_mod_cast h))
  have he : (⋃ n, A n) = univ := by
    apply eq_univ_of_forall; intro x; obtain ⟨n,hn⟩:=exists_nat_gt (f x)
    exact mem_iUnion.mpr ⟨n,hn⟩
  have hd : (⋂ n, B n) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr; intro x hx
    obtain ⟨n,hn⟩:=exists_nat_gt (-f x)
    have h := mem_iInter.mp hx n; change f x < -(n:ℝ) at h; linarith
  have pos : c < p (⋃ n, A n) := by simpa [he] using h1
  rw [measure_iUnion_eq_iSup ha.directed_le,lt_iSup_iff] at pos
  obtain ⟨n,hn⟩:=pos
  have neg : p (⋂ n, B n) < c := by simpa [hd] using h0
  rw [measure_iInter_eq_iInf (μ:=p) (s:=B) (fun _=>hf measurableSet_Iio) hb.directed_ge ⟨0,measure_ne_top _ _⟩,iInf_lt_iff] at neg
  obtain ⟨k,hk⟩:=neg
  refine ⟨⟨n,hn⟩,⟨-(k:ℝ),?_⟩⟩
  intro x hx; change c < p (E f x) at hx
  by_contra! lt
  exact (not_lt_of_ge ((measure_mono (monoE f lt.le)).trans hk.le)) hx
theorem strict_threshold (hf : Measurable f) (c : ℝ≥0∞) (h0 : 0<c) (h1 : c<1) (q : ℝ) :
    (p (E f q) ≤ c ∧ ∀ r, q<r → c < p (E f r)) ↔ q=sInf (good p f c) := by
  obtain ⟨hne,hl⟩:=bounds p f hf c h0 h1
  constructor
  · rintro ⟨h,hr⟩; apply le_antisymm
    · apply le_csInf hne; intro x hx
      by_contra! hlt
      exact (not_lt_of_ge ((measure_mono (monoE f hlt.le)).trans h)) hx
    · by_contra! hlt
      let r:ℝ:=(q+sInf (good p f c))/2
      have lo:q<r:=by dsimp [r];linarith
      have hi:r<sInf (good p f c):=by dsimp [r];linarith
      exact (not_lt_of_ge (csInf_le hl (hr r lo))) hi
  · rintro rfl; constructor
    · by_contra! H
      obtain ⟨r,lt,hr⟩:=predecessor p f _ c H
      exact (not_lt_of_ge (csInf_le hl hr)) lt
    · intro r h; obtain ⟨x,hx,hxr⟩:=exists_lt_of_csInf_lt hne h
      exact lt_of_lt_of_le hx (measure_mono (monoE f hxr.le))
#print axioms strict_threshold
variable (loss : X → ℝ) (H : Measurable loss) (a : ℝ) (ha : 0 < a) (hb : a < 1)
theorem exact_real_report (q : ℝ) :
    ((p (E loss q)).toReal ≤ 1 - a ∧
     ∀ r : ℝ, q < r → 1 - a < (p (E loss r)).toReal) ↔
    q = sInf {t : ℝ | 1 - a < (p {x | loss x < t}).toReal} := by
  let c := ENNReal.ofReal (1-a)
  have pos : 0 < c := ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)
  have small : c < 1 := by
    dsimp [c]; rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)]; linarith
  have eq (r : ℝ) : (1-a < (p (E loss r)).toReal) ↔ c < p (E loss r) :=
    (ENNReal.ofReal_lt_iff_lt_toReal (sub_nonneg.mpr hb.le) (measure_ne_top _ _)).symm
  have lo : (p (E loss q)).toReal ≤ 1-a ↔ p (E loss q) ≤ c := by
    simpa only [not_lt] using not_congr (eq q)
  have sets : {t : ℝ | 1-a < (p {x | loss x < t}).toReal} = good p loss c := by
    ext t; exact eq t
  rw [sets,lo]
  simp_rw [eq]
  exact strict_threshold p loss H c pos small q
#print axioms exact_real_report

end StrictQuantile


open Set MeasureTheory
noncomputable section
namespace PortfolioReports
variable {X G : Type*} [MeasurableSpace X]
variable (domain : Measure X → Prop) (coupled : Measure X → G → Prop)
    (cost : G → ℝ) (distance : Measure X → ℝ) (rad : ℝ)
    (minimum : ∀ p, domain p → IsLeast (StrictVar.transportSet coupled cost p) (distance p))
variable (prob : ∀ p, domain p → IsProbabilityMeasure p)
variable (loss : X → ℝ) (hm : Measurable loss) (a : ℝ) (h0 : 0<a) (h1 : a<1)
theorem thresholdGraph (p : Measure X) (q : ℝ) :
  (StrictVar.reference domain distance rad p ∧ q=StrictVar.direct loss a p) ↔
  (∃ g, StrictVar.withWitness domain coupled cost rad p g ∧
   (p (StrictQuantile.E loss q)).toReal ≤ 1-a ∧
   ∀ r : ℝ, q<r → 1-a < (p (StrictQuantile.E loss r)).toReal) := by
  constructor
  · rintro ⟨ok, val⟩
    letI := prob p ok.1
    obtain ⟨g,hg⟩ := (StrictVar.projection domain coupled cost distance rad minimum p).mp ok
    exact ⟨g,hg,(StrictQuantile.exact_real_report p loss hm a h0 h1 q).mpr val⟩
  · rintro ⟨g,w,atQ,above⟩
    letI := prob p w.1
    exact ⟨(StrictVar.projection domain coupled cost distance rad minimum p).mpr ⟨g,w⟩,
      (StrictQuantile.exact_real_report p loss hm a h0 h1 q).mp ⟨atQ,above⟩⟩
#print axioms thresholdGraph
end PortfolioReports

#print axioms StrictVar.projection
