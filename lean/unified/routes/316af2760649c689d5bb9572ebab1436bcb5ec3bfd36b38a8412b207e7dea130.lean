import Proof
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
-- graph 固定公开接口全域。用有理取样与有理截面把提交的完成化右滤过过程还原到原始历史，保持连续轨迹及费用，双向恢复反馈控制。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
open WorkloadDiffusionScopes MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
namespace Diffusion
open Regulator
variable {p : GParam}
abbrev Raw (d : GInput p) (t : ℝ) : MeasurableSpace p.Sample :=
  MeasurableSpace.comap (Regulator.history d t) inferInstance
def legalFamily (d : GInput p) (t : ℝ) (B : (p.Sample → Prop) → Prop) :=
  ((B (fun _ => True) ∧ (∀ E, B E → B (fun w => ¬ E w)) ∧
    (∀ E : ℕ → p.Sample → Prop, (∀ i, B (E i)) → B (fun w => ∃ i, E i w)) ∧
    (∀ E, d.law {w | E w}=0 → B E)) ∧
    ∀ v r : ℝ, 0 ≤ v ∧ v ≤ t → B (fun w => d.noise w v ≤ r))
def familyLaw (d : GInput p) (x : Process p) :=
  ∀ t δ, 0 ≤ t ∧ 0 < δ → ∀ B, legalFamily d (t+δ) B →
    ∀ r, B (fun w => x w t ≤ r)

theorem Hmono (d : GInput p) {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    Raw d a ≤ Raw d b := by
  intro s hs
  obtain ⟨t,ht,rfl⟩ := hs
  let g := fun (f : ℝ → ℝ) (r : ℝ) => f (min a (max 0 r))
  have hg : Measurable g := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  refine ⟨g ⁻¹' t, hg ht,?_⟩
  · ext w
    simp only [mem_preimage,g,Regulator.history]
    have e : (fun i => d.noise w (min b (max 0 (min a (max 0 i))))) =
        fun i => d.noise w (min a (max 0 i)) := by
      funext i
      rw [max_eq_right (le_min ha (le_max_left _ _)),min_eq_right ((min_le_left _ _).trans h)]
    rw [e];rfl


def completion (d : GInput p) (u : ℝ) (A : p.Sample → Prop) :=
  ∃ E : Set p.Sample, MeasurableSet[Raw d u] E ∧ ∀ᵐ w ∂d.law, w ∈ E ↔ A w

theorem compGood (d : GInput p) (u : ℝ) : legalFamily d u (completion d u) := by
  refine ⟨⟨⟨univ,MeasurableSet.univ,ae_of_all _ (fun _ => Iff.rfl)⟩,?_,?_,?_⟩,?_⟩
  · rintro f ⟨E,hE,he⟩
    refine ⟨Eᶜ,hE.compl,?_⟩
    filter_upwards [he] with w hw using not_congr hw
  · intro f h
    choose E hE he using h
    refine ⟨⋃ i,E i,MeasurableSet.iUnion hE,?_⟩
    filter_upwards [ae_all_iff.mpr he] with w hw
    exact mem_iUnion.trans (exists_congr hw)
  · intro f hf
    refine ⟨∅,@MeasurableSet.empty _ (Raw d u),?_⟩
    have no : ∀ᵐ w ∂d.law, ¬ f w := by
      rw [ae_iff];simpa using hf
    filter_upwards [no] with w hw
    simp [hw]
  intro v r hv
  have E : MeasurableSet[Raw d u] {w | d.noise w v ≤ r} := by
    refine ⟨{z : ℝ → ℝ | z v ≤ r},measurableSet_le (measurable_pi_apply v) measurable_const,?_⟩
    ext w
    simp [Regulator.history,max_eq_right hv.1,min_eq_right hv.2]
  exact ⟨_,E,ae_of_all _ (fun _ => Iff.rfl)⟩

abbrev Code := ℚ × ℚ × ℚ
def ready (c : Code) := (0:ℝ) ≤ c.1 ∧ (c.1:ℝ) < c.2.1
def see (E : Code → Set p.Sample) (t : ℝ) (w : p.Sample) (n : ℕ) (i : Code) : ℝ≥0∞ :=
  if ready i ∧ t-1/((n:ℝ)+1) < i.1 ∧ (i.2.1:ℝ) ≤ t ∧ w ∈ E i then
    ENNReal.ofReal i.2.2 else 0
def rebuild (E : Code → Set p.Sample) (w : p.Sample) (t : ℝ) :=
  (⨅ n, ⨆ i, see E t w n i).toReal
theorem selectCodes (d : GInput p) (x : Process p) (h : familyLaw d x) :
    ∃ E : Code → Set p.Sample, (∀ i, MeasurableSet[Raw d i.2.1] (E i)) ∧
      ∀ᵐ w ∂d.law, ∀ i : Code, ready i → (w ∈ E i ↔ (i.2.2:ℝ) < x w i.1) := by
  have pick (i : Code) : ∃ S : Set p.Sample, MeasurableSet[Raw d i.2.1] S ∧
      ∀ᵐ w ∂d.law, ready i → (w ∈ S ↔ (i.2.2:ℝ) < x w i.1) := by
    by_cases g : ready i
    · have b := h i.1 (i.2.1-i.1:ℝ) ⟨g.1,sub_pos.mpr g.2⟩
      rw [add_sub_cancel] at b
      obtain ⟨S,s,a⟩ := b _ (compGood _ _) i.2.2
      refine ⟨Sᶜ,s.compl,?_⟩
      filter_upwards [a] with w hw
      exact fun _ => (not_congr hw).trans not_le
    · exact ⟨∅,@MeasurableSet.empty _ (Raw d i.2.1),ae_of_all _ (fun _ y => (g y).elim)⟩
  choose E hE hF using pick
  exact ⟨E,hE,ae_all_iff.mpr hF⟩

theorem reconstructs (x : Process p) (E : Code → Set p.Sample) (w : p.Sample)
    (hw : ∀ i : Code, ready i → (w ∈ E i ↔ (i.2.2:ℝ) < x w i.1))
    (hc : ContinuousOn (x w) (Ici 0)) (hp : ∀ t, 0 ≤ t → 0 ≤ x w t) (hz : x w 0 = 0)
    (t : ℝ) (ht : 0 ≤ t) : rebuild E w t = x w t := by
  let f := fun n => ⨆ i, see E t w n i
  have near (a : ℝ) (ha : 0 < a) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → t-δ < s → s < t → |x w s - x w t| < a := by
    obtain ⟨δ,hδ,e⟩ := Metric.continuousWithinAt_iff.mp (hc t ht) a ha
    refine ⟨δ,hδ,fun s hs h1 h2 => ?_⟩
    rw [← Real.dist_eq]
    exact e hs (by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr h2)];linarith)
  have eq : (⨅ n,f n) = ENNReal.ofReal (x w t) := by
    apply le_antisymm
    · by_contra! h
      have z : ∃ b : ℝ, x w t < b ∧ ENNReal.ofReal b < ⨅ n,f n := by
        by_cases e : (⨅ n,f n) = ⊤
        · exact ⟨x w t+1,by linarith,by rw [e];exact ENNReal.ofReal_lt_top⟩
        have k := (ENNReal.ofReal_lt_iff_lt_toReal (hp t ht) e).mp h
        obtain ⟨b,hb,hb'⟩ := exists_between k
        exact ⟨b,hb,(ENNReal.ofReal_lt_iff_lt_toReal ((hp t ht).trans hb.le) e).mpr hb'⟩
      obtain ⟨b,hb,hb'⟩ := z
      obtain ⟨δ,hδ,l⟩ := near (b-x w t) (sub_pos.mpr hb)
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
      apply hb'.not_le
      apply le_trans (iInf_le f n)
      apply iSup_le
      intro i
      unfold see
      split
      · next h =>
          obtain ⟨g,lt,le,mem⟩ := h
          have sub := (hw i g).mp mem
          have past := (abs_lt.mp (l _ g.1 (by linarith) (g.2.trans_le le))).2
          apply ENNReal.ofReal_le_ofReal
          linarith
      · exact zero_le _
    apply le_iInf
    intro n
    by_contra! bad
    have small := (ENNReal.lt_ofReal_iff_toReal_lt (ne_of_lt (bad.trans ENNReal.ofReal_lt_top))).mp bad
    obtain ⟨r,h1,h2⟩ := exists_rat_btwn small
    have ht' : 0 < t := lt_of_le_of_ne ht (by
      intro e
      rw [← e,hz] at small
      exact (not_lt_of_ge ENNReal.toReal_nonneg) small)
    obtain ⟨δ,hδ,l⟩ := near (x w t-r) (sub_pos.mpr h2)
    obtain ⟨a,ha,hb⟩ := exists_rat_btwn (max_lt ht' (max_lt
      (sub_lt_self t hδ) (sub_lt_self t (by positivity : (0:ℝ)<1/((n:ℝ)+1)))))
    obtain ⟨b,ab,bt⟩ := exists_rat_btwn hb
    simp only [max_lt_iff] at ha
    let c : Code := ⟨a,b,r⟩
    have g : ready c := ⟨ha.1.le,ab⟩
    have mem : w ∈ E c := (hw c g).mpr (by
      have u := (abs_lt.mp (l a ha.1.le ha.2.1 hb)).1
      change (r:ℝ) < x w a
      linarith)
    have e : see E t w n c ≤ f n := le_iSup _ c
    rw [see,if_pos ⟨g,ha.2.2,bt.le,mem⟩] at e
    exact (ENNReal.lt_ofReal_iff_toReal_lt (ne_of_lt (bad.trans ENNReal.ofReal_lt_top))).mpr h1 |>.not_le e
  exact (congrArg ENNReal.toReal eq).trans (ENNReal.toReal_ofReal (hp t ht))

theorem rawBelow (d : GInput p) (hd : (gold p).accepts d) (t : ℝ) (ht : 0 ≤ t) :
    Raw d t ≤ p.sigma := by
  apply measurable_iff_comap_le.mp
  exact measurable_pi_lambda _ (fun i => hd.2.2.1 _ (le_min ht (le_max_left _ _)))

theorem adaptedVersion (d : GInput p) (E : Code → Set p.Sample)
    (hE : ∀ i, MeasurableSet[Raw d i.2.1] (E i)) :
    Regulator.adapted d (rebuild E) := by
  intro t ht
  letI : MeasurableSpace p.Sample := Raw d t
  apply Measurable.ennreal_toReal
  apply measurable_iInf
  intro n
  apply measurable_iSup
  intro i
  by_cases a : ready i ∧ t-1/((n:ℝ)+1) < i.1 ∧ (i.2.1:ℝ) ≤ t
  · have m : MeasurableSet[Raw d t] (E i) := Hmono d (a.1.1.trans a.1.2.le) a.2.2 _ (hE i)
    simp only [see,a.1,a.2.1,a.2.2,true_and]
    exact measurable_const.ite m measurable_const
  · have z (w : p.Sample) : see E t w n i = 0 :=
      if_neg (fun h => a ⟨h.1,h.2.1,h.2.2.1⟩)
    simp only [z]
    exact measurable_const
theorem joint (d : GInput p) (hd : (gold p).accepts d) (E : Code → Set p.Sample)
    (hE : ∀ i, MeasurableSet[Raw d i.2.1] (E i)) :
    Measurable (fun z : p.Sample × ℝ => rebuild E z.1 (max 0 z.2)) := by
  apply Measurable.ennreal_toReal
  apply measurable_iInf
  intro n
  apply measurable_iSup
  intro i
  by_cases a : ready i
  · have m : MeasurableSet (E i) := rawBelow d hd _ (a.1.trans a.2.le) _ (hE i)
    have r : Measurable (fun z : p.Sample × ℝ => max 0 z.2) := measurable_const.max measurable_snd
    have e : MeasurableSet {z : p.Sample × ℝ | max 0 z.2-1/((n:ℝ)+1) < i.1 ∧
        (i.2.1:ℝ) ≤ max 0 z.2 ∧ z.1 ∈ E i} :=
      (measurableSet_lt (r.sub measurable_const) measurable_const).inter
        ((measurableSet_le measurable_const r).inter (measurable_fst m))
    simp only [see,a,true_and]
    exact measurable_const.ite e measurable_const
  · simp only [see,a,false_and,if_false]
    exact measurable_const
theorem version (d : GInput p) (hd : (gold p).accepts d)
    (x : Process p) (hx : familyLaw d x)
    (a : ∀ᵐ w ∂d.law, ContinuousOn (x w) (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ x w t) ∧ x w 0 = 0) :
    ∃ y : Process p, Regulator.adapted d y ∧ Measurable (fun z : p.Sample × ℝ => y z.1 (max 0 z.2))
      ∧ ∀ᵐ w ∂d.law, ∀ t, 0 ≤ t → y w t = x w t := by
  obtain ⟨E,m,hE⟩ := selectCodes d x hx
  refine ⟨_,adaptedVersion d E m,joint d hd E m,?_⟩
  filter_upwards [a,hE] with w hw c using reconstructs x E w c hw.1 hw.2.1 hw.2.2

theorem rawFamily (d : GInput p) (x : Process p) (hx : Regulator.adapted d x) : familyLaw d x := by
  rintro t δ ⟨t0,pos⟩ B h
  let m : MeasurableSpace p.Sample := {
    MeasurableSet' := B
    measurableSet_empty := by simpa only [not_true] using h.1.2.1 _ h.1.1
    measurableSet_compl := h.1.2.1
    measurableSet_iUnion := by
      intro f hf
      have e : (⋃ i,f i) = {w | ∃ i, w ∈ f i} := by ext; simp
      rw [e]
      exact h.1.2.2.1 f hf }
  have his : Measurable[m] (Regulator.history d t) := by
    letI : MeasurableSpace p.Sample := m
    apply measurable_pi_lambda
    intro i
    apply measurable_iff_comap_le.mpr
    rw [BorelSpace.measurable_eq (α:=ℝ),borel_eq_generateFrom_Iic]
    rw [MeasurableSpace.comap_le_iff_le_map]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨r,rfl⟩
    exact h.2 _ _ ⟨le_min t0 (le_max_left _ _),(min_le_left t _).trans (le_add_of_nonneg_right pos.le)⟩
  intro r
  exact (hx t t0).mono (measurable_iff_comap_le.mp his) le_rfl (measurableSet_Iic (a:=r))

def traj (d : GInput p) (x : Run p) (w : p.Sample) :=
  let W := x.work w; let L := x.lower w; let U := x.upper w
  (W 0=0 ∧ L 0=0 ∧ U 0=0) ∧
  (ContinuousOn W (Ici 0) ∧ ContinuousOn L (Ici 0) ∧ ContinuousOn U (Ici 0)) ∧
  (∀ t, 0≤t → (0≤W t ∧ W t≤cap d) ∧
    W t = -(∫ s in Ioc 0 t, x.policy.drift (W s)) +
      Real.sqrt (variance d)*d.noise w t + L t-U t) ∧
  ∀ a b, 0≤a ∧ a≤b →
    L a ≤ L b ∧ U a ≤ U b ∧
    ((∀ s, a≤s ∧ s≤b → 0 < W s) → L a = L b) ∧
    ((∀ s, a≤s ∧ s≤b → W s < cap d) → U a = U b)

def feasible (d : GInput p) (x : Run p) :=
  Measurable x.policy.drift ∧
  (∀ z ∈ Icc 0 (cap d), -d.limit ≤ x.policy.drift z ∧ x.policy.drift z ≤ d.limit) ∧
  adapted d x.work ∧ adapted d x.lower ∧ adapted d x.upper ∧
  Measurable (fun z : p.Sample × ℝ => x.work z.1 (max 0 z.2)) ∧
  ∀ᵐ w ∂d.law, traj d x w
theorem originalRows (d : GInput p) (x : Run p) :
    (gold p).feasible d x ↔ feasible d x := by
  constructor
  · rintro ⟨a,b,c,f,g,h,v⟩
    refine ⟨a,b,c,f,g,h,?_⟩
    filter_upwards [v] with w hw
    obtain ⟨j,k,l,m,n,o,r,s,e,u⟩ := hw
    refine ⟨⟨j,k,l⟩,⟨m,n,o⟩,?_,?_⟩
    · intro t ht
      refine ⟨⟨(e t ht).1,(e t ht).2.1⟩,?_⟩
      rw [Real.volume_eq_stieltjes_id]
      exact (e t ht).2.2
    · intro i j h
      exact ⟨r h.1 (h.1.trans h.2) h.2,s h.1 (h.1.trans h.2) h.2,u i j h.1 h.2⟩
  · rintro ⟨a,b,c,f,g,h,v⟩
    refine ⟨a,b,c,f,g,h,?_⟩
    filter_upwards [v] with w hw
    obtain ⟨⟨j,k,l⟩,⟨m,n,o⟩,e,u⟩ := hw
    refine ⟨j,k,l,m,n,o,?_,?_,?_,?_⟩
    · exact fun i hi j _ h => (u i j ⟨hi,h⟩).1
    · exact fun i hi j _ h => (u i j ⟨hi,h⟩).2.1
    · intro t ht
      have z := (e t ht).2
      rw [Real.volume_eq_stieltjes_id] at z
      exact ⟨(e t ht).1.1,(e t ht).1.2,z⟩
    · exact fun i j hi hij => (u i j ⟨hi,hij⟩).2.2

def normalize (d : GInput p) (x : Run p) : Run p :=
  {x with policy := ⟨fun z => if z ∈ Icc 0 (cap d) then x.policy.drift z else 0⟩}
abbrev encode (d : GInput p) (x : Run p) : (submitted p).Raw d :=
  (x.policy,x.work,x.lower,x.upper)
def report (d : GInput p) (x : Run p) :=
  Measurable x.policy.drift ∧
  (∀ z : ℝ, if (z ≥ 0 ∧ z ≤ cap d) then |x.policy.drift z| ≤ d.limit else x.policy.drift z = 0) ∧
  familyLaw d x.work ∧ familyLaw d x.lower ∧ familyLaw d x.upper ∧
  ∀ᵐ w ∂d.law, traj d x w
def newCap (d : GInput p) := ∑ i, weight d i * rate d i * Real.sqrt (market d) * d.lead i
def newVar (d : GInput p) := ∑ i, weight d i * weight d i * rate d i * (1+d.variation i)
theorem capEq (d : GInput p) : newCap d = cap d := by
  unfold newCap cap
  apply Finset.sum_congr rfl;intro i _;ring
theorem varEq (d : GInput p) : newVar d = variance d := by
  unfold newVar variance
  apply Finset.sum_congr rfl;intro i _;ring

theorem intEq (t : ℝ) (f : ℝ → ℝ) :
    (∫ s, if s≥0 ∧ s≤t then f s else 0) = ∫ s in Ioc 0 t, f s := by
  rw [← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply ae_of_all;intro s
  dsimp only
  by_cases h : s ≥ 0 ∧ s ≤ t
  · rw [if_pos h,indicator_of_mem (show s ∈ Icc 0 t from h)]
  · rw [if_neg h,indicator_of_not_mem (show s ∉ Icc 0 t from h)]
theorem atZero (x : ℝ → ℝ) :
    Continuous (fun t => x (max t 0)) ↔ ContinuousOn x (Ici 0) := by
  constructor
  · intro h
    exact h.continuousOn.congr (fun t ht => by rw [max_eq_left (show 0 ≤ t from ht)])
  · intro h
    simpa only [max_comm] using Regulator.extend h

theorem newRows (d : GInput p) (x : Run p) :
    (submitted p).feasible d (encode d x) ↔ report d x := by
  change ((Measurable x.policy.drift ∧
    (∀ z : ℝ, if (z ≥ 0 ∧ z ≤ newCap d) then |x.policy.drift z| ≤ d.limit else x.policy.drift z = 0)) ∧
    (∀ t δ, ∀ B, (0 ≤ t ∧ 0 < δ ∧ legalFamily d (t+δ) B) → ∀ r,
      B (fun w => x.work w t ≤ r) ∧ B (fun w => x.lower w t ≤ r) ∧ B (fun w => x.upper w t ≤ r)) ∧
    d.law {w | ¬(
      (((Continuous (fun v => x.work w (max v 0)) ∧ x.work w 0 = 0) ∧
       (Continuous (fun v => x.lower w (max v 0)) ∧ x.lower w 0 = 0) ∧
       (Continuous (fun v => x.upper w (max v 0)) ∧ x.upper w 0 = 0)) ∧
      (∀ t, 0≤t → (0≤x.work w t ∧ x.work w t≤newCap d) ∧
       x.work w t = -(∫ s, if s≥0 ∧ s≤t then x.policy.drift (x.work w s) else 0) +
        Real.sqrt (newVar d)*d.noise w t + x.lower w t-x.upper w t)) ∧
      ∀ a b, 0≤a ∧ a≤b →
        x.lower w a ≤ x.lower w b ∧ x.upper w a ≤ x.upper w b ∧
        ((∀ s, a≤s ∧ s≤b → 0 < x.work w s) → x.lower w a = x.lower w b) ∧
        ((∀ s, a≤s ∧ s≤b → x.work w s < newCap d) → x.upper w a = x.upper w b))} = 0) ↔ _
  rw [← ae_iff]
  simp only [capEq,varEq,atZero,intEq]
  constructor
  · rintro ⟨⟨a,b⟩,h,g⟩
    refine ⟨a,b,fun t δ z B e r => (h t δ B ⟨z.1,z.2,e⟩ r).1,
      fun t δ z B e r => (h t δ B ⟨z.1,z.2,e⟩ r).2.1,
      fun t δ z B e r => (h t δ B ⟨z.1,z.2,e⟩ r).2.2,?_⟩
    filter_upwards [g] with w hw
    obtain ⟨⟨⟨⟨cw,zw⟩,⟨cl,zl⟩,cu,zu⟩,a⟩,b⟩ := hw
    exact ⟨⟨zw,zl,zu⟩,⟨cw,cl,cu⟩,a,b⟩
  · rintro ⟨a,b,f,g,j,e⟩
    refine ⟨⟨a,b⟩,fun t δ B h r =>
      ⟨f t δ ⟨h.1,h.2.1⟩ B h.2.2 r,g t δ ⟨h.1,h.2.1⟩ B h.2.2 r,
      j t δ ⟨h.1,h.2.1⟩ B h.2.2 r⟩,?_⟩
    filter_upwards [e] with w hw
    obtain ⟨⟨zw,zl,zu⟩,⟨cw,cl,cu⟩,a,b⟩ := hw
    exact ⟨⟨⟨⟨cw,zw⟩,⟨cl,zl⟩,cu,zu⟩,a⟩,b⟩

def coincide (x y : Run p) (w : p.Sample) :=
  ∀ t, 0 ≤ t → y.work w t = x.work w t ∧ y.lower w t = x.lower w t ∧
    y.upper w t = x.upper w t ∧ y.policy.drift (y.work w t) = x.policy.drift (x.work w t)
theorem preserve (d : GInput p) (x y : Run p) (w : p.Sample) (a : traj d x w)
    (b : coincide x y w) : traj d y w := by
  obtain ⟨⟨a1,a2,a3⟩,⟨c1,c2,c3⟩,h,k⟩ := a
  refine ⟨⟨(b _ le_rfl).1.trans a1,(b _ le_rfl).2.1.trans a2,(b _ le_rfl).2.2.1.trans a3⟩,
    ⟨c1.congr (fun i hi => (b i hi).1),c2.congr (fun i hi => (b i hi).2.1),
    c3.congr (fun i hi => (b i hi).2.2.1)⟩,?_,?_⟩
  · intro t ht
    have e : (∫ v in Ioc 0 t, y.policy.drift (y.work w v)) =
        ∫ v in Ioc 0 t, x.policy.drift (x.work w v) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv using (b v hv.1.le).2.2.2
    rw [(b t ht).1,e,(b t ht).2.1,(b t ht).2.2.1]
    exact h t ht
  intro u v hv
  have r (i : ℝ) (hi : u≤i ∧ i≤v) := (b i (hv.1.trans hi.1)).1
  have u0 := hv.1
  have v0 := hv.1.trans hv.2
  obtain ⟨l,m,n,o⟩ := k u v hv
  rw [(b u u0).2.1,(b v v0).2.1,(b u u0).2.2.1,(b v v0).2.2.1]
  exact ⟨l,m,fun z => n (fun i h => (r i h) ▸ z i h),
    fun z => o (fun i h => (r i h) ▸ z i h)⟩

theorem forward (d : GInput p) (x : Run p) (h : feasible d x) :
    report d (normalize d x) ∧ ∀ᵐ w ∂d.law, coincide x (normalize d x) w := by
  obtain ⟨m,b,f,g,j,r,e⟩ := h
  have z : ∀ᵐ w ∂d.law, coincide x (normalize d x) w := by
    filter_upwards [e] with w hw
    intro t ht
    exact ⟨rfl,rfl,rfl,if_pos ((hw.2.2.1 t ht).1)⟩
  refine ⟨⟨m.ite measurableSet_Icc measurable_const,?_,rawFamily d _ f,rawFamily d _ g,rawFamily d _ j,?_⟩,z⟩
  · intro v
    by_cases a : v ∈ Icc 0 (cap d)
    · rw [if_pos (show v ≥ 0 ∧ v ≤ cap d from a)]
      rw [show (normalize d x).policy.drift v = x.policy.drift v from if_pos a]
      exact abs_le.mpr (b v a)
    · rw [if_neg (show ¬(v ≥ 0 ∧ v ≤ cap d) from a)]
      exact if_neg a
  · filter_upwards [e,z] with w hw hz using preserve d x _ w hw hz

theorem backward (d : GInput p) (hd : (gold p).accepts d) (x : Run p) (h : report d x) :
    ∃ y : Run p, feasible d y ∧ (gold p).observe d y = x.policy ∧
       ∀ᵐ w ∂d.law, coincide y x w := by
  obtain ⟨m,b,f,g,j,e⟩ := h
  obtain ⟨W,w1,w2,w3⟩ := version d hd x.work f (by
    filter_upwards [e] with w h using ⟨h.2.1.1,fun t ht => (h.2.2.1 t ht).1.1,h.1.1⟩)
  obtain ⟨L,l1,_,l3⟩ := version d hd x.lower g (by
    filter_upwards [e] with w h
    refine ⟨h.2.1.2.1,?_,h.1.2.1⟩
    intro t ht; exact h.1.2.1 ▸ (h.2.2.2 0 t ⟨le_rfl,ht⟩).1)
  obtain ⟨U,u1,_,u3⟩ := version d hd x.upper j (by
    filter_upwards [e] with w h
    refine ⟨h.2.1.2.2,?_,h.1.2.2⟩
    intro t ht; exact h.1.2.2 ▸ (h.2.2.2 0 t ⟨le_rfl,ht⟩).2.1)
  let y : Run p := ⟨x.policy,W,L,U⟩
  refine ⟨y,⟨m,?_,w1,l1,u1,w2,?_⟩,?_,?_⟩
  · intro i hi
    have r := b i
    rw [if_pos (show i ≥ 0 ∧ i ≤ cap d from hi)] at r
    exact abs_le.mp r
  · filter_upwards [e,w3,l3,u3] with w h hw hl hu
    exact preserve d x y w h (fun t ht => ⟨hw t ht,hl t ht,hu t ht,congrArg x.policy.drift (hw t ht)⟩)
  · change (⟨fun z => if z ∈ Icc 0 (cap d) then x.policy.drift z else 0⟩ : Plan) = x.policy
    cases x with
    | mk policy w l u =>
      cases policy with
      | mk drift =>
        apply congrArg Plan.mk
        funext i
        by_cases hi : i ∈ Icc 0 (cap d)
        · exact if_pos hi
        · have a := b i
          rw [if_neg (show ¬(i ≥ 0 ∧ i≤cap d) from hi)] at a
          exact (if_neg hi).trans a.symm
  · filter_upwards [w3,l3,u3] with w hw hl hu
    exact fun t ht => ⟨(hw t ht).symm,(hl t ht).symm,(hu t ht).symm,
      congrArg x.policy.drift (hw t ht).symm⟩

def newCharge (d : GInput p) :=
  1 / ∑ i, ∑ j, weight d i * d.inverseA i j * weight d j
def newRush (d : GInput p) :=
  ∑ i, if i.val+1 = p.classes then d.expedite i*d.service i/Real.sqrt (market d) else 0
theorem chargeEq (d : GInput p) : newCharge d = charge d := by
  unfold newCharge charge
  simp only [Finset.mul_sum,mul_assoc]
theorem termFacts (d : GInput p) (hd : (gold p).accepts d) :
    0 < p.classes ∧ 0 < market d ∧ 0 < charge d ∧ 0 ≤ rush d := by
  have pos : 0 < p.classes := hd.1.1
  have e (i : I p) : 0<d.service i ∧ 0≤d.expedite i ∧ 0<d.unrestricted i :=
    ⟨(hd.1.2.2.1 i).2.1,(hd.1.2.2.1 i).2.2.2.1,(hd.1.2.2.1 i).2.2.2.2.1⟩
  have m : 0 < market d := Finset.sum_pos (fun i _ => (e i).2.2) ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  refine ⟨pos,m,?_,?_⟩
  · have econ := hd.1
    exact econ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · rw [rush,dif_pos pos]
    exact div_nonneg (mul_nonneg (mul_nonneg (e _).2.1 (Real.sqrt_nonneg _)) (e _).1.le) m.le
theorem rushEq (d : GInput p) (hd : (gold p).accepts d) : newRush d = rush d := by
  obtain ⟨h,m,_⟩ := termFacts d hd
  let i : I p := ⟨p.classes-1,Nat.sub_lt h (by decide)⟩
  rw [rush,dif_pos h,newRush,Finset.sum_eq_single i]
  · rw [if_pos (show i.val+1=p.classes from Nat.sub_add_cancel h)]
    change d.expedite i * d.service i / Real.sqrt (market d) =
      d.expedite i * Real.sqrt (market d) * d.service i / market d
    rw [div_eq_div_iff (Real.sqrt_pos.mpr m).ne' m.ne']
    calc
      _ = d.expedite i * d.service i * (Real.sqrt (market d))^2 := by rw [Real.sq_sqrt m.le]
      _ = _ := by ring
  · intro j _ hj
    refine if_neg ?_
    intro e
    apply hj;apply Fin.ext
    change j.val=p.classes-1
    omega
  · simp

def gain (d : GInput p) (x : Run p) (w : p.Sample) (s : ℝ) :=
  charge d * (x.policy.drift (x.work w s)+shift d)^2
def newPeriod (d : GInput p) (x : Run p) (t : ℝ) :=
  ∫⁻ w, ENNReal.ofReal (((∫ s, if s ≥ 0 ∧ s ≤ t then newCharge d*
    ((x.policy.drift (x.work w s)+shift d)*(x.policy.drift (x.work w s)+shift d)) else 0)
      + newRush d * x.upper w t)/t) ∂d.law
theorem periodEq (d : GInput p) (hd : (gold p).accepts d) (x y : Run p)
    (hx : feasible d x) (he : ∀ᵐ w ∂d.law, coincide x y w)
    (t : ℝ) (ht : 0<t) : newPeriod d y t = period d x t := by
  obtain ⟨_,_,hp,hr⟩ := termFacts d hd
  unfold newPeriod period
  rw [←Real.volume_eq_stieltjes_id,div_eq_mul_inv,←lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')]
  apply lintegral_congr_ae
  filter_upwards [he,hx.2.2.2.2.2.2] with w hw tr
  have up : 0 ≤ x.upper w t := by
    have h := (tr.2.2.2 0 t ⟨le_rfl,ht.le⟩).2.1
    rwa [tr.1.2.2] at h
  have integralEq : (∫ s, if s≥0 ∧ s≤t then newCharge d*
      ((y.policy.drift (y.work w s)+shift d)*(y.policy.drift (y.work w s)+shift d)) else 0) =
      (∫ s in Ioc 0 t, gain d x w s) := by
    rw [intEq t (fun s => newCharge d*
      ((y.policy.drift (y.work w s)+shift d)*(y.policy.drift (y.work w s)+shift d)))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    dsimp only [gain]
    rw [(hw s hs.1.le).2.2.2,chargeEq,pow_two]
  have mg : Measurable (fun s => gain d x w (max 0 s)) :=
    measurable_const.mul (((hx.1.comp (Regulator.extend tr.2.1.1).measurable).add measurable_const).pow_const 2)
  have bd : IntegrableOn (fun s => gain d x w (max 0 s)) (Ioc 0 t) := by
    refine Measure.integrableOn_of_bounded (M:=charge d*(d.limit + |shift d|)^2)
      (by simp) mg.aestronglyMeasurable ?_
    filter_upwards with s
    have g := (tr.2.2.1 (max 0 s) (le_max_left _ _)).1
    have bound := abs_le.mpr (hx.2.1 _ g)
    rw [gain,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.le (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [←sq_abs]
    exact pow_le_pow_left (abs_nonneg _) ((abs_add _ _).trans
      (add_le_add bound le_rfl)) 2
  have gi : Integrable (gain d x w) (volume.restrict (Ioc 0 t)) := by
    apply Integrable.congr bd
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact congrArg (gain d x w) (max_eq_right hs.1.le)
  have gp : ∀ s, 0 ≤ gain d x w s := fun s => mul_nonneg hp.le (sq_nonneg _)
  rw [integralEq,(hw t ht.le).2.2.1,rushEq d hd, ENNReal.ofReal_div_of_pos ht,
    ENNReal.ofReal_add (integral_nonneg gp) (mul_nonneg hr up),
    ofReal_integral_eq_lintegral_ofReal gi (ae_of_all _ gp),div_eq_mul_inv]
  rfl
theorem price (d : GInput p) (hd : (gold p).accepts d) (x y : Run p)
    (hx : feasible d x) (he : ∀ᵐ w ∂d.law, coincide x y w) :
    (submitted p).value d (encode d y) = (gold p).value d x := by
  change sInf (Set.range fun z : ℝ => sSup (Set.range fun t =>
    if t > max z 0 then newPeriod d y t else 0)) = limsup (period d x) atTop
  rw [← Regulator.tail]
  apply congrArg (fun f : ℝ → ℝ≥0∞ => sInf (Set.range f))
  funext z
  apply congrArg (fun f : ℝ → ℝ≥0∞ => sSup (Set.range f))
  funext t
  split
  · next h => exact periodEq d hd x y hx he t ((le_max_right z 0).trans_lt h)
  · rfl

end Diffusion
open Diffusion
theorem R14result : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have g := (originalRows d x).mp h
    obtain ⟨a,c⟩ := forward d x g
    exact ⟨encode d (Diffusion.normalize d x),(newRows d _).mpr a,rfl,price d hd x _ g c⟩
  · rintro d hd ⟨f,w,l,u⟩ h
    let y : Run p := ⟨f,w,l,u⟩
    obtain ⟨x,a,b,c⟩ := backward d hd y ((newRows d y).mp h)
    exact ⟨x,(originalRows d x).mpr a,b,(price d hd x y a c).symm⟩
end
#print axioms Diffusion.version
#check Diffusion.version
#print axioms Diffusion.newRows
#check Diffusion.newRows
#print axioms Diffusion.originalRows
#check Diffusion.originalRows
#print axioms Diffusion.backward
#check Diffusion.backward
#print axioms Diffusion.price
#check Diffusion.price
#print axioms R14result
#check R14result
