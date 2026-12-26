import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Constructions.Prod.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.SetIntegral
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
-- import Mathlib.MeasureTheory.Integral.Average
-- import Mathlib.Analysis.SpecialFunctions.Integrals
-- import Mathlib.MeasureTheory.Constructions.Prod.Integral
-- import Mathlib.MeasureTheory.Integral.DominatedConvergence
-- import Mathlib.MeasureTheory.Integral.SetIntegral
open WholeReference MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace Posting
variable {p : GParam}
open Lean in
macro "refregular" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "regular"
open Lean in
macro "refrates" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "rates"
open Lean in
macro "refrevenue" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "revenue"
open Lean in
macro "refcontrols" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.WholeReference 0) "WholeReference") "controls"

def hazard (q : ℝ → ℝ) (a s : ℝ) := ∫ u in a..s, q u
def flow (q : ℝ → ℝ) (a b : ℝ) :=
  (volume.restrict (Ioc a b)).withDensity (fun x => ENNReal.ofReal (q x))

lemma hazardDistribution (q : ℝ → ℝ) (hm : Measurable q) (ha : ∀ u, 0 ≤ q u)
    (hi : Integrable q) (a b : ℝ) (hab : a ≤ b) :
    (flow q a b).map (hazard q a) = volume.restrict (Ioc 0 (hazard q a b)) := by
  let F := hazard q a
  haveI : IsFiniteMeasure (flow q a b) :=
    isFiniteMeasure_withDensity_ofReal (hi.restrict (s:=Ioc a b)).2
  have fc : Continuous F := hi.continuous_primitive a
  have fa : F a = 0 := by simp [F,hazard]
  have fm : MonotoneOn F (Icc a b) := by
    intro x hx y _ hxy
    exact intervalIntegral.integral_mono_interval le_rfl hx.1 hxy
      (ae_of_all _ ha) hi.intervalIntegrable
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply fc.measurable measurableSet_Iic,
      Measure.restrict_apply measurableSet_Iic,inter_comm (Iic y),Ioc_inter_Iic,Real.volume_Ioc,sub_zero]
  rw [flow,withDensity_apply _ (fc.measurable measurableSet_Iic),Measure.restrict_restrict
      (fc.measurable measurableSet_Iic)]
  by_cases hy : y < 0
  · have he : F ⁻¹' Iic y ∩ Ioc a b = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      rintro x ⟨h1,h2⟩
      have h := fm (left_mem_Icc.mpr hab) ⟨h2.1.le,h2.2⟩ h2.1.le
      exact hy.not_le (fa.ge.trans (h.trans h1))
    change ∫⁻ x, _ ∂volume.restrict (F ⁻¹' Iic y ∩ Ioc a b) = _
    rw [he, Measure.restrict_empty, lintegral_zero_measure, ENNReal.ofReal_of_nonpos
      (inf_le_right.trans hy.le)]
  let z := F b ⊓ y
  have hz0 : F a ≤ z := le_inf (fm (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab) hab) (fa.le.trans (le_of_not_gt hy))
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hab fc.continuousOn
    (show z ∈ Icc (F a) (F b) from ⟨hz0,inf_le_left⟩)
  have compact : IsCompact (Icc a b ∩ F ⁻¹' Iic y) :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage fc)
  obtain ⟨w,hw,hw'⟩ := compact.exists_isMaxOn
    ⟨v,hv,show F v ≤ y from hv'.le.trans inf_le_right⟩ continuous_id.continuousOn
  have wf : F w = z := le_antisymm (le_inf (fm hw.1 (right_mem_Icc.mpr hab) hw.1.2) hw.2)
    (hv'.ge.trans (fm hv hw.1 (hw' ⟨hv,hv'.le.trans inf_le_right⟩)))
  have he : F ⁻¹' Iic y ∩ Ioc a b = Ioc a w := by
    ext x
    constructor
    · rintro ⟨hyx,hx⟩
      exact ⟨hx.1,hw' ⟨⟨hx.1.le,hx.2⟩,hyx⟩⟩
    · intro hx
      have hxb := hx.2.trans hw.1.2
      exact ⟨(fm ⟨hx.1.le,hxb⟩ hw.1 hx.2).trans hw.2,hx.1,hxb⟩
  change ∫⁻ x, ENNReal.ofReal (q x) ∂volume.restrict (F ⁻¹' Iic y ∩ Ioc a b) = ENNReal.ofReal z
  rw [he, ← ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ ha),
      ← intervalIntegral.integral_of_le hw.1.1, ← wf]
  rfl

lemma integrateFlow (q : ℝ → ℝ) (hm : Measurable q) (ha : ∀ u, 0 ≤ q u)
    (a b : ℝ) (g : ℝ → ℝ) :
    (∫ x, g x ∂flow q a b) = ∫ x in Ioc a b, q x * g x := by
  have he : flow q a b = (volume.restrict (Ioc a b)).withDensity
      (fun x => (Real.toNNReal (q x) : ℝ≥0∞)) := by
    rfl
  rw [he,integral_withDensity_eq_integral_smul hm.real_toNNReal]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [NNReal.smul_def, Real.coe_toNNReal _ (ha x)]

theorem poisson (q : ℝ → ℝ) (hm : Measurable q) (ha : ∀ u, 0 ≤ q u)
    (hi : Integrable q) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in Ioc a b, q x * Real.exp (-hazard q a x)) = 1 - Real.exp (-hazard q a b) := by
  have fc : Continuous (hazard q a) := hi.continuous_primitive a
  have nn : 0 ≤ hazard q a b := intervalIntegral.integral_nonneg hab (fun x _ => ha x)
  rw [← integrateFlow q hm ha a b (fun x => Real.exp (-hazard q a x)),
      ← integral_map fc.measurable.aemeasurable
        (f:=fun x : ℝ => Real.exp (-x)) (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable,
      hazardDistribution q hm ha hi a b hab, ← intervalIntegral.integral_of_le nn,
      intervalIntegral.integral_comp_neg Real.exp,integral_exp,neg_zero,Real.exp_zero]

abbrev H := ℕ → ℝ
abbrev Stage (k : ℕ) := (Fin k → ℝ) × ℝ
def view (k : ℕ) (h : H) (t : ℝ) : Stage k := (fun i => h i.val,t)
def valid (d : Input p) (k : ℕ) (h : H) (t : ℝ) : Prop :=
  k ≤ p.inventory ∧ (0 ≤ t ∧ t ≤ d.horizon) ∧
  (∀ i : Fin k, h i.val > 0 ∧ h i.val ≤ t) ∧
  ∀ i j : Fin k, i.val < j.val → h i.val < h j.val
def l (u : Plan p) (k : ℕ) (h : H) (t : ℝ) := u.rate k (fun i => h i.val) 0 t
def push (k : ℕ) (h : H) (s : ℝ) : H := fun j => if j = k then s else h j
def family (k : ℕ) (C : Set (Stage k) → Prop) : Prop :=
  C {_x | True} ∧ (∀ A, C A → C {x | ¬ A x}) ∧
  (∀ f : ℕ → Set (Stage k), (∀ i, C (f i)) → C {x | ∃ i, f i x}) ∧
  (∀ i z, C {x | x.1 i ≤ z}) ∧ ∀ z, C {x | x.2 ≤ z}

lemma borel (k : ℕ) : family k MeasurableSet := by
  refine ⟨MeasurableSet.univ,fun _ ha => ha.compl,?_,?_,?_⟩
  · intro f hf
    have h : {x | ∃ i, f i x} = ⋃ i, f i := by ext x;simp only [mem_setOf_eq,mem_iUnion];rfl
    rw [h]
    exact MeasurableSet.iUnion hf
  · exact fun i z => ((measurable_pi_apply i).comp measurable_fst) measurableSet_Iic
  · exact fun z => measurable_snd measurableSet_Iic

lemma smallest (k : ℕ) (C : Set (Stage k) → Prop) (hc : family k C) :
    ∀ A, MeasurableSet A → C A := by
  rcases hc with ⟨hu,hc,hi,h1,h2⟩
  have he : C ∅ := by
    have hh : ∅ = {x : Stage k | x ∉ ({_x | True} : Set (Stage k))} := by ext;simp
    rw [hh]
    exact hc _ hu
  let M : MeasurableSpace (Stage k) := inferInstance
  let m : MeasurableSpace (Stage k) :=
    ⟨C,he,hc,fun f hf => by
      have eq : (⋃ i, f i) = {x | ∃ i, f i x} := by ext x;simp only [mem_setOf_eq,mem_iUnion];rfl
      rw [eq]
      exact hi f hf⟩
  have h : @Measurable _ _ m M (fun x : Stage k => (x.1,x.2)) := by
    letI := m
    exact (measurable_pi_lambda (fun x : Stage k => x.1)
      (fun i => measurable_of_Iic (h1 i))).prod_mk (measurable_of_Iic h2)
  exact fun _ ha => h ha

def admissible (d : Input p) (u : Plan p) : Prop :=
  (∀ k, k ≤ p.inventory → ∀ z, ∃ A : Set (Stage k), MeasurableSet A ∧
    ∀ h t, valid d k h t → (view k h t ∈ A ↔ l u k h t ≤ z)) ∧
  ∀ k h t, valid d k h t → l u k h t ∈ refrates d ∧
    (∀ seed, u.rate k (fun i => h i.val) seed t = l u k h t) ∧
    (k = p.inventory → l u k h t = 0)

def q (d : Input p) (u : Plan p) (k : ℕ) (h : H) (a : ℝ) :=
  (Icc a d.horizon).indicator (l u k h)
lemma later {d : Input p} {k : ℕ} {h : H} {a t : ℝ} (ha : valid d k h a)
    (ht : t ∈ Icc a d.horizon) : valid d k h t :=
  ⟨ha.1,⟨ha.2.1.1.trans ht.1,ht.2⟩,
    fun i => ⟨(ha.2.2.1 i).1,(ha.2.2.1 i).2.trans ht.1⟩,ha.2.2.2⟩

lemma next {d : Input p} {k : ℕ} {h : H} {a s : ℝ} (ha : valid d k h a)
    (hk : k ≠ p.inventory) (hs : s ∈ Ioc a d.horizon) : valid d (k+1) (push k h s) s := by
  have ps := lt_of_le_of_lt ha.2.1.1 hs.1
  refine ⟨by have := ha.1;omega, ⟨ps.le,hs.2⟩,?_,?_⟩
  · intro i
    by_cases hi : i.val = k
    · simp [push,hi,ps]
    · simp only [push,if_neg hi]
      let j : Fin k := ⟨i.val,by omega⟩
      exact ⟨(ha.2.2.1 j).1,(ha.2.2.1 j).2.trans hs.1.le⟩
  · intro i j hij
    let r : Fin k := ⟨i.val,by omega⟩
    rw [push,if_neg (show i.val ≠ k by omega),push]
    split
    · exact lt_of_le_of_lt (ha.2.2.1 r).2 hs.1
    · exact ha.2.2.2 r ⟨j.val,by omega⟩ hij

lemma bounded {d : Input p} (hd : refregular d) {z : ℝ} (hz : z ∈ refrates d) :
    0 ≤ z ∧ z ≤ d.demand 0 := by
  rcases hz with hz|⟨x,hx,rfl⟩
  · exact ⟨le_of_eq hz.symm,hz.le.trans (hd.2.1 0 le_rfl)⟩
  · exact ⟨hd.2.1 _ hx,hd.2.2.1 (left_mem_Ici) hx hx⟩

lemma measured {d : Input p} (hd : refregular d) {u : Plan p} (hu : admissible d u)
    {k : ℕ} {h : H} {a : ℝ} (ha : valid d k h a) :
    Measurable (q d u k h a) ∧ (∀ s, 0 ≤ q d u k h a s) ∧ Integrable (q d u k h a) := by
  have hm : Measurable (q d u k h a) := by
    apply measurable_of_Iic
    intro z
    obtain ⟨A,hA,he⟩ := hu.1 k ha.1 z
    have hv : Measurable (view k h) := measurable_prod_mk_left
    have eq : (q d u k h a) ⁻¹' Iic z =
        (Icc a d.horizon ∩ view k h ⁻¹' A) ∪ ((Icc a d.horizon)ᶜ ∩ (fun _ : ℝ => (0 : ℝ)) ⁻¹' Iic z) := by
      ext x
      by_cases hx : x ∈ Icc a d.horizon
      · simp only [q,mem_preimage,indicator_of_mem hx,mem_Iic,mem_union,mem_inter_iff,
          mem_compl_iff,he h x (later ha hx),hx,not_true,false_and,or_false,true_and]
      · simp only [q,mem_preimage,indicator_of_not_mem hx,mem_Iic,mem_union,mem_inter_iff,
          mem_compl_iff,hx,not_false_eq_true,false_and,false_or,true_and]
    rw [eq]
    exact (measurableSet_Icc.inter (hv hA)).union
      (measurableSet_Icc.compl.inter (measurable_const measurableSet_Iic))
  have hb : ∀ t, 0 ≤ q d u k h a t ∧ q d u k h a t ≤ (Icc a d.horizon).indicator
      (fun _ => d.demand 0) t := by
    intro t
    by_cases ht : t ∈ Icc a d.horizon
    · simp only [q,indicator_of_mem ht]
      exact bounded hd (hu.2 k h t (later ha ht)).1
    · simp [q,ht]
  refine ⟨hm,fun t => (hb t).1,?_⟩
  have hi : IntegrableOn (fun _ : ℝ => d.demand 0) (Icc a d.horizon) :=
    integrableOn_const.mpr (Or.inr (by simp))
  exact (hi.integrable_indicator measurableSet_Icc).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (hb t).1];exact (hb t).2)


abbrev Aux := ℕ → H → ℝ → ℝ

def stop (d : Input p) (u : Plan p) (k : ℕ) (h : H) (a s : ℝ) :=
  ∫ r : ℝ, if r ≥ a ∧ r ≤ s then l u k h r else 0
def charge (d : Input p) (u : Plan p) (k : ℕ) (h : H) (s : ℝ) :=
  if l u k h s > 0 then d.inverse (l u k h s) else 0
def recur (d : Input p) (u : Plan p) (V : Aux) (k : ℕ) (h : H) (a : ℝ) :=
  if k = p.inventory then 0 else
    ∫ s : ℝ, if a < s ∧ s ≤ d.horizon then
      Real.exp (-stop d u k h a s) * l u k h s * (charge d u k h s + V (k+1) (push k h s) s) else 0

lemma reassemble {d : Input p} (hd : refregular d) (u : Plan p) (V : Aux) :
    (submitted p).feasible d (u,V) ↔ admissible d u ∧
    ∀ k h a, valid d k h a → V k h a = recur d u V k h a := by
  constructor
  · rintro ⟨⟨hs,hl⟩,hz,hv⟩
    refine ⟨⟨fun k hk z => hs k MeasurableSet z ⟨hk,borel k⟩,?_⟩,hv⟩
    intro k h t ht
    obtain ⟨hn,hp,he⟩ := hl k h t ht
    refine ⟨?_,he, fun hk => hz k h t ⟨ht,hk⟩⟩
    rcases eq_or_lt_of_le hn with hh|hh
    · exact Or.inl hh.symm
    · exact Or.inr ⟨_,(hp hh).1,(hp hh).2⟩
  · rintro ⟨ha,hv⟩
    refine ⟨⟨?_,?_⟩,?_,hv⟩
    · rintro k C z ⟨hk,hc⟩
      obtain ⟨A,hA,he⟩ := ha.1 k hk z
      exact ⟨A,smallest k C hc A hA,he⟩
    · intro k h t ht
      obtain ⟨hr,he,_⟩ := ha.2 k h t ht
      refine ⟨(bounded hd hr).1,?_,he⟩
      change 0 < l u k h t → 0 ≤ d.inverse (l u k h t) ∧ d.demand (d.inverse (l u k h t)) = l u k h t
      intro hp
      rcases hr with hr|⟨x,hx,hx'⟩
      · exact False.elim (hp.ne' hr)
      · rw [←hx',hd.2.2.2.2.2.1 x hx (hx'.symm ▸ hp)]
        exact ⟨hx,rfl⟩
    · rintro k h t ⟨ht,hk⟩
      exact (ha.2 k h t ht).2.2 hk


set_option maxRecDepth 500
set_option maxHeartbeats 180000
def density (f : ℝ → ℝ) (a s : ℝ) := f s * Real.exp (-hazard f a s)
def sale (d : Input p) (u : Plan p) (k : ℕ) (h : H) (a : ℝ) :=
  flow (density (q d u k h a) a) a d.horizon

lemma hazard_eq {d : Input p} (u : Plan p) (k : ℕ) (h : H) {a b : ℝ}
    (hb : b ∈ Icc a d.horizon) :
    hazard (q d u k h a) a b = (∫ r in Ioc a b, l u k h r) ∧
    stop d u k h a b = ∫ r in Ioc a b, l u k h r := by
  constructor
  · rw [hazard, intervalIntegral.integral_of_le hb.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact
      indicator_of_mem (show r ∈ Icc a d.horizon from ⟨hr.1.le,hr.2.trans hb.2⟩) _
  · have eq : stop d u k h a b = ∫ r, (Icc a b).indicator (l u k h) r := by
      unfold stop
      apply integral_congr_ae
      exact ae_of_all _ fun r => by simp [Set.indicator,mem_Icc,ge_iff_le]
    rw [eq,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc]

lemma regularDensity {f : ℝ → ℝ} (h : Measurable f ∧ (∀ t, 0 ≤ f t) ∧ Integrable f)
    (a : ℝ) : Measurable (density f a) ∧ (∀ t, 0 ≤ density f a t) ∧
    IntegrableOn (density f a) (Ici a) := by
  have hf : Continuous (hazard f a) := h.2.2.continuous_primitive a
  have hm : Measurable (density f a) :=
    h.1.mul (Real.continuous_exp.comp hf.neg).measurable
  have hn (t : ℝ) : 0 ≤ density f a t := mul_nonneg (h.2.1 t) (Real.exp_pos _).le
  refine ⟨hm,hn,h.2.2.restrict.mono' hm.aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hta : a ≤ t := ht
  rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
  apply mul_le_of_le_one_right (h.2.1 _)
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (intervalIntegral.integral_nonneg hta (fun x _ => h.2.1 x)))

lemma densityRange {f : ℝ → ℝ} {a b : ℝ} (h : IntegrableOn f (Ici a)) :
    IntegrableOn f (Ioc a b) := by
  exact h.mono_set (show Ioc a b ⊆ Ici a from fun _ hx => hx.1.le)


lemma mass {f : ℝ → ℝ} {a b t : ℝ} (hf : Measurable f ∧ (∀ s, 0 ≤ f s) ∧ Integrable f)
    (hb : b ∈ Icc a t) : flow (density f a) a t (Ioc a b) =
      ENNReal.ofReal (1 - Real.exp (-hazard f a b)) := by
  obtain ⟨hm,hn,hi⟩ := regularDensity hf a
  have hi' := densityRange (b:=b) hi
  rw [flow,withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,inter_eq_self_of_subset_left (show Ioc a b ⊆ Ioc a t from Ioc_subset_Ioc le_rfl hb.2),
      ← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hn)]
  exact congrArg ENNReal.ofReal (poisson _ hf.1 hf.2.1 hf.2.2 a b hb.1)

theorem survival {d : Input p} (hd : refregular d) {u : Plan p} (hu : admissible d u)
    {k : ℕ} {h : H} {a b : ℝ} (ha : valid d k h a) (hb : b ∈ Icc a d.horizon) :
    sale d u k h a (Ioc a b) =
      ENNReal.ofReal (1 - Real.exp (-(∫ r in Ioc a b, l u k h r))) := by
  rw [sale,mass (measured hd hu ha) hb,(hazard_eq u k h hb).1]

def after (d : Input p) (u : Plan p) : ℕ → Aux
| 0 => fun _ _ _ => 0
| n+1 => fun k h a => ∫ s, charge d u k h s + after d u n (k+1) (push k h s) s ∂sale d u k h a
def expected (d : Input p) (u : Plan p) : Aux :=
  fun k h a => after d u (p.inventory-k) k h a

lemma step {d : Input p} (hd : refregular d) {u : Plan p} (hu : admissible d u)
    {k : ℕ} {h : H} {a : ℝ} (ha : valid d k h a) (hk : k ≠ p.inventory) (V : Aux) :
    recur d u V k h a =
    ∫ s, charge d u k h s + V (k+1) (push k h s) s ∂sale d u k h a := by
  obtain ⟨hm,hn,_⟩ := regularDensity (measured hd hu ha) a
  rw [recur,if_neg hk,sale,integrateFlow _ hm hn]
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  by_cases ht : t ∈ Ioc a d.horizon
  · rw [if_pos (show a < t ∧ t ≤ d.horizon from ht), indicator_of_mem ht, density,
        (hazard_eq u k h ⟨ht.1.le,ht.2⟩).1,(hazard_eq u k h ⟨ht.1.le,ht.2⟩).2,
        q,indicator_of_mem (show t ∈ Icc a d.horizon from ⟨ht.1.le,ht.2⟩),mul_comm (l u k h t)]
  · rw [if_neg (show ¬(a < t ∧ t ≤ d.horizon) from ht), indicator_of_not_mem ht]

theorem projects {d : Input p} (hd : refregular d) {u : Plan p} (hu : admissible d u)
    {k : ℕ} {h : H} {a : ℝ} (ha : valid d k h a) :
    expected d u k h a = recur d u (expected d u) k h a := by
  by_cases hk : k = p.inventory
  · rw [recur,if_pos hk,expected,hk,Nat.sub_self,after]
  · rw [step hd hu ha hk,expected]
    have hn : p.inventory - k = (p.inventory-(k+1))+1 := by have := ha.1;omega
    rw [hn,after]
    rfl

theorem unique {d : Input p} (hd : refregular d) {u : Plan p} {V : Aux}
    (hv : (submitted p).feasible d (u,V)) {k : ℕ} {h : H} {a : ℝ} (ha : valid d k h a) :
    V k h a = expected d u k h a := by
  obtain ⟨hu,hh⟩ := (reassemble hd _ _).mp hv
  generalize he : p.inventory - k = m
  induction m generalizing k h a with
  | zero =>
    have hk : k = p.inventory := by have := ha.1; omega
    rw [hh _ _ _ ha,projects hd hu ha,recur,recur,if_pos hk,if_pos hk]
  | succ m ih =>
    have hk : k ≠ p.inventory := by omega
    rw [hh _ _ _ ha,projects hd hu ha,recur,recur,if_neg hk,if_neg hk]
    apply integral_congr_ae
    refine ae_of_all _ fun s => ?_
    dsimp only
    split
    · rename_i hs
      rw [ih (next ha hk hs) (by omega)]
    · rfl


abbrev State := H × ℝ
lemma legalMeasurable (d : Input p) (k : ℕ) :
    MeasurableSet {x : State | valid d k x.1 x.2} := by
  have m (i : ℕ) : Measurable (fun x : State => x.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  rw [measurableSet_setOf]
  exact measurable_const.and
    (((measurableSet_le measurable_const measurable_snd).mem.and
      (measurableSet_le measurable_snd measurable_const).mem).and
      ((Measurable.forall fun i : Fin k =>
        (measurableSet_lt measurable_const (m i.val)).mem.and
        (measurableSet_le (m i.val) measurable_snd).mem).and
      (Measurable.forall fun i : Fin k => Measurable.forall fun j : Fin k =>
        measurable_const.imp (measurableSet_lt (m i.val) (m j.val)).mem)))

def clean (d : Input p) (u : Plan p) (k : ℕ) (x : State) :=
  if valid d k x.1 x.2 then l u k x.1 x.2 else 0
lemma cleanMeas {d : Input p} {u : Plan p} (hu : admissible d u) (k : ℕ) :
    Measurable (clean d u k) := by
  by_cases hn : k ≤ p.inventory
  · apply measurable_of_Iic
    intro z
    obtain ⟨A,hA,he⟩ := hu.1 k hn z
    let R := {x : State | valid d k x.1 x.2}
    have hr : MeasurableSet R := legalMeasurable d k
    let v := fun x : State => view k x.1 x.2
    have hv : Measurable v :=
      (measurable_pi_lambda (fun x : State => fun i : Fin k => x.1 i.val)
      (fun i => (measurable_pi_apply i.val).comp measurable_fst)).prod_mk measurable_snd
    have eq : (clean d u k) ⁻¹' Iic z = (R ∩ v ⁻¹' A) ∪ (Rᶜ ∩ (fun _ : State => (0 : ℝ)) ⁻¹' Iic z) := by
      ext x
      by_cases hx : valid d k x.1 x.2
      · simp only [R,v,clean,if_true,mem_preimage,if_pos hx,mem_Iic,mem_union,mem_inter_iff,
          mem_setOf_eq,mem_compl_iff,he _ _ hx,hx,not_true,false_and,or_false,true_and]
      · simp only [R,clean,if_false,mem_preimage,if_neg hx,mem_Iic,mem_union,mem_inter_iff,
          mem_setOf_eq,mem_compl_iff,hx,not_false_eq_true,false_and,false_or,true_and]
    rw [eq]
    exact (hr.inter (hv hA)).union (hr.compl.inter (measurable_const measurableSet_Iic))
  · have eq : clean d u k = fun _ => 0 := by
      funext x
      exact if_neg (fun h => hn h.1)
    rw [eq]
    exact measurable_const



abbrev Cell := State × ℝ
def emission (d : Input p) (u : Plan p) (k : ℕ) (w : Cell) :=
    clean d u k (w.1.1,w.2)
def increment (d : Input p) (u : Plan p) (k : ℕ) (w : Cell) :=
  ∫ s, if w.1.2 ≤ s ∧ s ≤ w.2 then clean d u k (w.1.1,s) else 0
def worth (d : Input p) (u : Plan p) (k : ℕ) (V : State → ℝ) (w : Cell) :=
    Real.exp (-increment d u k w) * (refrevenue d (emission d u k w) +
    emission d u k w * V (push k w.1.1 w.2,w.2))
def aggregate (d : Input p) (u : Plan p) (k : ℕ) (V : State → ℝ) (x : State) :=
  ∫ s in Ioc x.2 d.horizon, worth d u k V (x,s)

lemma measure_aggregate {d : Input p} (hd : refregular d) {u : Plan p} (hu : admissible d u)
    (k : ℕ) {V : State → ℝ} (hv : Measurable V) :
    Measurable (worth d u k V) ∧ Measurable (aggregate d u k V) := by
  have hl := cleanMeas hu k
  have he : Measurable (emission d u k) :=
    hl.comp ((measurable_fst.fst).prod_mk measurable_snd)
  have hr : Measurable (fun w => refrevenue d (emission d u k w)) := by
    have hx (w : Cell) : emission d u k w ∈ refrates d := by
      unfold emission clean
      split
      · rename_i h
        exact (hu.2 _ _ _ h).1
      · exact Or.inl rfl
    have hc : ContinuousOn (refrevenue d) (refrates d) := hd.2.2.2.2.2.2.2.1
    exact hc.restrict.measurable.comp (he.subtype_mk (h:=hx))
  have hm : Measurable (increment d u k) := by
    let f : Cell × ℝ → ℝ := fun x => if x.1.1.2 ≤ x.2 ∧ x.2 ≤ x.1.2 then clean d u k (x.1.1.1,x.2) else 0
    have hf : Measurable f :=
      Measurable.ite ((measurableSet_le measurable_fst.fst.snd measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst.snd))
        (hl.comp (measurable_fst.fst.fst.prod_mk measurable_snd)) measurable_const
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  have hs : Measurable (fun w : Cell => push k w.1.1 w.2) := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i = k
    · simp only [push,hi,if_true]
      exact measurable_snd
    · simp only [push,if_neg hi]
      exact (measurable_pi_apply i).comp measurable_fst.fst
  have hw : Measurable (worth d u k V) :=
    (Real.continuous_exp.measurable.comp hm.neg).mul
      (hr.add (he.mul (hv.comp (hs.prod_mk measurable_snd))))
  refine ⟨hw,?_⟩
  let j := {w : Cell | w.1.2 < w.2 ∧ w.2 ≤ d.horizon}
  have hj : MeasurableSet j := (measurableSet_lt measurable_fst.snd measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  have eq : aggregate d u k V = fun x => ∫ s, j.indicator (worth d u k V) (x,s) := by
    funext x
    rw [aggregate,← integral_indicator measurableSet_Ioc]
    rfl
  rw [eq]
  exact (hw.indicator hj).stronglyMeasurable.integral_prod_right'.measurable


lemma revenueBound {d : Input p} (hd : refregular d) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ refrates d, ‖refrevenue d z‖ ≤ R := by
  obtain ⟨R,hr⟩ := hd.2.2.2.2.2.2.2.2.1
  refine ⟨|R|,abs_nonneg _,?_⟩
  intro z hz
  have hn : 0 ≤ refrevenue d z := by
    change 0 ≤ if z = 0 then 0 else z*d.inverse z
    split
    · exact le_rfl
    · rename_i h
      have hp := lt_of_le_of_ne (bounded hd hz).1 (Ne.symm h)
      rcases hz with he|⟨x,hx,hx'⟩
      · exact False.elim (h he)
      · rw [← hx',hd.2.2.2.2.2.1 x hx (hx'.symm ▸ hp)]
        exact mul_nonneg (hd.2.1 _ hx) hx
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact (hr ⟨_,hz,rfl⟩).trans (le_abs_self R)

lemma weighted {d : Input p} (hd : refregular d) {u : Plan p} (hu : admissible d u)
    {k : ℕ} {h : H} {a s : ℝ} (ha : valid d k h a) (hs : s ∈ Ioc a d.horizon)
    (V : State → ℝ) :
    worth d u k V ((h,a),s) =
      density (q d u k h a) a s * (charge d u k h s + V (push k h s,s)) ∧
    ‖worth d u k V ((h,a),s)‖ ≤
      ‖refrevenue d (l u k h s)‖ + d.demand 0 * ‖V (push k h s,s)‖ := by
  have hs' : s ∈ Icc a d.horizon := ⟨hs.1.le,hs.2⟩
  have hl := bounded hd (hu.2 k h s (later ha hs')).1
  have he : emission d u k ((h,a),s) = l u k h s := if_pos (later ha hs')
  have hi : increment d u k ((h,a),s) = hazard (q d u k h a) a s := by
    rw [(hazard_eq u k h hs').1,←(hazard_eq u k h hs').2]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    by_cases hx : a ≤ x ∧ x ≤ s
    · rw [if_pos hx,if_pos hx,clean,if_pos (later ha ⟨hx.1,hx.2.trans hs.2⟩)]
    · rw [if_neg hx,if_neg hx]
  have hp : refrevenue d (l u k h s) = l u k h s * charge d u k h s := by
    change (if l u k h s = 0 then 0 else l u k h s * d.inverse (l u k h s)) = _
    rcases eq_or_lt_of_le hl.1 with h0|h0
    · rw [if_pos h0.symm,←h0,zero_mul]
    · simp only [charge,if_pos h0,if_neg h0.ne']
  rw [worth,he,hi]
  constructor
  · rw [density,q,indicator_of_mem hs',hp]
    ring
  · have hn : 0 ≤ hazard (q d u k h a) a s :=
      intervalIntegral.integral_nonneg hs.1.le (fun x _ => (measured hd hu ha).2.1 x)
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr hn))).trans ((norm_add_le _ _).trans (add_le_add_left ?_ _))
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hl.1]
    exact mul_le_mul_of_nonneg_right hl.2 (norm_nonneg _)

lemma flowInt {f g : ℝ → ℝ} (hm : Measurable f) (hn : ∀ t, 0 ≤ f t)
    (a b : ℝ) : Integrable g (flow f a b) ↔ IntegrableOn (fun t => f t * g t) (Ioc a b) := by
  rw [flow,integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  rfl

def moment (d : Input p) (u : Plan p) (k : ℕ) (h : H) (a : ℝ) :=
  Integrable (fun s => charge d u k h s + expected d u (k+1) (push k h s) s)
      (sale d u k h a)

theorem tails {d : Input p} (hd : refregular d) {u : Plan p} (hu : admissible d u)
    (k : ℕ) (hk : k ≤ p.inventory) :
    ∃ V : State → ℝ, Measurable V ∧ ∃ B : ℝ, 0 ≤ B ∧
    ∀ h a, valid d k h a → V (h,a) = expected d u k h a ∧ ‖V (h,a)‖ ≤ B ∧
      (k ≠ p.inventory → moment d u k h a) := by
  generalize hn : p.inventory - k = n
  induction n generalizing k with
  | zero =>
    refine ⟨fun _ => 0,measurable_const,0,le_rfl,?_⟩
    intro h a ha
    exact ⟨by rw [expected,hn,after],norm_zero.le,fun he => False.elim (he (by omega))⟩
  | succ n ih =>
    obtain ⟨V,hv,B,hB,hv'⟩ := ih (k+1) (by omega) (by omega)
    have hk' : k ≠ p.inventory := by omega
    obtain ⟨R,hR,hR'⟩ := revenueBound hd
    have hD := hd.2.1 0 le_rfl
    obtain ⟨hw,hm⟩ := measure_aggregate hd hu k hv
    let C := R + d.demand 0 * B
    have hC : 0 ≤ C := add_nonneg hR (mul_nonneg hD hB)
    refine ⟨aggregate d u k V,hm,C*d.horizon,mul_nonneg hC hd.1.le,?_⟩
    intro h a ha
    let f := fun s => worth d u k V ((h,a),s)
    have mf : Measurable f := hw.comp measurable_prod_mk_left
    have bound : ∀ s ∈ Ioc a d.horizon, ‖f s‖ ≤ C := by
      intro s hs
      exact (weighted hd hu ha hs V).2.trans (add_le_add
        (hR' _ (hu.2 k h s (later ha ⟨hs.1.le,hs.2⟩)).1)
        (mul_le_mul_of_nonneg_left (hv' _ _ (next ha hk' hs)).2.1 hD))
    have hi : IntegrableOn f (Ioc a d.horizon) := by
      have hc : IntegrableOn (fun _ => C) (Ioc a d.horizon) := integrableOn_const.mpr (Or.inr (by simp))
      exact Integrable.mono' hc mf.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono bound)
    have eq : f =ᵐ[volume.restrict (Ioc a d.horizon)]
      (fun s => density (q d u k h a) a s * (charge d u k h s + expected d u (k+1) (push k h s) s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp only [f]
      rw [(weighted hd hu ha hs V).1,(hv' _ _ (next ha hk' hs)).1]
    obtain ⟨hdm,hdn,_⟩ := regularDensity (measured hd hu ha) a
    refine ⟨?_,?_,?_⟩
    · rw [projects hd hu ha,step hd hu ha hk',sale,integrateFlow _ hdm hdn]
      exact integral_congr_ae eq
    · have lim := norm_setIntegral_le_of_norm_le_const
        (show volume (Ioc a d.horizon) < ⊤ by simp) bound mf.aestronglyMeasurable
      rw [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2.1.2)] at lim
      exact lim.trans (mul_le_mul_of_nonneg_left (sub_le_self _ ha.2.1.1) hC)
    · intro _
      exact (flowInt hdm hdn _ _).mpr (Integrable.congr hi eq)


lemma rootValid {d : Input p} (hd : refregular d) : valid d 0 (fun _ => 0) 0 :=
  ⟨Nat.zero_le _,⟨le_rfl,hd.1.le⟩,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

def earned (d : Input p) (u : Plan p) := expected d u 0 (fun _ => 0) 0

-- The deterministic controls live on the ordered sale-history filtration.
-- Identical extensions on unavailable histories are never required.
theorem premium {d : Input p} (hd : refregular d) (u : Plan p) (r : ℝ) :
    (∃ V : Aux, (submitted p).feasible d (u,V) ∧ (submitted p).value d (u,V) = r) ↔
      admissible d u ∧ earned d u = r := by
  constructor
  · rintro ⟨V,hv,he⟩
    exact ⟨((reassemble hd u V).mp hv).1,(unique hd hv (rootValid hd)).symm.trans he⟩
  · rintro ⟨hu,rfl⟩
    exact ⟨expected d u,(reassemble hd _ _).mpr ⟨hu,fun _ _ _ ha => projects hd hu ha⟩,rfl⟩

theorem finite {d : Input p} (hd : refregular d) {u : Plan p} (hu : admissible d u)
    {k : ℕ} {h : H} {a : ℝ} (ha : valid d k h a) (hk : k ≠ p.inventory) :
    moment d u k h a := by
  obtain ⟨_,_,_,_,hv⟩ := tails hd hu k ha.1
  exact (hv h a ha).2.2 hk

-- Any randomized choice of a history-dependent price policy has a pure
-- realization with at least its mean revenue. The randomization is ex ante.
theorem pure {d : Input p} (hd : refregular d) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → Plan p)
    (hf : ∀ ω, admissible d (U ω)) (hi : Integrable (fun ω => earned d (U ω)) μ) :
    ∃ x, (submitted p).feasible d x ∧
      (∫ ω, earned d (U ω) ∂μ) ≤ (submitted p).value d x := by
  obtain ⟨ω,hω⟩ := exists_integral_le hi
  obtain ⟨V,hv,he⟩ := (premium hd (U ω) _).mpr ⟨hf ω,rfl⟩
  exact ⟨(U ω,V),hv,he.symm ▸ hω⟩


end Posting
open Posting
theorem effective {p : GParam} (d : Input p) (hd : (gold p).accepts d) (u : Plan p) (r : ℝ) :
    ((∃ V : Aux, (submitted p).feasible d (u,V) ∧ (submitted p).value d (u,V) = r) ↔
      admissible d u ∧ earned d u = r) ∧
    (admissible d u → ∀ k h a, valid d k h a →
      (k ≠ p.inventory → moment d u k h a) ∧
      ∀ b ∈ Icc a d.horizon, sale d u k h a (Ioc a b) =
        ENNReal.ofReal (1 - Real.exp (-(∫ s in Ioc a b, l u k h s)))) := by
  exact ⟨premium hd u r,fun hu _ _ _ ha => ⟨finite hd hu ha,fun _ hb => survival hd hu ha hb⟩⟩
end
#print axioms Posting.poisson
#print axioms Posting.pure
#print axioms effective

#check effective

#check Posting.poisson
#check Posting.pure
#check effective
