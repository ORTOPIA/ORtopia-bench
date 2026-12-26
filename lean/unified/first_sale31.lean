import Upgrade
import Mathlib.Tactic
open WholeReference MeasureTheory Set Filter Posting
open scoped BigOperators ENNReal
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
local instance {α : Type} [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.generateFrom
    ({E | ∃ A : Set α, MeasurableSet A ∧ E = Option.some '' A} ∪ {{none}})
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedVariables false
namespace FirstSale31

/- One unit of stock. The first uniform draw is the private seed. For the
   lower half of seeds a second uniform draw gives the exponential clock
   with hazard 1/4. The other seeds never post a positive rate. The sample
   map records at most one sale and censors all sales after the horizon. -/

def seedLaw : Measure ℝ := volume.restrict (Ico 0 1)
local instance seedProb : IsProbabilityMeasure seedLaw := by
  constructor
  simp [seedLaw,Real.volume_Ico]
def pair := seedLaw.prod seedLaw
def keep (z : ℝ) := Real.exp (-(z/4))
def earlySeed := Iic (1/2:ℝ)
def saleTime (u : ℝ) := -4 * Real.log u
def clock (x : ℝ × ℝ) : Option ℝ :=
  if x.1 ≤ 1/2 ∧ keep 1 ≤ x.2 then some (saleTime x.2) else none
def sample (x : ℝ × ℝ) : Path par := (x.1,fun _ => clock x)
def law : Measure (Path par) := Measure.map sample pair
def tariff : Plan par :=
  ⟨fun k _ seed _ => if k = 0 ∧ seed ≤ 1/2 then 1/4 else 0⟩
def run : Run par := ⟨tariff,law⟩

theorem mNone : MeasurableSet ({none} : Set (Option ℝ)) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr (mem_singleton _))
theorem mSome {A : Set ℝ} (h : MeasurableSet A) :
    MeasurableSet (Option.some '' A) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨A,h,rfl⟩)
theorem mClock : Measurable clock := by
  have b : Measurable (fun u : ℝ => (some u : Option ℝ)) := by
    apply measurable_generateFrom
    rintro A (⟨B,hB,rfl⟩ | h)
    · rw [Set.preimage_image_eq _ (show Function.Injective (@Option.some ℝ) from fun _ _ h => Option.some.inj h)]
      exact hB
    · have : A = {none} := h
      rw [this,show (@Option.some ℝ) ⁻¹' {none} = ∅ by ext; simp]
      exact MeasurableSet.empty
  have t : Measurable saleTime := measurable_const.mul Real.measurable_log
  exact Measurable.ite ((measurable_fst measurableSet_Iic).inter
    (measurable_snd measurableSet_Ici)) (b.comp (t.comp measurable_snd)) measurable_const
theorem mSample : Measurable sample :=
  measurable_fst.prod_mk (measurable_pi_lambda _ (fun _ => mClock))

local instance isProb : IsProbabilityMeasure law := by
  constructor
  rw [law,Measure.map_apply mSample MeasurableSet.univ]
  simp [pair]
theorem seed (B : Set ℝ) (h : MeasurableSet B) :
    law (Prod.fst ⁻¹' B) = seedLaw B := by
  rw [law,Measure.map_apply mSample (measurable_fst h)]
  rw [show sample ⁻¹' (Prod.fst ⁻¹' B) = (B ×ˢ Set.univ) by ext; simp [sample]]
  rw [pair,Measure.prod_prod,measure_univ,mul_one]
theorem seed_open (t : ℝ) (ht : t ≤ 1) :
    seedLaw (Iio t) = ENNReal.ofReal t := by
  rw [seedLaw,Measure.restrict_apply measurableSet_Iio]
  have e : Iio t ∩ Ico (0:ℝ) 1 = Ico 0 t := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le ht⟩⟩
  rw [e,Real.volume_Ico,sub_zero]
theorem seed_closed (t : ℝ) (ht : t ≤ 1) :
    seedLaw (Iic t) = ENNReal.ofReal t := by
  by_cases eq : t = 1
  · subst t
    rw [seedLaw,Measure.restrict_apply measurableSet_Iic,Set.inter_eq_right.mpr
      (show Ico (0:ℝ) 1 ⊆ Iic 1 from fun _ h => h.2.le),Real.volume_Ico,sub_zero]
  rw [seedLaw,Measure.restrict_apply measurableSet_Iic]
  have hlt := lt_of_le_of_ne ht eq
  have e : Iic t ∩ Ico (0:ℝ) 1 = Icc 0 t := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_lt hlt⟩⟩
  rw [e,Real.volume_Icc,sub_zero]
theorem uniform (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : (law {w | w.1 ≤ z}).toReal = z := by
  change (law (Prod.fst ⁻¹' Iic z)).toReal = z
  rw [seed _ measurableSet_Iic,seed_closed z hz.2,ENNReal.toReal_ofReal hz.1]

theorem supported :
    ∀ᵐ w ∂law,w.1 ∈ Icc 0 1 ∧ w.2 0 ∈ ({none} ∪ Option.some '' Ioc (0:ℝ) 1) := by
  have test : Measurable (fun w : Path par => w.2 0) :=
    (measurable_pi_apply _).comp measurable_snd
  apply (ae_map_iff mSample.aemeasurable ((measurable_fst measurableSet_Icc).inter
    (test (mNone.union (mSome measurableSet_Ioc))))).mpr
  have full : ∀ᵐ x ∂pair,x ∈ (Ico (0:ℝ) 1) ×ˢ (Ico (0:ℝ) 1) := by
    rw [ae_iff]
    change pair (Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)ᶜ = 0
    rw [measure_compl (measurableSet_Ico.prod measurableSet_Ico) (by unfold pair; exact measure_ne_top _ _)]
    rw [pair,measure_univ,Measure.prod_prod]
    simp [seedLaw,Real.volume_Ico]
  filter_upwards [full] with x hx
  refine ⟨⟨hx.1.1,hx.1.2.le⟩,?_⟩
  change clock x ∈ ({none} ∪ Option.some '' Ioc (0:ℝ) 1)
  unfold clock
  split
  · next h =>
    have hp : 0 < x.2 := lt_of_lt_of_le (Real.exp_pos _) h.2
    have l := (Real.le_log_iff_exp_le hp).mpr h.2
    have m := Real.log_neg hp hx.2.2
    right
    refine ⟨saleTime x.2,?_,rfl⟩
    unfold saleTime
    constructor <;> linarith
  · exact Or.inl rfl

theorem deadline (u z : ℝ) (hu : keep 1 ≤ u) :
    z < saleTime u ↔ u < keep z := by
  have hp : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  rw [saleTime,keep,← not_le (b:=u),← Real.le_log_iff_exp_le hp]
  constructor <;> intro h <;> linarith
theorem noSale (x : ℝ × ℝ) (z : ℝ) (hz : z ≤ 1) :
   (∀ t, clock x = some t → z < t) ↔
      (x.1 ∈ earlySeed ∧ x.2 < keep z) ∨ x.1 ∉ earlySeed := by
  unfold clock
  have k : keep 1 ≤ keep z := Real.exp_le_exp.mpr (by linarith)
  change _ ↔ (x.1 ≤ 1/2 ∧ _) ∨ ¬ x.1 ≤ 1/2
  split
  · next h =>
    have hx := h.1
    simp only [Option.some.injEq,forall_eq',deadline _ _ h.2,hx,true_and,not_true,or_false]
  · next h =>
    simp only [false_implies,implies_true,true_iff]
    by_cases hx : x.1 ≤ 1/2
    · exact Or.inl ⟨hx,lt_of_lt_of_le (lt_of_not_ge (fun b => h ⟨hx,b⟩)) k⟩
    · exact Or.inr hx

def no (z : ℝ) := {w : Path par | ∀ t, w.2 0 = some t → z < t}
theorem mNo (z : ℝ) : MeasurableSet (no z) := by
  have test : Measurable (fun w : Path par => w.2 0) :=
    (measurable_pi_apply _).comp measurable_snd
  have e : no z = ((fun w : Path par => w.2 0) ⁻¹' (Option.some '' Iic z))ᶜ := by
    ext w
    simp only [no,mem_setOf_eq,mem_compl_iff,mem_preimage,mem_image,mem_Iic,not_exists,not_and]
    constructor
    · intro h t ht e
      exact not_lt.mpr ht (h t e.symm)
    · intro h t e
      exact lt_of_not_ge (fun b => h t b e.symm)
  rw [e]
  exact (test (mSome measurableSet_Iic)).compl

/-- Survival on any measurable seed event, before integrating the hazard. -/
theorem mix (B : Set ℝ) (hb : MeasurableSet B) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    (law ((Prod.fst ⁻¹' B) ∩ no z)).toReal =
      (seedLaw (B ∩ earlySeed)).toReal * keep z +
      (seedLaw (B ∩ earlySeedᶜ)).toReal := by
  have low : MeasurableSet earlySeed := measurableSet_Iic
  have eq : sample ⁻¹' ((Prod.fst ⁻¹' B) ∩ no z) =
      (B ∩ earlySeed) ×ˢ Iio (keep z) ∪ (B ∩ earlySeedᶜ) ×ˢ Set.univ := by
    ext x
    change x.1 ∈ B ∧ (∀ t,clock x = some t → z < t) ↔ _
    rw [noSale _ _ hz.2]
    simp only [mem_union,mem_prod,mem_inter_iff,mem_compl_iff,mem_univ,mem_Iio]
    tauto
  have dis : Disjoint ((B ∩ earlySeed) ×ˢ Iio (keep z))
      ((B ∩ earlySeedᶜ) ×ˢ (Set.univ : Set ℝ)) :=
    Set.disjoint_left.mpr (fun _ a b => b.1.2 a.1.2)
  have hle : keep z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hz.1])
  rw [law,Measure.map_apply mSample ((measurable_fst hb).inter (mNo _)),eq,
    measure_union dis ((hb.inter low.compl).prod MeasurableSet.univ),pair,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,ENNReal.toReal_mul,seed_open _ hle,
    ENNReal.toReal_ofReal (show 0 ≤ keep z from (Real.exp_pos _).le)]

def survive (z : ℝ) (w : Path par) := if w.1 ≤ 1/2 then keep z else 1
theorem hazard (B : Set ℝ) (hb : MeasurableSet B) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    (law ((Prod.fst ⁻¹' B) ∩ no z)).toReal =
       ∫ w in Prod.fst ⁻¹' B, survive z w ∂law := by
  let C : Set (Path par) := Prod.fst ⁻¹' earlySeed
  have low : MeasurableSet earlySeed := measurableSet_Iic
  have mc : MeasurableSet C := measurable_fst low
  have e : survive z = (fun w => C.indicator (fun _ => keep z) w +
                Cᶜ.indicator (fun _ => (1:ℝ)) w) := by
    funext w
    have h : w ∈ C ↔ w.1 ≤ 1/2 := Iff.rfl
    simp [survive,Set.indicator,h]
    split <;> simp_all
  rw [mix B hb z hz,e,
    integral_add ((integrable_const _).indicator mc) ((integrable_const _).indicator mc.compl),
    setIntegral_indicator mc,setIntegral_indicator mc.compl,setIntegral_const,setIntegral_const]
  rw [show (Prod.fst ⁻¹' B) ∩ C = Prod.fst ⁻¹' (B ∩ earlySeed) from rfl,
    show (Prod.fst ⁻¹' B) ∩ Cᶜ = Prod.fst ⁻¹' (B ∩ earlySeedᶜ) from rfl,
    seed _ (hb.inter low),seed _ (hb.inter low.compl)]
  simp [smul_eq_mul]
theorem hazardAt (w : Path par) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    Real.exp (-(∫ t in Ioc 0 z,tariff.rate 0 (refhistory w 0) w.1 t
      ∂StieltjesFunction.id.measure)) = survive z w := by
  rw [tariff]
  simp only [setIntegral_const,StieltjesFunction.measure_Ioc,StieltjesFunction.id_apply,
    id_eq,sub_zero,ENNReal.toReal_ofReal hz.1,smul_eq_mul,survive,true_and]
  by_cases h : w.1 ≤ 1/2
  · simp only [if_pos h,keep];congr 2;ring
  · simp only [if_neg h,mul_zero,neg_zero,Real.exp_zero]

theorem good : refcontrols dX tariff := by
  intro k
  constructor
  · have e : MeasurableSet {z : (Fin k → ℝ) × ℝ × ℝ | k = 0 ∧ z.2.1 ≤ 1/2} :=
      (MeasurableSet.const _).inter ((measurable_fst.comp measurable_snd) measurableSet_Iic)
    exact Measurable.ite e measurable_const measurable_const
  · intro h _ _ seed _ t _
    rw [rateRange]
    change (if k=0 ∧ seed≤1/2 then (1:ℝ)/4 else 0) ∈ Icc 0 1 ∧
      (1 ≤ k → (if k=0 ∧ seed≤1/2 then (1:ℝ)/4 else 0) = 0)
    split_ifs with b
    · exact ⟨by norm_num,by omega⟩
    · exact ⟨⟨le_rfl,zero_le_one⟩,fun _=>rfl⟩
def collected := (Prod.fst ⁻¹' earlySeed : Set (Path par)) ∩ (no 1)ᶜ
theorem paid : MeasurableSet collected :=
  (measurable_fst measurableSet_Iic).inter (mNo _).compl
def proceeds (w : Path par) : ℝ :=
  ∑ i : Fin par.inventory, match w.2 i with
    | none => 0
    | some t => let l := run.policy.rate i.val (refhistory w i.val) w.1 t
                if l = 0 then 0 else dX.inverse l

theorem receipts : proceeds =ᵐ[law] collected.indicator (fun _ => (1:ℝ)) := by
  have cost : dX.inverse (1/4) = 1 := by
    have h : D 1 = 1/4 := by norm_num [D]
    rw [←h]
    exact invD zero_le_one
  filter_upwards [supported] with w hw
  have et : w ∈ collected ↔ (w.1 ≤ 1/2 ∧ w.2 0 ≠ none) := by
    change w.1 ∈ earlySeed ∧ ¬ (∀ t,w.2 0 = some t → 1<t) ↔ _
    rcases hw.2 with h | ⟨t,ht,h⟩
    · change w.2 0 = none at h
      simp [h]
    · simp only [←h,Option.some.injEq,forall_eq',not_lt,ht.2,true_and]
      simp [earlySeed]
  unfold proceeds
  rw [Fintype.sum_unique]
  change (match w.2 0 with
    | none => 0
    | some t => let l := run.policy.rate 0 (refhistory w 0) w.1 t
                if l = 0 then 0 else dX.inverse l) = _
  rw [Set.indicator]
  split <;> rename_i h
  · simp [h] at et
    simp [et]
  · by_cases hh : w.1 ≤ 1/2
    · have hx := et.mpr ⟨hh,by simp [h]⟩
      rw [if_pos hx]
      simp only [run,tariff,true_and,if_pos hh]
      rw [if_neg (by norm_num : (1/4:ℝ) ≠ 0),cost]
    · have hx : w ∉ collected := fun hw => hh (et.mp hw).1
      rw [if_neg hx]
      simp only [run,tariff,true_and,if_neg hh,if_true]

theorem revenue :
    (model par).value dX run = (1/2)*(1-keep 1) := by
  have low : MeasurableSet earlySeed := measurableSet_Iic
  have hU : seedLaw earlySeed = ENNReal.ofReal (1/2) := seed_closed _ (by norm_num)
  have lost := mix earlySeed low 1 ⟨zero_le_one,le_rfl⟩
  rw [inter_self,inter_compl_self,measure_empty,show ENNReal.toReal 0 = 0 from rfl,add_zero,hU,
    ENNReal.toReal_ofReal (by norm_num)] at lost
  let C : Set (Path par) := Prod.fst ⁻¹' earlySeed
  have dis : Disjoint (C ∩ no 1) collected := Set.disjoint_left.mpr fun _ a b => b.2 a.2
  have eq : C ∩ no 1 ∪ collected = C := by
    change C ∩ no 1 ∪ C ∩ (no 1)ᶜ = C
    ext w
    simp only [mem_union,mem_inter_iff,mem_compl_iff]
    tauto
  have prob := measure_union (μ:=law) dis paid
  rw [eq,seed _ low,hU] at prob
  have h := congrArg ENNReal.toReal prob
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_ofReal (by norm_num)] at h
  change (∫ w,proceeds w ∂law) = _
  rw [integral_congr_ae receipts,integral_indicator paid,setIntegral_const,smul_eq_mul,mul_one]
  change (1/2:ℝ) = (law ((Prod.fst ⁻¹' earlySeed) ∩ no 1)).toReal + (law collected).toReal at h
  linarith

theorem legal : (model par).feasible dX run := by
  refine ⟨good,⟨isProb,?_,uniform,?_⟩,?_⟩
  · filter_upwards [supported] with w hw
    refine ⟨hw.1,?_,?_⟩
    · intro i t h
      have hi : i=0 := Subsingleton.elim _ _
      subst i
      rcases hw.2 with e|⟨v,hv,e⟩
      · change w.2 0 = none at e
        rw [e] at h
        contradiction
      · rw [h] at e
        exact Option.some.inj e ▸ hv
    · intro i j t h _
      exact False.elim ((ne_of_lt h) (Subsingleton.elim _ _))
  · intro i H hH z hz
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    let B := (fun s : ℝ => ((fun _ : Fin 0 => (0:ℝ)),s)) ⁻¹' H
    have hb : MeasurableSet B := (measurable_const.prod_mk measurable_id) hH
    have h0 : 0 ≤ z := hz.1
    dsimp only
    have main (A : Set (Path par)) (f : Path par → ℝ) (e : A = Prod.fst ⁻¹' B)
        (h : ∀ w, f w = survive z w) :
        (law (A ∩ {w | ∀ t, w.2 0 = some t → z<t})).toReal = ∫ w in A, f w ∂law := by
      rw [e,funext h]
      exact hazard B hb z hz
    apply main
    · ext w
      have h : refhistory w (0:Fin par.inventory).val = (fun _ => 0) := funext fun j => Fin.elim0 j
      constructor
      · intro a
        have k := a.2.1
        rw [h] at k
        exact k
      · intro a
        refine ⟨fun j => Fin.elim0 j,?_,h0⟩
        rw [h]
        exact a
    · exact fun w => hazardAt w z hz
  · exact ((integrable_const (μ:=law) (1:ℝ)).indicator paid).congr receipts.symm

theorem positive : 0 < (model par).value dX run := by
  rw [revenue]
  have e : keep 1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact mul_pos (by norm_num) (sub_pos.mpr e)

def first (u : GPlan par) (t : ℝ) := fun s : ℝ => u.rate 0 (fun _=>0) s t
theorem deterministic (y : (submitted par).Raw dX) (hy : (submitted par).feasible dX y)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (s : ℝ) :
    first ((submitted par).observe dX y) t s = first ((submitted par).observe dX y) t 0 := by
  obtain ⟨u,V⟩ := y
  have a := ((premium regularX u _).mp ⟨V,hy,rfl⟩).1
  have ok : valid dX 0 (fun _ => 0) t :=
    ⟨Nat.zero_le _,⟨ht.1.le,ht.2⟩,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  exact (a.2 0 _ t ok).2.1 s

theorem distinct (y : (submitted par).Raw dX) (hy : (submitted par).feasible dX y)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    ¬ (first ((model par).observe dX run) t =ᵐ[seedLaw] first ((submitted par).observe dX y) t) := by
  intro e
  let v := first ((submitted par).observe dX y) t 0
  have flat : ∀ᵐ s ∂seedLaw, (if s ≤ 1/2 then (1:ℝ)/4 else 0) = v := by
    filter_upwards [e] with s hs
    rw [deterministic y hy t ht s] at hs
    change (if (0:ℕ) = 0 ∧ s ≤ 1/2 then (1:ℝ)/4 else 0) = v at hs
    simpa only [true_and] using hs
  have hm := seed_closed (1/2) (by norm_num)
  rw [ae_iff] at flat
  by_cases h : v = 0
  · have empty : seedLaw (Iic (1/2)) = 0 := by
      apply le_antisymm _ (zero_le _)
      apply le_trans (measure_mono ?_) flat.le
      intro s low hs
      rw [if_pos (show s ≤ 1/2 from low),h] at hs
      norm_num at hs
    rw [empty] at hm
    norm_num at hm
  · have empty : seedLaw (Iic (1/2))ᶜ = 0 := by
      apply le_antisymm _ (zero_le _)
      apply le_trans (measure_mono ?_) flat.le
      intro s high hs
      rw [if_neg (show ¬s ≤ 1/2 from high)] at hs
      exact h hs.symm
    have total : seedLaw (Iic (1/2)) = 1 :=
      (prob_compl_eq_zero_iff measurableSet_Iic).mp empty
    rw [total] at hm
    have b := congrArg ENNReal.toReal hm
    norm_num at b

/-- Every submitted policy disagrees with this profitable random policy
    on a set of positive seed probability at each positive decision time.
    This statement concerns attainable controls, not a gap between optima. -/
theorem checked :
    (model par).accepts dX ∧
    ∃ x, (model par).feasible dX x ∧ 0 < (model par).value dX x ∧
      ∀ y, (submitted par).feasible dX y → ∀ t ∈ Ioc (0:ℝ) 1,
        ¬ (first ((model par).observe dX x) t =ᵐ[seedLaw]
           first ((submitted par).observe dX y) t) :=
  ⟨regularX,run,legal,positive,distinct⟩

theorem mismatch : ¬ (∀ p, PlanGraph.Equivalent (model p) (submitted p)) := by
  intro h
  obtain ⟨a,x,hx,_,c⟩ := checked
  obtain ⟨y,hy,e,_⟩ := ((h par).2 dX a _ _).mp ⟨x,hx,rfl,rfl⟩
  exact c y hy 1 ⟨zero_lt_one,le_rfl⟩ (by rw [e])
end FirstSale31
end
#print axioms FirstSale31.checked
#print axioms FirstSale31.revenue
#print axioms FirstSale31.mismatch

