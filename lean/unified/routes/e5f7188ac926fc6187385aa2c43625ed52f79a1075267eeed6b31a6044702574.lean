-- The final specialization is in Upgrade.lean.
import Proof
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
open MeasureTheory Filter
open private WholeReference.clock WholeReference.riders WholeReference.timeOf WholeReference.abandonment
   WholeReference.settled WholeReference.observed WholeReference.evolves WholeReference.validRate
   WholeReference.validPrimitives WholeReference.family from WholeReference
variable {p : GParam}
local instance {α : Type} [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.generateFrom
    ({E | ∃ A : Set α, MeasurableSet A ∧ E = Option.some '' A} ∪ {{none}})
namespace Sep
def fresh (d:Input p) (j:J p) : Input p := {
  d with
  initial := fun _ _=>1
  patience := fun _ _ _ _=>0
  independentSeed := fun _=>0
  horizon := 1
  driverRate := fun _ _=>0
  exitRate := fun _ _=>0
  riderRate := fun k t=> if k=j ∧ 0 ≤ t ∧ t ≤ 1 then 1 else 0
  boundary := fun i=>i
  travel := fun _ _ _=>1
  weight := fun _ _=>0 }
lemma prim (d:Input p) (j:J p) (h : WholeReference.validPrimitives d) :
    WholeReference.validPrimitives (fresh d j) := by
  have old (s:Primitive p) : WholeReference.family (fresh d j) s ≤ WholeReference.family d s := by
    letI : MeasurableSpace p.Sample := WholeReference.family d s
    rcases s with (s|⟨k,n⟩|b)
    · exact le_rfl
    · exact (measurable_const (a:=(fun _ : ℕ => (0:ℝ)))).comap_le
    · cases b
      · exact (measurable_const (a:=(fun _ : I p => (1:ℕ)))).comap_le
      · exact (measurable_const (a:=(0:ℝ))).comap_le
  exact ⟨h.1,fun s=>(old s).trans (h.2.1 s),
    fun A f g=>h.2.2.1 A f (fun a ha=>old a _ (g a ha)),
    fun _ _ _ _ _=>rfl,h.2.2.2.2⟩
def rr (t : ℝ) : ℝ := if 0 ≤ t ∧ t ≤ 1 then 1 else 0
lemma clockR {t:ℝ} (a : 0 ≤ t) (b : t ≤ 1) : WholeReference.clock rr t = t := by
  have P : ∀ᵐ s ∂μtime.restrict (Set.Ioc (0:ℝ) t), rr s = (1:ℝ) := by
    filter_upwards [ae_restrict_mem (μ:=μtime) measurableSet_Ioc] with s hs
    exact if_pos ⟨hs.1.le,hs.2.trans b⟩
  unfold WholeReference.clock
  rw [integral_congr_ae P,setIntegral_const,StieltjesFunction.measure_Ioc]
  simp [StieltjesFunction.id,ENNReal.toReal_ofReal a]
lemma intUnit : (∫ t:ℝ, rr t) = 1 := by
  have e : rr = (Set.Icc (0:ℝ) 1).indicator (fun _=> (1:ℝ)) := by funext s; simp [rr,Set.indicator]
  rw [e,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_Icc]
  norm_num
lemma clean (d : Input p) (j:J p) (h:WholeReference.validPrimitives d) :
    (model p).accepts (fresh d j) := by
  refine ⟨by change (0:ℝ)<1; norm_num, by simp [fresh], ?_,fun t=>exists_nat_gt t,?_,?_,?_,?_,prim d j h⟩
  · exact fun _ _ e => Nat.cast_lt.mpr e
  · intro i
    simp [WholeReference.validRate,fresh]
  · intro k
    constructor
    · intro t _; dsimp only [fresh]; split <;> norm_num
    · have z : IntegrableOn (fun _=> (1:ℝ)) (Set.Ioc 0 1) μtime := by
        rw [integrableOn_const]
        simp [μtime,StieltjesFunction.measure_Ioc]
      by_cases g : k=j
      · apply z.congr
        filter_upwards [ae_restrict_mem (μ:=μtime) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
        simp [fresh,g,ht.1.le,ht.2]
      · simp [fresh,g]
  · simp [fresh]
  · simp [fresh]

lemma pair (d:Input p) (h:WholeReference.validPrimitives d) (j:J p) (a b:ℕ) :
    ∃ o,d.counts (.inr j) o (1/2) = a ∧ d.counts (.inr j) o 1 = a+b := by
  let ts := fun i: Fin 3 => (i.val:ℝ)/2
  let ct := fun i: Fin 2 => if i=0 then a else b
  have mono : Monotone ts := fun i k hik=>div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (show i.val ≤ k.val from hik)) (by norm_num)
  have H := h.2.2.2.2.2 (.inr j) 2 ts ct (by norm_num [ts]) mono
  have z : ∀ o,d.counts (.inr j) o 0 = 0 := fun o=>(h.2.2.2.2.1 (.inr j) o).1
  norm_num [ts,ct,Fin.forall_fin_succ,Fin.prod_univ_succ,Fin.ext_iff,z] at H
  by_contra! e
  have E : {o | d.counts (.inr j) o (1/2) = a ∧ d.counts (.inr j) o 1 =
        d.counts (.inr j) o (1/2) + b} = ∅ := by
    ext o
    simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
    exact fun g=> e o g.1 (g.1 ▸ g.2)
  rw [E,measure_empty,ENNReal.zero_toReal] at H
  exact (ne_of_gt (by positivity)) H.symm
def run (d : Input p) (i : I p) (j : J p) : Run p where
  policy := ⟨fun k n o => if k=j ∧ n=0 ∧ 0 < d.counts (.inr j) o (1/2) then some i else none⟩
  pool := fun _ _ _=>1
  matched := fun _ _ _ _=>0
  poolBefore := fun _ _ _=>1
  matchedBefore := fun _ _ _ _=>0
lemma indicators (d:Input p) (j:J p) : (fresh d j).riderRate j = rr := by
  ext t; simp [fresh,rr]
lemma rid (d:Input p) (j:J p) (o:p.Sample) {t:ℝ} (a:0≤t) (b:t≤1) :
    WholeReference.riders (fresh d j) j o t = d.counts (.inr j) o t := by
  unfold WholeReference.riders
  rw [indicators,clockR a b]
  rfl
lemma seen (d:Input p) (h:WholeReference.validPrimitives d) (i:I p) (j:J p) :
    @MeasurableSet _ (visible (fresh d j) (run d i j) j 0)
    {o | 0 < d.counts (.inr j) o (1/2)} := by
  letI : MeasurableSpace p.Sample := visible (fresh d j) (run d i j) j 0
  have hm : Measurable (WholeReference.observed (fresh d j) (run d i j) j 0) :=
    Measurable.of_comap_le le_rfl
  have u := (measurable_pi_apply j).comp ((measurable_pi_apply (1/2:ℝ)).comp hm.snd.fst)
  have q := u (show MeasurableSet {a : ℕ | 0 < a} from (Set.to_countable _).measurableSet)
  convert q using 1
  ext o
  have H : (fresh d j).horizon = 1 := rfl
  simp only [Set.mem_setOf_eq,Set.mem_preimage,Function.comp,WholeReference.observed,max_eq_right
    (by norm_num: (0:ℝ) ≤ 1/2)]
  split
  · next hp =>
    obtain ⟨ha,hb,hc⟩ := epochHit (fresh d j) (clean d j h) j 0 o hp
    rw [H] at hb
    rcases le_total (1/2:ℝ) (WholeReference.timeOf (fresh d j) j 0 o) with l|l
    · rw [min_eq_right l,rid d j o (by norm_num) (by norm_num)]
    rw [min_eq_left l]
    rw [rid d j o ha hb] at hc ⊢
    exact iff_of_true (hc.trans_le ((h.2.2.2.2.1 (.inr j) o).2.1 _ _ ha l)) hc
  · rw [H,min_eq_right (by norm_num: (1/2:ℝ)≤1),rid d j o (by norm_num) (by norm_num)]
lemma feasible (d:Input p) (h:WholeReference.validPrimitives d) (i:I p) (j:J p) :
    (model p).feasible (fresh d j) (run d i j) := by
  have s (x:ℕ) (t:ℝ) : WholeReference.settled (fun _ => x) t x := by
    exact ⟨fun _=>rfl,fun ht=>⟨0,le_rfl,ht,fun _ _ _=>rfl⟩⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro a o; simp [fresh,run]
  · intro a o t _ _
    refine ⟨s 1 t,?_⟩
    have z := fun a=>(h.2.2.2.2.1 a o).1
    simp [WholeReference.abandonment,run,fresh,WholeReference.clock,z]
  · intro a b o t _ _
    refine ⟨s 0 t,?_⟩
    norm_num [run,fresh]
  · intro k n
    refine ⟨?_,fun o=>⟨?_,fun _ _ g=>by cases g⟩⟩
    · by_cases a : k=j ∧ n=0
      · obtain ⟨rfl,rfl⟩ := a
        letI : MeasurableSpace p.Sample := visible (fresh d k) (run d i k) k 0
        simp only [run,true_and,eq_self_iff_true]
        exact Measurable.ite (seen d h i k) measurable_const measurable_const
      · have e : (run d i j).policy.recommendation k n = fun _=> none := by
          funext o; simp [run,← and_assoc,a]
        rw [e]; exact measurable_const
    · intro g
      simp only [run]
      split
      · next H =>
        obtain ⟨rfl,rfl,u⟩ := H
        have w := u.trans_le ((h.2.2.2.2.1 (.inr k) o).2.1 _ 1 (by norm_num) (by norm_num))
        change WholeReference.riders (fresh d k) k o 1 ≤ 0 at g
        rw [rid d k o (by norm_num) le_rfl] at g
        exact False.elim ((not_lt.mpr g) w)
      · rfl

def gap (d:Input p) (j:J p) (o:p.Sample) : ℝ :=
    (∫ t:ℝ, if t ≥ (0:ℝ) ∧ t ≤ t then (fresh d j).riderRate j t else 0)
lemma g1 (d:Input p) (j:J p) (o:p.Sample) : gap d j o = 1 := by
  unfold gap
  rw [indicators,← intUnit]
  apply integral_congr_ae
  refine Filter.eventually_of_forall fun t => ?_
  by_cases a : 0 ≤ t
  · simp [a]
  · simp [rr,a]
lemma riderDay (d:Input p) (j:J p) :
    (∫ t:ℝ, if t ≥ (0:ℝ) ∧ t ≤ (fresh d j).horizon then (fresh d j).riderRate j t else 0) = 1 := by
  rw [indicators]
  have e : (fun t:ℝ=>if t ≥ (0:ℝ) ∧ t ≤ (fresh d j).horizon then rr t else 0) = rr := by
    funext t; unfold rr; simp only [fresh,ge_iff_le]; split <;> simp_all
  exact (congrArg (fun f : ℝ → ℝ=>∫ t:ℝ, f t) e).trans intUnit
lemma stamp0 (d:Input p) (j:J p) (o:p.Sample) (h:d.counts (.inr j) o 1 = 1) :
    sSup (Set.range (fun t:ℝ => if ((t ≥ 0 ∧ t ≤ (fresh d j).horizon) ∧
      ¬((fresh d j).counts (.inr j) o (gap d j o) > 0)) then t else 0)) = 0 := by
  simp [g1,fresh,h]
lemma notboth (d:Input p) (h:WholeReference.validPrimitives d) (i:I p) (j:J p)
    (a b:p.Sample) (a1:d.counts (.inr j) a 1=1) (b1:d.counts (.inr j) b 1=1)
    (a0:d.counts (.inr j) a (1/2)=1) (b0:d.counts (.inr j) b (1/2)=0)
    (y:(submitted p).Raw (fresh d j)) (hy:(submitted p).feasible (fresh d j) y)
    (ey:y.1=(run d i j).policy) : False := by
  let Q := fun f : p.Sample → Prop => f a ↔ f b
  have s := hy.2.2.2.2.2.1 j 0 Q (some i)
  have za := stamp0 d j a a1
  have zb := stamp0 d j b b1
  unfold gap at za zb
  have v : ∃ f:p.Sample→Prop, Q f ∧ ∀ o,(fresh d j).counts (.inr j) o 1>0 →
      (f o ↔ y.1.recommendation j 0 o = some i) := by
    rw [← riderDay d j]
    apply s
    refine ⟨⟨Iff.rfl,fun _ g=>not_congr g,fun f u=>exists_congr u⟩,?_,?_,?_,?_,?_,?_⟩
    · intro t; simp only [Q,za,zb]
    · intro t; exact Iff.rfl
    · intro t k ht
      have z := fun o=>(h.2.2.2.2.1 (.inl (k,false)) o).1
      simp only [Q,za,zb]
      simp [fresh,z,not_lt_of_ge ht]
    · intro t k ht u
      simp only [Q,za,zb]
      by_cases n:k=j
      · subst k
        have r := g1 d j a
        unfold gap at r
        rw [r]
        simp [fresh,a1,b1]
      · have z := fun o=>(h.2.2.2.2.1 (.inr k) o).1
        simp [fresh,z,n]
    · intro t k l ht u
      simp only [Q,za,zb,not_lt_of_ge ht,if_false]
    · intro k n m u; simp [Q,fresh]
  obtain ⟨f,eq,he⟩ := v
  have va := he a (by simp [fresh,a1])
  have vb := he b (by simp [fresh,b1])
  have z := va.symm.trans (eq.trans vb)
  clear s hy za zb he va vb
  rw [ey] at z
  dsimp only [run] at z
  rw [a0,b0] at z
  simp at z

end Sep
theorem R14claim (d:Input p) (i:I p) (j:J p) (h:WholeReference.validPrimitives d) :
    ¬ PlanGraph.Equivalent (model p) (submitted p) := by
  obtain ⟨a,a0,a1⟩ := Sep.pair d h j 1 0
  obtain ⟨b,b0,b1⟩ := Sep.pair d h j 0 1
  refine PlanGraph.refOnly (a:=model p) (b:=submitted p) (Sep.fresh d j)
    (Sep.run d i j) (Sep.clean d j h) (Sep.feasible d h i j) ?_
  rintro ⟨y,hy,e,_⟩
  exact Sep.notboth d h i j a b a1 b1 a0 b0 y hy e

theorem R14separation (p:GParam) [Nonempty (I p)] [Nonempty (J p)] :
    PlanGraph.Equivalent (model p) (submitted p) ↔ ¬ ∃ d,(model p).accepts d := by
  constructor
  · rintro h ⟨d,hd⟩
    exact R14claim d (Classical.arbitrary (I p)) (Classical.arbitrary (J p))
      hd.2.2.2.2.2.2.2.2 h
  · exact fun n => ⟨rfl,fun d hd=>False.elim (n ⟨d,hd⟩)⟩
namespace Two
open Sep
lemma quarter (d:Input p) (h:WholeReference.validPrimitives d) (j:J p) (a b:ℕ) :
    ∃ o,d.counts (.inr j) o (1/4) = a ∧ d.counts (.inr j) o 1 = a+b := by
  let ts := fun i : Fin 3 => if i.val=0 then (0:ℝ) else if i.val=1 then (1/4:ℝ) else 1
  let ct := fun i: Fin 2 => if i=0 then a else b
  have mono : Monotone ts := by
    intro i k g
    have a : i.val ≤ k.val := g
    dsimp only [ts]
    split_ifs <;> first | norm_num; done | omega
  have H := h.2.2.2.2.2 (.inr j) 2 ts ct (by norm_num [ts]) mono
  have z : ∀ o,d.counts (.inr j) o 0 = 0 := fun o=>(h.2.2.2.2.1 (.inr j) o).1
  norm_num [ts,ct,Fin.forall_fin_succ,Fin.prod_univ_succ,Fin.ext_iff,z] at H
  by_contra! e
  have E : {o | d.counts (.inr j) o (1/4) = a ∧ d.counts (.inr j) o 1 =
        d.counts (.inr j) o (1/4) + b} = ∅ := by
    ext o
    simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
    exact fun g=> e o g.1 (g.1 ▸ g.2)
  rw [E,measure_empty,ENNReal.zero_toReal] at H
  exact (ne_of_gt (by positivity)) H.symm
lemma seenQ (d:Input p) (h:WholeReference.validPrimitives d) (j:J p) (u:Run p) :
    @MeasurableSet _ (visible (fresh d j) u j 0)
    {o | 0 < d.counts (.inr j) o (1/4)} := by
  letI : MeasurableSpace p.Sample := visible (fresh d j) u j 0
  have hm : Measurable (WholeReference.observed (fresh d j) u j 0) :=
    Measurable.of_comap_le le_rfl
  have u := (measurable_pi_apply j).comp ((measurable_pi_apply (1/4:ℝ)).comp hm.snd.fst)
  have q := u (show MeasurableSet {a : ℕ | 0 < a} from (Set.to_countable _).measurableSet)
  convert q using 1
  ext o
  have H : (fresh d j).horizon = 1 := rfl
  simp only [Set.mem_setOf_eq,Set.mem_preimage,Function.comp,WholeReference.observed,max_eq_right
    (by norm_num: (0:ℝ) ≤ 1/4)]
  split
  · next hp =>
    obtain ⟨ha,hb,hc⟩ := epochHit (fresh d j) (clean d j h) j 0 o hp
    rw [H] at hb
    rcases le_total (1/4:ℝ) (WholeReference.timeOf (fresh d j) j 0 o) with l|l
    · rw [min_eq_right l,rid d j o (by norm_num) (by norm_num)]
    rw [min_eq_left l]
    rw [rid d j o ha hb] at hc ⊢
    exact iff_of_true (hc.trans_le ((h.2.2.2.2.1 (.inr j) o).2.1 _ _ ha l)) hc
  · rw [H,min_eq_right (by norm_num: (1/4:ℝ)≤1),rid d j o (by norm_num) (by norm_num)]

def test (d:Input p) (j:J p) (i:I p) : Input p :=
  {fresh d j with
    boundary := fun n=>(n:ℝ)/2
    weight:=fun _ _=>1
    travel:=fun k _ m=>if (k=i ↔ m=0) then 0 else 1}
lemma accepted (d:Input p) (j:J p) (i:I p) (h:WholeReference.validPrimitives d) :
    (model p).accepts (test d j i) := by
  obtain ⟨a,b,c,e,f,g,h,u,v⟩ := clean d j h
  refine ⟨a,by simp [test],?_,?_,f,g,?_,u,v⟩
  · intro n m nm
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr nm) (by norm_num)
  · intro t
    obtain ⟨m,hm⟩ := exists_nat_gt (2*t)
    exact ⟨m,by dsimp [test];linarith⟩
  · intro k l m; simp [test]; split <;> norm_num
lemma sameChoice (d:Input p) (h:WholeReference.validPrimitives d) (i:I p) (j:J p)
    (a b:p.Sample) (a1:d.counts (.inr j) a 1=1) (b1:d.counts (.inr j) b 1=1)
    (y:(submitted p).Raw (test d j i)) (hy:(submitted p).feasible (test d j i) y)
    : y.1.recommendation j 0 a = some i ↔ y.1.recommendation j 0 b = some i := by
  let Q := fun f : p.Sample → Prop => f a ↔ f b
  have s := hy.2.2.2.2.2.1 j 0 Q (some i)
  have za := stamp0 d j a a1
  have zb := stamp0 d j b b1
  unfold gap at za zb
  have v : ∃ f:p.Sample→Prop, Q f ∧ ∀ o,(fresh d j).counts (.inr j) o 1>0 →
      (f o ↔ y.1.recommendation j 0 o = some i) := by
    rw [← riderDay d j]
    dsimp only [test] at s
    apply s
    refine ⟨⟨Iff.rfl,fun _ g=>not_congr g,fun f u=>exists_congr u⟩,?_,?_,?_,?_,?_,?_⟩
    · intro t; simp only [Q,za,zb]
    · intro t; exact Iff.rfl
    · intro t k ht
      have z := fun o=>(h.2.2.2.2.1 (.inl (k,false)) o).1
      simp only [Q,za,zb]
      simp [test,fresh,z,not_lt_of_ge ht]
    · intro t k ht u
      simp only [Q,za,zb]
      by_cases n:k=j
      · subst k
        have r := g1 d j a
        unfold gap at r
        rw [r]
        simp [test,fresh,a1,b1]
      · have z := fun o=>(h.2.2.2.2.1 (.inr k) o).1
        simp [test,fresh,z,n]
    · intro t k l ht u
      simp only [Q,za,zb,not_lt_of_ge ht,if_false]
    · intro k n m u; simp [Q,fresh]
  obtain ⟨f,eq,he⟩ := v
  have va := he a (by simp [test,fresh,a1])
  have vb := he b (by simp [test,fresh,b1])
  have z := va.symm.trans (eq.trans vb)
  exact z
def first (D:Input p) (j:J p) (o:p.Sample) := WholeReference.timeOf D j 0 o
def ok (D:Input p) (j:J p) (k:I p) (o:p.Sample) :=
  ∃ m,D.boundary m ≤ first D j o ∧ first D j o < D.boundary (m+1) ∧ D.travel k j m ≤ D.patience j 0 o m
def pick (D:Input p) (j:J p) (i l:I p) (o:p.Sample) : I p :=
  if 0<D.counts (.inr j) o (1/4) then i else l
def selected (D:Input p) (j:J p) (i l k:I p) (o:p.Sample) :=
  Present D j 0 o ∧ ok D j k o ∧ pick D j i l o=k
def plan (D:Input p) (j:J p) (i l:I p) : Run p where
  policy := ⟨fun _ n o=>if n=0 ∧ Present D j 0 o then some (pick D j i l o) else none⟩
  pool := fun k o t=>if selected D j i l k o ∧ first D j o ≤ t then 0 else 1
  matched := fun k _ o t=>if selected D j i l k o ∧ first D j o ≤ t then 1 else 0
  poolBefore := fun k o t=>if selected D j i l k o ∧ first D j o < t then 0 else 1
  matchedBefore := fun k _ o t=>if selected D j i l k o ∧ first D j o < t then 1 else 0
lemma positive (D:Input p) (hd:(model p).accepts D) (j:J p) (o:p.Sample) (hp:Present D j 0 o) :
    0 < first D j o := by
  obtain ⟨a,b,c⟩ := epochHit D hd j 0 o hp
  rcases a.eq_or_lt with e|g
  · rw [←e] at c
    have z := (hd.2.2.2.2.2.2.2.2.2.2.2.2.1 (.inr j) o).1
    simp [WholeReference.riders,WholeReference.clock,z] at c
  exact g
lemma past (q:Prop) (s t:ℝ) (u v:ℕ) (hs:q→0<s) :
    WholeReference.settled (fun r=>if q ∧ s≤r then u else v) t (if q ∧ s<t then u else v) := by
  by_cases g:q
  · constructor
    · intro e; simp [e,g,not_le_of_gt (hs g),not_lt_of_ge (hs g).le]
    · intro e
      by_cases l:s<t
      · exact ⟨s,(hs g).le,l,fun r a _=>by simp [g,l,a.le]⟩
      · exact ⟨0,le_rfl,e,fun r _ a=>by simp [g,l,not_le_of_gt (a.trans_le (le_of_not_gt l))]⟩
  simp [WholeReference.settled,g]
  exact fun e=>⟨0,le_rfl,e⟩
lemma active (d:Input p) (h:WholeReference.validPrimitives d) (j:J p) (i:I p)
    (o:p.Sample) (t:ℝ) (ht:0≤t) (hu:t≤1) :
    0 < WholeReference.riders (test d j i) j o t ↔ Present (test d j i) j 0 o ∧ first (test d j i) j o ≤ t := by
  let D := test d j i
  have hd := accepted d j i h
  constructor
  · intro g
    exact ⟨g.trans_le (beforeHorizon D hd j o hu),csInf_le (show BddBelow
      {s|0≤s ∧ 0<WholeReference.riders D j o s} from ⟨0,fun _ a=>a.1⟩) ⟨ht,g⟩⟩
  · rintro ⟨g,f⟩
    obtain ⟨a,b,c⟩ := epochHit D hd j 0 o g
    change 0<WholeReference.riders (fresh d j) j o (WholeReference.timeOf D j 0 o) at c
    change 0<WholeReference.riders (fresh d j) j o t
    rw [rid d j o a b] at c
    rw [rid d j o ht hu]
    exact c.trans_le ((h.2.2.2.2.1 (.inr j) o).2.1 _ _ a f)
variable [Subsingleton (J p)]
lemma feasible (d:Input p) (h:WholeReference.validPrimitives d) (j:J p) (i l:I p) :
    (model p).feasible (test d j i) (plan (test d j i) j i l) := by
  let D := test d j i
  let x := plan D j i l
  have hd := accepted d j i h
  have pos (o:p.Sample) (k:I p) : selected D j i l k o → 0 < first D j o :=
    fun g=>positive D hd j o g.1
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro k o
    have neg : ¬ (selected D j i l k o ∧ first D j o ≤ 0) := fun a=>(pos o k a.1).not_le a.2
    refine ⟨if_neg neg,?_⟩
    simp [test,fresh]
  · intro k o t ht hu
    refine ⟨past _ _ t 0 1 (pos o k),?_⟩
    letI : Unique (J p) := ⟨⟨j⟩,fun z=>Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    have z : ∀ k',D.counts k' o 0 = 0 := fun k'=>(h.2.2.2.2.1 k' o).1
    have E : WholeReference.abandonment D x k o t = 0 := by
      simp [WholeReference.abandonment,D,test,fresh,WholeReference.clock,show ∀ k',d.counts k' o 0 = 0 from z]
    have F : D.counts (.inl (k,false)) o (WholeReference.clock (D.driverRate k) t) = 0 := by
      simp [D,test,fresh,WholeReference.clock,show ∀ k',d.counts k' o 0 = 0 from z]
    change x.pool k o t + WholeReference.abandonment D x k o t + x.matched k default o t =
      D.initial o k + D.counts (.inl (k,false)) o (WholeReference.clock (D.driverRate k) t)
    rw [E,F]
    dsimp only [x,plan]
    split <;> rfl
  · intro k r o t ht hu
    have eq : r=j := Subsingleton.elim _ _
    subst r
    refine ⟨past _ _ t 1 0 (pos o k),?_⟩
    by_cases g:0<WholeReference.riders D j o t
    · have e := (active d h j i o t ht hu).mp g
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr g)]
      · simp only [plan,selected,ok,first,eq_self_iff_true,true_and,
          show Present (test d j i) j 0 o from e.1,show WholeReference.timeOf (test d j i) j 0 o ≤ t from e.2,
          and_true,ite_true,Option.some.injEq]
      · intro n m ne
        simp [plan,ne]
    · have eq : WholeReference.riders (test d j i) j o t = 0 := Nat.eq_zero_of_not_pos g
      have nc : ¬ (selected (test d j i) j i l k o ∧ first (test d j i) j o ≤ t) :=
        fun a=>g ((active d h j i o t ht hu).mpr ⟨a.1.1,a.2⟩)
      simp [plan,eq,nc]
  · intro r n
    have eq : r=j := Subsingleton.elim _ _
    subst r
    refine ⟨?_,fun o=>⟨?_,?_⟩⟩
    · letI : MeasurableSpace p.Sample := visible (test d j i) (plan (test d j i) j i l) j n
      by_cases z:n=0
      · subst n
        letI : MeasurableSpace p.Sample := visible (test d j i) (plan (test d j i) j i l) j 0
        have u := arrivalKnown (test d j i) (accepted d j i h) (plan (test d j i) j i l) j 0
        have g : MeasurableSet {o | 0 < (test d j i).counts (.inr j) o (1/4)} :=
          seenQ d h j (plan (test d j i) j i l)
        simp only [plan,eq_self_iff_true,true_and]
        apply Measurable.ite u _ measurable_const
        simp only [pick,apply_ite Option.some]
        exact Measurable.ite g measurable_const measurable_const
      · simp [plan,z]
    · intro b
      dsimp only [plan];split
      · next w => exact (not_lt.mpr (w.1 ▸ b) w.2).elim
      rfl
    · intro g k a m
      have nn : n=0 := by by_contra e; simp [plan,e] at m
      subst n
      simp [plan,first] at a
lemma dayC (d:Input p) (j:J p) (i:I p) (s:ℝ) (hs:0≤s) (hm:s≤1) :
    (∫ t:ℝ, if t ≥ (0:ℝ) ∧ t ≤ s then (test d j i).riderRate j t else 0) = s := by
  have e : (fun t:ℝ=>if t ≥ (0:ℝ) ∧ t ≤ s then (test d j i).riderRate j t else 0) =
      (Set.Icc (0:ℝ) s).indicator (fun _=> (1:ℝ)) := by
    funext t
    by_cases a:0≤t∧t≤s
    · simp [test,fresh,Set.indicator,a.1,a.2,a.2.trans hm]
    · simp [Set.indicator,ge_iff_le,a]
  rw [e,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_Icc]
  simp [ENNReal.toReal_ofReal hs]
lemma forced (d:Input p) (h:WholeReference.validPrimitives d) (j:J p) (i:I p)
    (y:(submitted p).Raw (test d j i)) (hy:(submitted p).feasible (test d j i) y)
    (o:p.Sample) (ho:d.counts (.inr j) o 1=1) (hv:1 ≤ (submitted p).value (test d j i) y o) :
    ∃ k:I p, y.1.recommendation j 0 o=some k ∧ (k=i ↔ first (test d j i) j o < 1/2) := by
  have hit : ∃ k:I p,y.2.2.2 k j o 1 ≠ 0 := by
    by_contra! empty
    have empty' (k:I p) (m:J p) : y.2.2.2 k m o (test d j i).horizon = 0 := by
      rw [Subsingleton.elim m j]
      exact empty k
    dsimp only [submitted] at hv
    norm_num [empty'] at hv
  obtain ⟨k,hk⟩ := hit
  have eq := hy.2.1 k j o 1 ⟨by norm_num,le_rfl⟩
  rw [dayC d j i 1 (by norm_num) le_rfl,
    show (test d j i).counts (.inr j) o 1 = 1 from ho,Fin.sum_univ_succ,Fin.sum_univ_zero] at eq
  simp only [add_zero,Fin.val_zero] at eq
  split at eq
  · next e =>
    obtain ⟨f,t,m,⟨⟨ht,hu⟩,z,c⟩,a,b,r⟩ := e
    refine ⟨k,f,?_⟩
    rw [dayC d j i t ht hu] at z
    have tm : first (test d j i) j o = t := by
      have z1 : 0 < WholeReference.riders (test d j i) j o t := by
        change 0 < WholeReference.riders (fresh d j) j o t
        rw [rid d j o ht hu]; exact z
      obtain ⟨hp,lt⟩ := (active d h j i o t ht hu).mp z1
      apply le_antisymm lt
      by_contra! g
      obtain ⟨s,u,v⟩ := epochHit _ (accepted d j i h) j 0 o hp
      have neg := c _ ⟨s,g⟩
      rw [dayC d j i _ s u] at neg
      change 0<WholeReference.riders (fresh d j) j o _ at v
      rw [rid d j o s u] at v
      exact neg v
    have f : k=i ↔ m=0 := by
      by_contra c
      norm_num [test,fresh,c] at r
    rw [tm,f]
    constructor
    · rintro rfl; norm_num [test] at b; exact b
    · intro g
      by_contra nm
      have u : (1:ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr nm)
      change (m:ℝ)/2 ≤ t at a
      linarith
  · exact False.elim (hk (Nat.cast_eq_zero.mp eq))
lemma reward_one (d:Input p) (h:WholeReference.validPrimitives d) (j:J p) (i l:I p) (o:p.Sample)
    (ho:d.counts (.inr j) o 1=1)
    (eq:pick (test d j i) j i l o=i ↔ first (test d j i) j o < 1/2) :
    1 ≤ (model p).value (test d j i) (plan (test d j i) j i l) o := by
  let D := test d j i
  let k := pick D j i l o
  have hd := accepted d j i h
  have event : Present D j 0 o := by
    change 0 < WholeReference.riders (fresh d j) j o 1
    rw [rid d j o (by norm_num) le_rfl,ho]
    exact Nat.zero_lt_succ _
  obtain ⟨a,b,_⟩ := epochHit D hd j 0 o event
  have allow : ok D j k o := by
    let t := first D j o
    let m := period D t
    have tm := (activeCell D hd t a m).mpr rfl
    have f : k=i ↔ m=0 := by
      apply eq.trans
      have e : D.boundary 0 ≤ t := by rw [hd.2.1]; exact a
      have h0 : D.boundary (0+1) = 1/2 := by norm_num [D,test]
      have z := (activeCell D hd t a 0).trans (eq_comm)
      rw [and_iff_right e,h0] at z
      exact z
    refine ⟨m,tm.1,tm.2,?_⟩
    change (if (k=i ↔ m=0) then (0:ℝ) else 1) ≤ 0
    simp [f]
  have sel : selected D j i l k o := ⟨event,allow,rfl⟩
  letI : Unique (J p) := ⟨⟨j⟩,fun z=>Subsingleton.elim _ _⟩
  dsimp only [model]
  simp only [Fintype.sum_unique]
  have de : ((test d j i).weight k default) *
    ((plan D j i l).matched k default o D.horizon :ℝ) = 1 := by
      change (1:ℝ) * ((if selected D j i l k o ∧ first D j o ≤ D.horizon then 1 else 0:ℕ):ℝ) = 1
      simp [sel,show first D j o ≤ D.horizon from b]
  exact le_trans de.ge (Finset.single_le_sum (fun n _=>mul_nonneg (show 0 ≤ (test d j i).weight n default from zero_le_one)
    (Nat.cast_nonneg ((plan D j i l).matched n default o D.horizon))) (Finset.mem_univ k))
end Two
open Two
theorem R14physical [Subsingleton (J p)] (d:Input p) (h:WholeReference.validPrimitives d)
    (i l:I p) (ne:i≠l) (j:J p) :
    ∃ D:Input p, (model p).accepts D ∧ ∃ a b:p.Sample,
      (∃ x,(model p).feasible D x ∧ 1 ≤ (model p).value D x a ∧ 1 ≤ (model p).value D x b) ∧
      ¬∃ y,(submitted p).feasible D y ∧ 1 ≤ (submitted p).value D y a ∧ 1 ≤ (submitted p).value D y b := by
  obtain ⟨a,aq,a1⟩ := Two.quarter d h j 1 0
  obtain ⟨b,bh,b1⟩ := Sep.pair d h j 0 1
  let D := Two.test d j i
  have ca : 0<WholeReference.riders D j a (1/4) := by
    change 0<WholeReference.riders (Sep.fresh d j) j a (1/4)
    rw [Sep.rid d j a (by norm_num) (by norm_num),aq]
    exact Nat.zero_lt_succ _
  have cb : WholeReference.riders D j b (1/2)=0 := by
    change WholeReference.riders (Sep.fresh d j) j b (1/2)=0
    rw [Sep.rid d j b (by norm_num) (by norm_num),bh]
  have ea : first D j a < 1/2 :=
    ((Two.active d h j i a (1/4) (by norm_num) (by norm_num)).mp ca).2.trans_lt (by norm_num)
  have pb : Present D j 0 b := by
    change 0<WholeReference.riders (Sep.fresh d j) j b 1
    rw [Sep.rid d j b (by norm_num) le_rfl,b1]
    decide
  have eb : ¬first D j b < 1/2 := fun e=> by
    have n : 0<WholeReference.riders D j b (1/2) :=
      (Two.active d h j i b (1/2) (by norm_num) (by norm_num)).mpr ⟨pb,e.le⟩
    rw [cb] at n
    exact Nat.lt_irrefl 0 n
  refine ⟨D,Two.accepted d j i h,a,b,⟨_,Two.feasible d h j i l,?_,?_⟩,?_⟩
  · apply Two.reward_one d h j i l a a1
    exact iff_of_true (if_pos (show 0<D.counts (.inr j) a (1/4) by change 0<d.counts (.inr j) a (1/4); rw [aq]; decide)) ea
  · apply Two.reward_one d h j i l b b1
    have z : ¬ 0<D.counts (.inr j) b (1/4) := by
      have g := (h.2.2.2.2.1 (.inr j) b).2.1 (1/4) (1/2) (by norm_num) (by norm_num)
      rw [bh] at g; exact not_lt.mpr g
    exact iff_of_false (by change ¬ Two.pick D j i l b=i; unfold Two.pick; rw [if_neg z]; exact ne.symm) eb
  · rintro ⟨y,hy,va,vb⟩
    obtain ⟨k,q,r⟩ := Two.forced d h j i y hy a a1 va
    obtain ⟨k',q',r'⟩ := Two.forced d h j i y hy b b1 vb
    rw [r.mpr ea] at q
    have e := (Two.sameChoice d h i j a b a1 b1 y hy).mp q
    exact eb (r'.mp (Option.some.inj (q'.symm.trans e)))

theorem R14vector [Subsingleton (J p)] (d:Input p) (h:WholeReference.validPrimitives d)
    (i l:I p) (ne:i≠l) (j:J p) :
    ∃ D:Input p, (model p).accepts D ∧ ∃ v:Value p,
      (∃ x,(model p).feasible D x ∧ ∀ o, v o ≤ (model p).value D x o) ∧
      ¬∃ y,(submitted p).feasible D y ∧ ∀ o, v o ≤ (submitted p).value D y o := by
  obtain ⟨D,hd,a,b,⟨x,hx,ha,hb⟩,no⟩ := R14physical d h i l ne j
  refine ⟨D,hd,(model p).value D x,⟨x,hx,fun _=>le_rfl⟩,?_⟩
  rintro ⟨y,hy,e⟩
  exact no ⟨y,hy,ha.trans (e a),hb.trans (e b)⟩
#print axioms R14vector
#check R14vector
end
#print axioms R14claim
#check R14claim

#print axioms R14separation
#check R14separation

#print axioms R14physical
#check R14physical

noncomputable section
open Classical WholeReference
open scoped BigOperators
open MeasureTheory Filter
set_option linter.unusedVariables false
open private WholeReference.validPrimitives WholeReference.family from WholeReference
namespace PPS
open Set MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {L : Type} [Fintype L] {K : Type}
abbrev product (L : Type) [Fintype L] (μ : Measure Ω) : Measure (L → Ω) :=
  Measure.pi (fun _ : L => μ)
lemma proj (μ : Measure Ω) [IsProbabilityMeasure μ] (s : L) (E : Set Ω) :
    product L μ {w | w s ∈ E} = μ E := by
  let box : L → Set Ω := fun i => if i = s then E else univ
  have he : {w : L → Ω | w s ∈ E} = univ.pi box := by
    ext w
    constructor
    · intro h i _
      by_cases q : i = s
      · subst i; simpa [box] using h
      · simp [box,q]
    · intro h
      simpa [box] using h s (mem_univ _)
  rw [he,product,Measure.pi_pi,Finset.prod_eq_single s]
  · simp [box]
  · intro i _ hi; simp [box,hi]
  · simp
lemma many (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Finset (Sum L K))
    (f : Sum L K → Set (L → Ω))
    (left : ∀ i, Sum.inl i ∈ A → ∃ E : Set Ω, f (.inl i) = {w | w i ∈ E})
    (right : ∀ j, Sum.inr j ∈ A → f (.inr j) = ∅ ∨ f (.inr j) = univ) :
    product L μ {w | ∀ s ∈ A, w ∈ f s} = ∏ s ∈ A, product L μ (f s) := by
  by_cases bad : ∃ j, Sum.inr j ∈ A ∧ f (.inr j) = ∅
  · obtain ⟨j,hj,he⟩ := bad
    have e : {w | ∀ s ∈ A, w ∈ f s} = ∅ := by
      apply Set.eq_empty_of_forall_not_mem
      intro w hw
      simpa [he] using hw (.inr j) hj
    rw [e, measure_empty, Finset.prod_eq_zero hj]
    rw [he,measure_empty]
  have ok (j : K) (h : Sum.inr j ∈ A) : f (.inr j) = univ :=
    (right j h).resolve_left (fun e => bad ⟨j,h,e⟩)
  let F : Sum L K → Set (L → Ω) := fun s => if s ∈ A then f s else univ
  have each (i : L) : ∃ E : Set Ω, F (.inl i) = {w | w i ∈ E} := by
    by_cases q : Sum.inl i ∈ A
    · simpa [F,q] using left i q
    · exact ⟨univ,by simp [F,q]⟩
  choose b hb using each
  have e : {w | ∀ s ∈ A, w ∈ f s} = univ.pi b := by
    ext w
    constructor
    · intro h i _
      change w ∈ {w | w i ∈ b i}
      rw [←hb]
      by_cases q : Sum.inl i ∈ A
      · simpa [F,q] using h (.inl i) q
      · simp [F,q]
    · rintro h (i|j) hq
      · have v : w ∈ {w : L → Ω | w i ∈ b i} := h i (mem_univ _)
        rw [←hb] at v
        simpa [F,hq] using v
      · rw [ok j hq]; trivial
  rw [e,product,Measure.pi_pi]
  let B : Finset (Sum L K) := Finset.univ.image Sum.inl
  let g : Sum L K → ENNReal := fun s => product L μ (F s)
  calc
    _ = ∏ s ∈ B, g s := by
      dsimp only [B]
      rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)]
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [g]
      rw [hb,proj]
    _ = ∏ s ∈ B ∪ A, g s := by
      apply Finset.prod_subset (Finset.subset_union_left _ _)
      rintro (i|j) _ h
      · exact False.elim (h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
      · by_cases q : Sum.inr j ∈ A
        · simp [g,F,q,ok j q]
        · simp [g,F,q]
    _ = ∏ s ∈ A, g s := by
      symm
      apply Finset.prod_subset (Finset.subset_union_right _ _)
      intro i _ hi; simp [g,F,hi]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi; simp [g,F,hi,product]
def regular (N : ℝ → ℕ) : Prop :=
  N 0 = 0 ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → N a ≤ N b) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ h : ℝ, 0 < h ∧ ∀ u, t ≤ u → u < t+h → N u = N t) ∧
    ∀ m : ℕ, ∃ t : ℝ, 0 ≤ t ∧ N t = m
def increments (μ : Measure Ω) (N : Ω → ℝ → ℕ) : Prop :=
  ∀ (n : ℕ) (t : Fin (n+1) → ℝ) (c : Fin n → ℕ), 0 ≤ t 0 → Monotone t →
    (μ {ω | ∀ k : Fin n, N ω (t k.succ) = N ω (t k.castSucc)+c k}).toReal =
    ∏ k : Fin n, (Real.exp (-(t k.succ-t k.castSucc))*(t k.succ-t k.castSucc)^(c k)/(Nat.factorial (c k) : ℝ))
abbrev Idx := Sum (Fin 2 × Bool) (Fin 1)
abbrev cfg (Ω : Type) [MeasurableSpace Ω] : GParam :=
  ⟨2,1,Idx → Ω,inferInstance⟩
def proto (μ : Measure Ω) (N : Ω → ℝ → ℕ) : Input (cfg Ω) :=
  ⟨product Idx μ, fun s w => N (w s), fun _ _ => 1, fun _ _ _ _ => 0, fun _ => 0,
    1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun n => n, fun _ _ _ => 1, fun _ _ => 0⟩
lemma valid (μ : Measure Ω) [IsProbabilityMeasure μ] (N : Ω → ℝ → ℕ)
    (hm : Measurable N) (hr : ∀ w, regular (N w)) (hi : increments μ N) :
    WholeReference.validPrimitives (proto μ N) := by
  refine ⟨?_,?_,?_,fun _ _ _ _ _ => rfl,fun s w => hr (w s),?_⟩
  · change IsProbabilityMeasure (product Idx μ); infer_instance
  · rintro (s | ⟨j,k⟩ | b)
    · exact (hm.comp (show Measurable (fun w : Idx → Ω => w s) from measurable_pi_apply s)).comap_le
    · exact (measurable_const (a:=fun _ : ℕ => (0:ℝ))).comap_le
    · cases b
      · exact (measurable_const (a:=fun _ : Fin 2 => (1:ℕ))).comap_le
      · exact (measurable_const (a:=(0:ℝ))).comap_le
  · intro A f hf
    refine many μ A f ?_ ?_
    · intro s hs
      obtain ⟨E,_,rfl'⟩ := hf (.inl s) hs
      exact ⟨N ⁻¹' E,rfl'.symm⟩
    · rintro (⟨j,k⟩|b) hs
      · obtain ⟨E,_,e⟩ := hf (.inr (.inl (j,k))) hs
        rw [← e]; simp [proto,Set.preimage_const]; tauto
      · cases b
        · obtain ⟨E,_,e⟩ := hf (.inr (.inr false)) hs
          rw [← e]; simp [proto,Set.preimage_const]; tauto
        · obtain ⟨E,_,e⟩ := hf (.inr (.inr true)) hs
          rw [← e]; simp [proto,Set.preimage_const]; tauto
  · intro s n t c ht mt
    let Z := {w | ∀ k : Fin n, N w (t k.succ) = N w (t k.castSucc)+c k}
    exact congrArg ENNReal.toReal (proj μ (L:=Idx) s Z) |>.trans (hi n t c ht mt)
theorem transport (μ : Measure Ω) [IsProbabilityMeasure μ] (N : Ω → ℝ → ℕ)
    (hm : Measurable N) (hr : ∀ w, regular (N w)) (hi : increments μ N) :
    ¬∀ p,PlanGraph.Equivalent (model p) (submitted p) := by
  intro h
  exact R14claim (p:=cfg Ω) _ (show Fin 2 from 0) (show Fin 1 from 0) (valid μ N hm hr hi) (h (cfg Ω))
theorem transport_vector (μ : Measure Ω) [IsProbabilityMeasure μ] (N : Ω → ℝ → ℕ)
    (hm : Measurable N) (hr : ∀ w, regular (N w)) (hi : increments μ N) :
    ∃ (p : GParam) (D : Input p), (model p).accepts D ∧ ∃ v:Value p,
      (∃ x,(model p).feasible D x ∧ ∀ o, v o ≤ (model p).value D x o) ∧
      ¬∃ y,(submitted p).feasible D y ∧ ∀ o, v o ≤ (submitted p).value D y o := by
  letI : Subsingleton (J (cfg Ω)) := inferInstanceAs (Subsingleton (Fin 1))
  exact ⟨cfg Ω,R14vector (p:=cfg Ω) _ (valid μ N hm hr hi) (show Fin 2 from 0) (show Fin 2 from 1)
    (show (0:Fin 2) ≠ 1 by decide) (show Fin 1 from 0)⟩
end PPS
#check PPS.transport
#print axioms PPS.transport
#check PPS.transport_vector
#print axioms PPS.transport_vector

open MeasureTheory Set Filter WholeReference
open scoped ENNReal Topology BigOperators
namespace H19
abbrev C := AddCircle (1:ℝ)
abbrev T := ℕ → C
local instance msT : MeasurableSpace T := borel T
local instance brT : BorelSpace T := ⟨rfl⟩

def full (G : Type) [TopologicalSpace G] [CompactSpace G] [Nonempty G] :
    TopologicalSpace.PositiveCompacts G :=
  ⟨⟨univ,isCompact_univ⟩,by change (interior (univ : Set G)).Nonempty; simp⟩
def base : Measure T := Measure.addHaarMeasure (full T)
instance baseInv : base.IsAddLeftInvariant := by unfold base; infer_instance
instance baseProb : IsProbabilityMeasure base := ⟨Measure.addHaarMeasure_self (K₀ := full T)⟩
theorem proj (i : ℕ) : Measurable (fun v : T => v i) :=
  (continuous_apply i).measurable
def Away (i : ℕ) (P : Set T) : Prop :=
  ∀ (v w : T), (∀ j, j ≠ i → v j = w j) → (v ∈ P ↔ w ∈ P)
theorem one (i : ℕ) (P : Set T) (E : Set C) (ha : Away i P)
    (he : MeasurableSet E) :
    base (P ∩ {v | v i ∈ E}) = base P * volume E := by
  let ν := (base.restrict P).map (fun v : T => v i)
  have ev (A : Set C) (h : MeasurableSet A) : ν A = base (P ∩ {v | v i ∈ A}) := by
    dsimp only [ν]
    rw [Measure.map_apply (proj i) h,Measure.restrict_apply ((proj i) h),inter_comm]
    rfl
  haveI inv : ν.IsAddLeftInvariant := by
    constructor
    intro c
    apply Measure.ext
    intro A hA
    have mh : Measurable (fun x : C => c + x) := measurable_const.add measurable_id
    rw [Measure.map_apply mh hA, ev _ (mh hA), ev _ hA]
    let w : T := fun j => if j=i then c else 0
    rw [← measure_preimage_add base w (P ∩ {v : T | v i ∈ A})]
    congr 1
    ext v
    change (v ∈ P ∧ c + v i ∈ A) ↔ (w+v ∈ P ∧ (w+v) i ∈ A)
    have hw : w i = c := by simp [w]
    rw [Pi.add_apply, hw, ha v (w+v) (by intro j hj; simp [w,hj])]
  have fullMass : ν (full C) = base P := by
    change ν univ = _
    rw [ev _ MeasurableSet.univ]
    simp
  have norm : (volume : Measure C) (full C) = 1 := by
    change (volume : Measure C) univ = _
    simp [C,AddCircle.measure_univ]
  have hvol := Measure.addHaarMeasure_unique (volume : Measure C) (full C)
  rw [norm,one_smul] at hvol
  have hnu := Measure.addHaarMeasure_unique ν (full C)
  rw [fullMass,← hvol] at hnu
  rw [← ev E he, hnu]
  rfl
end H19
open MeasureTheory Set Filter WholeReference
open scoped ENNReal Topology BigOperators
namespace H19
attribute [local instance] msT brT

def u (v : C) : ℝ := ((AddCircle.measurableEquivIoc 1 0) v).1
def wait (v : C) : ℝ := -Real.log (u v)
def cdf (b : ℝ) : ℝ := max 0 (min b 1)
theorem u_mem (v : C) : u v ∈ Ioc (0:ℝ) 1 := by
  simpa [u] using ((AddCircle.measurableEquivIoc 1 0) v).2
theorem u_mk {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (0 + 1)) : u (QuotientAddGroup.mk t) = t :=
  congrArg Subtype.val ((AddCircle.measurableEquivIoc 1 0).apply_symm_apply ⟨t,ht⟩)
theorem um : Measurable u :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
theorem wm : Measurable wait := um.log.neg
def waitCDF (r a : ℝ) : ℝ := if a < 0 then 0 else 1 - Real.exp (-r * a)
theorem expo (a : ℝ) : volume {v : C | wait v ≤ a} = ENNReal.ofReal (waitCDF 1 a) := by
  have h : MeasurableSet {v : C | wait v ≤ a} := measurableSet_le wm measurable_const
  rw [← (AddCircle.measurePreserving_mk 1 0).measure_preimage h,
    Measure.restrict_apply ((AddCircle.measurePreserving_mk 1 0).measurable h)]
  have e : (QuotientAddGroup.mk ⁻¹' {v : C | wait v ≤ a}) ∩ Ioc (0:ℝ) (0+1) =
      Icc (Real.exp (-a)) 1 := by
    ext t
    change (-Real.log (u (QuotientAddGroup.mk t)) ≤ a ∧ t ∈ Ioc (0:ℝ) (0+1)) ↔
       Real.exp (-a) ≤ t ∧ t ≤ 1
    rw [neg_le, Real.le_log_iff_exp_le (u_mem _).1]
    constructor
    · rintro ⟨ht,hc⟩
      exact ⟨by rwa [u_mk hc] at ht,by simpa using hc.2⟩
    · rintro ⟨h₁,h₂⟩
      have hc : t ∈ Ioc (0:ℝ) (0+1) := ⟨lt_of_lt_of_le (Real.exp_pos _) h₁,by simpa⟩
      exact ⟨by rwa [u_mk hc],hc⟩
  rw [e,Real.volume_Icc]
  unfold waitCDF
  rw [neg_mul,one_mul]
  split
  · rename_i ha
    rw [ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr
      (Real.one_le_exp (neg_nonneg.mpr ha.le)))]
  · rfl
end H19
open scoped ENNReal Topology BigOperators
open Set Filter
namespace H19
attribute [local instance] msT brT
def delay (v : T) (n : ℕ) := wait (v n)
def good (v : T) : Prop :=
  (∀ n, 0 < delay v n) ∧ ∀ k : ℕ, ∃ n, (k : ℝ) < delay v n
lemma md (n:ℕ) : Measurable (fun v => delay v n) := wm.comp (proj n)
lemma mg : MeasurableSet {v | good v} := by
  simp only [good,setOf_and,setOf_forall,setOf_exists]
  exact (MeasurableSet.iInter (fun n => measurableSet_lt measurable_const (md n))).inter
    (MeasurableSet.iInter (fun k => MeasurableSet.iUnion (fun n =>
      measurableSet_lt measurable_const (md n))))
def box (S : Finset ℕ) (x : ℕ → ℝ) := {v : T | ∀ n ∈ S, delay v n ≤ x n}
lemma law (S : Finset ℕ) (x : ℕ → ℝ) :
    base (box S x) = ∏ n ∈ S, ENNReal.ofReal (waitCDF 1 (x n)) := by
  induction S using Finset.induction_on with
  | empty => simp [box]
  | @insert n S hn ih =>
    let E := {c : C | wait c ≤ x n}
    have hE : MeasurableSet E := measurableSet_le wm measurable_const
    have ha : Away n (box S x) := by
      intro v w e
      change (∀ i ∈ S, wait (v i) ≤ x i) ↔ (∀ i ∈ S, wait (w i) ≤ x i)
      refine forall_congr' (fun i => forall_congr' (fun hi => ?_))
      rw [e i (by intro q; exact hn (q ▸ hi))]
    have eq : box (insert n S) x = box S x ∩ {v | v n ∈ E} := by
      ext v; simp [box,E,delay,and_comm]
    rw [eq,one _ _ E ha hE,ih,Finset.prod_insert hn,mul_comm]
    exact congrArg (· * _) (expo (x n))
lemma positive : ∀ᵐ v ∂base, ∀ n, 0 < delay v n := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have h : base (box {n} (fun _ => 0)) = 0 := by
    rw [law]; norm_num [waitCDF]
  simpa [box,not_lt] using h
lemma ag : ∀ᵐ v ∂base, good v := by
  have a : ∀ᵐ v ∂base, ∀ k : ℕ, ∃ n, (k:ℝ) < delay v n := by
    rw [ae_all_iff]
    intro k
    let r := ENNReal.ofReal (waitCDF 1 k)
    have hr : r < 1 := by
      apply ENNReal.ofReal_lt_one.mpr
      simp only [waitCDF,if_neg (not_lt.mpr (show 0 ≤ (k:ℝ) from Nat.cast_nonneg k)),neg_mul,one_mul]
      exact sub_lt_self _ (Real.exp_pos _)
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
    refine eventually_of_forall (fun n => ?_)
    have sub : {v | ¬∃ i, (k:ℝ) < delay v i} ⊆ box (Finset.range n) (fun _ => k) :=
      fun _ hw i _ => not_lt.mp (fun h => hw ⟨i,h⟩)
    apply le_trans (measure_mono sub)
    rw [law,Finset.prod_const,Finset.card_range]
  filter_upwards [positive,a] with v h g
  exact ⟨h,g⟩

def epoch (v : T) (n : ℕ) : ℝ :=
  if good v then ∑ i ∈ Finset.range n, delay v i else n
lemma me (n:ℕ) : Measurable (fun v => epoch v n) := by
  exact Measurable.ite mg (Finset.measurable_sum _ (fun i _ => md i)) measurable_const
@[simp] lemma zero (v:T) : epoch v 0 = 0 := by simp [epoch]
lemma strict (v:T) : StrictMono (epoch v) := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases h : good v
  · simp only [epoch,if_pos h,Finset.sum_range_succ,lt_add_iff_pos_right]
    exact h.1 n
  · simp [epoch,h]
lemma hit (v:T) (t:ℝ) : ∃ n, t < epoch v (n+1) := by
  obtain ⟨k,hk⟩ := exists_nat_gt t
  by_cases h : good v
  · obtain ⟨n,hn⟩ := h.2 k
    refine ⟨n,(hk.trans hn).trans_le ?_⟩
    simp only [epoch,if_pos h,Finset.sum_range_succ,le_add_iff_nonneg_left]
    exact Finset.sum_nonneg (fun i _ => (h.1 i).le)
  · exact ⟨k,by simp only [epoch,if_neg h,Nat.cast_add,Nat.cast_one]; linarith⟩
def N (v : T) (t : ℝ) : ℕ := Nat.find (hit v t)
lemma lt_next (v : T) (t : ℝ) : t < epoch v (N v t + 1) := Nat.find_spec (hit v t)
lemma attained (v : T) {t : ℝ} (ht : 0 ≤ t) : epoch v (N v t) ≤ t := by
  cases h : N v t with
  | zero => simpa using ht
  | succ n =>
    have hn : n < Nat.find (hit v t) := by change n < N v t; omega
    exact not_lt.mp (Nat.find_min (hit v t) hn)
lemma iff_q (v : T) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    N v t = n ↔ epoch v n ≤ t ∧ t < epoch v (n+1) := by
  constructor
  · rintro rfl; exact ⟨attained v ht,lt_next v t⟩
  · rintro ⟨a,b⟩
    exact le_antisymm (Nat.find_min' (hit v t) b)
      (Nat.le_of_lt_succ ((strict v).lt_iff_lt.mp (a.trans_lt (lt_next v t))))
lemma mN : Measurable N := by
  apply measurable_pi_lambda
  intro t
  exact measurable_find (fun v => hit v t) (fun k => measurableSet_lt measurable_const (me (k+1)))
lemma path_ok (v : T) : PPS.regular (N v) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (iff_q v le_rfl 0).mpr ⟨by simp,by simpa using strict v (show 0 < (1:ℕ) by decide)⟩
  · intro a b ha hab
    exact Nat.le_of_lt_succ ((strict v).lt_iff_lt.mp (((attained v ha).trans hab).trans_lt (lt_next v b)))
  · intro t ht
    refine ⟨epoch v (N v t+1)-t,sub_pos.mpr (lt_next v t),?_⟩
    intro u hu hu'
    exact (iff_q v (ht.trans hu) _).mpr ⟨(attained v ht).trans hu,by linarith⟩
  · intro n
    have hz : 0 ≤ epoch v n := by simpa using (strict v).monotone (Nat.zero_le n)
    exact ⟨_,hz,(iff_q v hz n).mpr ⟨le_rfl,strict v (Nat.lt_succ_self _)⟩⟩
end H19

namespace H19 
attribute [local instance] msT brT
theorem graph_if (hi : PPS.increments base N) :
    ¬∀ p,PlanGraph.Equivalent (model p) (submitted p) :=
  PPS.transport base N mN path_ok hi
theorem vector_if (hi : PPS.increments base N) :
    ∃ (p : GParam) (D : Input p), (model p).accepts D ∧ ∃ v:Value p,
      (∃ x,(model p).feasible D x ∧ ∀ o, v o ≤ (model p).value D x o) ∧
      ¬∃ y,(submitted p).feasible D y ∧ ∀ o, v o ≤ (submitted p).value D y o :=
  PPS.transport_vector base N mN path_ok hi
end H19
#print axioms H19.law
#check H19.law
#print axioms H19.ag
#check H19.ag
#print axioms H19.mN
#check H19.mN
#print axioms H19.path_ok
#check H19.path_ok
#print axioms H19.graph_if
#check H19.graph_if
#print axioms H19.vector_if
#check H19.vector_if
