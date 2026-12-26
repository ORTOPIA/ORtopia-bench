-- counter
-- 零时间历史使原图分离。冻结提交与原式之间，正时间历史上的策略核双向转写，保留归一性、可测性及可行动作。未证明随机过程可构造、长期收益相同。
import Proof
noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

namespace Small
abbrev p : GParam := ⟨1⟩
abbrev Rec := ℝ × (I p × Bool) × Count p × Action p
abbrev Hist (n:ℕ) := (Fin n → Rec) × ℝ × (I p × Bool) × Count p
def d : Input p := ⟨fun _=>1,fun _=>1,fun _ _=>0⟩
def good {n:ℕ} (h:Hist n) := 0 < h.2.1 ∧ ∀ i, 0 < (h.1 i).1
def x (n:ℕ) (h:Hist n) (a:Action p) : ℝ := if good h then zeroMass p a else 0
def w : Path p := fun _=>((0,0,false),0)
lemma hf : (submitted p).feasible d x := by
  constructor
  · intro n h
    constructor
    · intro a
      by_cases g : good h
      · by_cases k : a=0
        · subst a
          simp [x,g,zeroMass,g.1,g.2,I,p,Fin.forall_fin_one]
        · simp [x,g,k,zeroMass]
      · simp [x,g]
    · intro a
      have g : good h := ⟨a.1,fun i=>(a.2 i).1⟩
      simp [x,g,zeroMass]
  · rintro n q ⟨⟨all,neg,un⟩,t,_,old⟩ a b
    letI : MeasurableSpace (Hist n) := {
      MeasurableSet' := q
      measurableSet_empty := by simpa using neg _ all
      measurableSet_compl := neg
      measurableSet_iUnion := by
        intro f hf
        change q (⋃ i, f i)
        rw [show (⋃ i, f i) = {z | ∃ i, z ∈ f i} by ext z; exact Set.mem_iUnion]
        exact un f hf }
    have curr : Measurable (fun h:Hist n=>h.2.1) := measurable_of_Iio t
    have prev (i : Fin n) : Measurable (fun h:Hist n=>(h.1 i).1) :=
      measurable_of_Iio (old i).1
    have g : MeasurableSet {h:Hist n | good h} := by
      have L := MeasurableSet.iInter (fun i=>measurableSet_lt (measurable_const (a:=(0:ℝ))) (prev i))
      rw [Set.iInter_setOf] at L
      exact (measurableSet_lt measurable_const curr).inter L
    have m : Measurable (fun h:Hist n=>x n h a) := Measurable.ite g measurable_const measurable_const
    exact m (measurableSet_Iio (a:=b))
end Small
open Small
theorem R14claim : ¬ (∀ p : GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro hall
  refine PlanGraph.candOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (hall p)
  · norm_num [model,d,p]
  · exact hf
  · rintro ⟨y,h,e,v⟩
    have H := (h.2.2.1 0 w).2.2
    change y.policy = (submitted p).observe d x at e
    rw [e] at H
    dsimp only [submitted] at H
    norm_num [x,good,w] at H
namespace Universal
abbrev H (p:GParam) (n:ℕ) :=
  (Fin n → ℝ × (I p × Bool) × Count p × Action p) × ℝ × (I p × Bool) × Count p
abbrev policy (p:GParam) := (n:ℕ) → H p n → Action p → ℝ
def first {p:GParam} (i:I p) : H p 0 :=
  ((fun z => Fin.elim0 z), 0,(i,false),0)
def live {p:GParam} {n:ℕ} (h : H p n) :=
  h.2.1 > 0 ∧ ∀ t,(h.1 t).1 > 0 ∧ ∀ i k, k < i → (h.1 t).2.2.2 i k = 0
def restore {p:GParam} (y:policy p) (n:ℕ) (h:H p n) :=
  if live h then y n h else zeroMass p
open private WholeReference.admissible WholeReference.consumed from WholeReference
lemma admiss {p:GParam} (a : Action p) (v:Count p)
    (zero : ∀ i k, k < i → a i k = 0)
    (le : ∀ i, (∑ k, (a i k + a k i)) ≤ v i) : WholeReference.admissible v a := by
  refine ⟨?_,zero⟩
  intro i
  apply le_trans _ (le i)
  have diag : 2*a i i = ∑ k : I p, if i=k then 2*a i i else 0 := by simp
  unfold WholeReference.consumed
  rw [diag,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rcases lt_trichotomy k i with u|u|u
  · simp [u,ne_of_gt u,not_lt_of_ge u.le]
  · subst k; simp [two_mul]
  · simp [u,ne_of_lt u,not_lt_of_ge u.le]
lemma packed {p:GParam} (D:Input p) (y:policy p) (hy:(submitted p).feasible D y) (n:ℕ) (h:H p n) :
    supported h.2.2.2 (restore y n h) ∧ (live h → restore y n h = y n h) := by
  by_cases l:live h
  · rw [restore,if_pos l]
    have m := (hy.1 n h).2 l
    refine ⟨⟨?_,?_,m⟩,fun _=>rfl⟩
    · intro a
      have q := (hy.1 n h).1 a
      refine ⟨q.1,fun k=>?_⟩
      have ok := not_not.mp (mt q.2 (ne_of_gt k))
      exact admiss a _ ok.2.1 ok.2.2
    · by_contra u
      have z := tsum_eq_zero_of_not_summable u
      exact one_ne_zero (m.symm.trans z)
  · rw [restore,if_neg l]
    exact ⟨zeroSupport _,fun g=>False.elim (l g)⟩
lemma disjoint {p:GParam} (D:Input p) (hd:(model p).accepts D)
    (u:Run p) (y:policy p) (hu:(model p).feasible D u) (hy:(submitted p).feasible D y) :
    (model p).observe D u ≠ (submitted p).observe D y := by
  let i : I p := ⟨0,hd.1⟩
  let g : Path p := fun _=>((0,i,false),0)
  intro e
  have a := (hu.2.2.1 0 g).2.2
  change u.policy=(submitted p).observe D y at e
  rw [e] at a
  dsimp only [submitted] at a
  have zero (t:H p 0) (z:t.2.1=0) (v:Action p) : y 0 t v = 0 :=
    ((hy.1 0 t).1 v).2 (fun b=> (lt_irrefl 0) (z ▸ b.1.1))
  apply zero_ne_one (α:=ℝ)
  refine Eq.trans ?_ a
  symm
  have hts (f:Action p→ℝ) (he:∀ v, f v=0) : (∑' v, f v)=0 :=
    (tsum_congr he).trans tsum_zero
  apply hts
  intro v
  apply zero
  rfl
end Universal
theorem R14separation (p:GParam) (D:Input p) (hd:(model p).accepts D)
    (u:Run p) (y:Universal.policy p) (hu:(model p).feasible D u) (hy:(submitted p).feasible D y) :
    (model p).observe D u ≠ (submitted p).observe D y :=
  Universal.disjoint D hd u y hu hy
#print axioms R14separation
#check R14separation
theorem R14physical (p:GParam) (D:Input p) (y:Universal.policy p) (hy:(submitted p).feasible D y) :
    ∀ n, ∀ h:Universal.H p n, supported h.2.2.2 (Universal.restore y n h) ∧
      (Universal.live h → Universal.restore y n h = y n h) := Universal.packed D y hy
theorem R14measure (p:GParam) (D:Input p) (y:Universal.policy p) (hy:(submitted p).feasible D y) :
    ∀ n a, Measurable (fun h:Universal.H p n => Universal.restore y n h a) := by
  intro n a
  have mh (i : Fin n) : Measurable (fun h:Universal.H p n => h.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have ml : MeasurableSet {h:Universal.H p n | Universal.live h} := by
    have hist (i:Fin n) : MeasurableSet {h:Universal.H p n |
        (h.1 i).1>0 ∧ ∀ r k,k<r → (h.1 i).2.2.2 r k=0} := by
      let A : Set (Action p) := {x | ∀ r k,k<r → x r k=0}
      exact (measurableSet_lt measurable_const (mh i).fst).inter
        ((mh i).snd.snd.snd ((Set.to_countable A).measurableSet))
    have q := MeasurableSet.iInter hist
    rw [Set.iInter_setOf] at q
    exact (measurableSet_lt measurable_const measurable_snd.fst).inter q
  have me : Measurable (fun h:Universal.H p n => y n h a) := by
    let Q := fun f : Universal.H p n → Prop => MeasurableSet {h | f h}
    apply measurable_of_Iio
    intro z
    apply hy.2 n Q _ a z
    refine ⟨⟨MeasurableSet.univ,fun f m=>MeasurableSet.compl m,?_⟩,?_,?_,?_⟩
    · intro f m
      have u := MeasurableSet.iUnion (fun k=>show MeasurableSet {h | f k h} from m k)
      simpa only [Q,Set.setOf_exists] using u
    · intro t; exact measurableSet_lt measurable_snd.fst measurable_const
    · intro z; exact measurable_snd.snd (measurableSet_singleton z)
    · intro i
      exact ⟨fun t=>measurableSet_lt (mh i).fst measurable_const,fun z=>(mh i).snd (measurableSet_singleton z)⟩
  simp only [Universal.restore,ite_apply]
  exact Measurable.ite ml me measurable_const
#print axioms R14measure
#check R14measure
namespace Universal
variable {p:GParam} {n:ℕ}
open private WholeReference.before WholeReference.consumed WholeReference.admissible from WholeReference
def pack (h:Current p n) : H p n :=
  (fun i=>(h.1.1 i,(h.1.2.1 i).1,h.1.2.2 i,(h.1.2.1 i).2),h.2)
def unpack (h:H p n) : Current p n :=
  ((fun i=>(h.1 i).1,fun i=>((h.1 i).2.1,(h.1 i).2.2.2),fun i=>(h.1 i).2.2.1),h.2)
lemma packMeas : Measurable (@pack p n) := by
  apply Measurable.prod_mk _ measurable_snd
  apply measurable_pi_iff.mpr
  intro i
  have m := (measurable_pi_apply i).comp (show Measurable (fun h:Current p n=> h.1.2.1) from measurable_fst.snd.fst)
  exact ((measurable_pi_apply i).comp measurable_fst.fst).prod_mk
    (m.fst.prod_mk (((measurable_pi_apply i).comp measurable_fst.snd.snd).prod_mk m.snd))
lemma unpackMeas : Measurable (@unpack p n) := by
  have m (i:Fin n) : Measurable (fun h:H p n=>(h.1 i)) := (measurable_pi_apply i).comp measurable_fst
  exact ((measurable_pi_iff.mpr fun i=>(m i).fst).prod_mk
    ((measurable_pi_iff.mpr fun i=>(m i).snd.fst.prod_mk (m i).snd.snd.snd).prod_mk
      (measurable_pi_iff.mpr fun i=>(m i).snd.snd.fst))).prod_mk measurable_snd
def convertPolicy (y:policy p) : Plan p :=
  ⟨fun n h e=>restore y n (pack (encode (h,e)))⟩
def valid (x:Plan p) :=
  (∀ n a, Measurable (fun h:View p n=>x.probability n h.1 h.2 a)) ∧
  ∀ n ω,supported (WholeReference.before ω n) (x.probability n (viewAt ω n).1 (viewAt ω n).2)
def agrees (x:Plan p) (y:policy p) :=
  ∀ n (h:View p n), live (pack (encode h)) → x.probability n h.1 h.2 = y n (pack (encode h))
theorem fromSubmitted (D:Input p) (y:policy p) (hy:(submitted p).feasible D y) :
    valid (convertPolicy y) ∧ agrees (convertPolicy y) y := by
  refine ⟨⟨fun n a=>(R14measure p D y hy n a).comp (packMeas.comp encode_meas),?_⟩,?_⟩
  · intro n o
    rw [← realCount]
    exact (R14physical p D y hy n (pack (encode (viewAt o n)))).1
  · intro n h
    exact (R14physical p D y hy n (pack (encode h))).2
def translated (r:Run p) : policy p :=
  fun n h a=>if live h then (expand r).policy n (unpack h) a else 0
lemma lowRows {a : Action p} {v:Count p} (h:WholeReference.admissible v a) :
    (∀ i k,k<i → a i k = 0) ∧ ∀ i,(∑ k, (a i k + a k i)) ≤ v i := by
  refine ⟨h.2,fun i=>le_trans ?_ (h.1 i)⟩
  have diag : 2*a i i = ∑ k : I p, if i=k then 2*a i i else 0 := by simp
  unfold WholeReference.consumed
  rw [diag,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rcases lt_trichotomy k i with u|u|u
  · simp [u,ne_of_gt u,not_lt_of_ge u.le,h.2 _ _ u]
  · subst k; simp [two_mul]
  · simp [u,ne_of_lt u,not_lt_of_ge u.le,h.2 _ _ u]
lemma legalMeas : MeasurableSet {h:H p n | live h} := by
  have mh (i : Fin n) : Measurable (fun h:H p n => h.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hist (i:Fin n) : MeasurableSet {h:H p n |
      (h.1 i).1>0 ∧ ∀ r k,k<r → (h.1 i).2.2.2 r k=0} := by
    let A : Set (Action p) := {x | ∀ r k,k<r → x r k=0}
    exact (measurableSet_lt measurable_const (mh i).fst).inter
      ((mh i).snd.snd.snd ((Set.to_countable A).measurableSet))
  have q := MeasurableSet.iInter hist
  rw [Set.iInter_setOf] at q
  exact (measurableSet_lt measurable_const measurable_snd.fst).inter q
theorem toSubmitted (D:Input p) (r:Run p) (h:(model p).feasible D r) :
    (submitted p).feasible D (translated r) ∧ agrees r.policy (translated r) := by
  have fr := forward D r h
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro n z
    have ok := fr.2.2.1 n (unpack z)
    by_cases l:live z
    · refine ⟨?_,?_⟩
      · intro a
        simp only [translated,l,if_true]
        refine ⟨(ok.1 a).1,?_⟩
        intro g
        by_contra ne
        have ap := (ok.1 a).2 (lt_of_le_of_ne (ok.1 a).1 (Ne.symm ne))
        exact g ⟨l,lowRows ap⟩
      · intro _
        simp only [translated,l,if_true]
        exact ok.2.2
    · exact ⟨fun a=>by simp [translated,l],fun z=>False.elim (l z)⟩
  · rintro n q ⟨⟨all,neg,un⟩,t,nd,old⟩ a b
    let sm := (inferInstance : MeasurableSpace (H p n))
    have mm : Measurable (fun z:H p n=>translated r n z a) :=
      Measurable.ite legalMeas ((fr.2.1 n a).comp unpackMeas) measurable_const
    letI sq : MeasurableSpace (H p n) := {
      MeasurableSet' := q
      measurableSet_empty := by simpa using neg _ all
      measurableSet_compl := neg
      measurableSet_iUnion := by
        intro f hf
        change q (⋃ i, f i)
        rw [show (⋃ i, f i) = {z | ∃ i, z ∈ f i} by ext z; exact Set.mem_iUnion]
        exact un f hf }
    have idm : @Measurable (H p n) (H p n) sq sm id := by
      have cur : Measurable (fun z:H p n=>z.2.1) := measurable_of_Iio t
      have rest : Measurable (fun z:H p n=>z.2.2) := measurable_to_countable fun z=>nd _
      apply Measurable.prod_mk _ (cur.prod_mk rest)
      apply measurable_pi_iff.mpr
      intro i
      have pt : Measurable (fun z:H p n=>(z.1 i).1) := measurable_of_Iio (old i).1
      have pv : Measurable (fun z:H p n=>(z.1 i).2) := measurable_to_countable fun z=>(old i).2 _
      exact pt.prod_mk pv
    exact (mm.comp idm) (measurableSet_Iio (a:=b))
  · intro n z l
    funext a
    dsimp only [translated]
    rw [if_pos l]
    exact congrFun (policyLeft r z).symm a
end Universal
theorem R14policy (p:GParam) (D:Input p) :
    (∀ y:Universal.policy p,(submitted p).feasible D y →
      ∃ x:Plan p,Universal.valid x ∧ Universal.agrees x y) ∧
    (∀ r:Run p,(model p).feasible D r →
      ∃ y:Universal.policy p,(submitted p).feasible D y ∧ Universal.agrees r.policy y) :=
  ⟨fun y h=>⟨_,Universal.fromSubmitted D y h⟩,fun r h=>⟨_,Universal.toSubmitted D r h⟩⟩
#print axioms R14policy
#check R14policy
end
#print axioms R14claim
#check R14claim

#print axioms R14physical
#check R14physical
