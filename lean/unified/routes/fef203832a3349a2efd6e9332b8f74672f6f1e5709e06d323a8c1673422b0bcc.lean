import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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
open WholeReference
open private WholeReference.cost WholeReference.bit WholeReference.between WholeReference.electrical WholeReference.nodal WholeReference.responseModes from WholeReference
open scoped BigOperators
variable {p : GParam}
def mask (d : GInput p) (x : GPlan p) : GPlan p :=
  {x with
    mode := fun g k i => if d.generatorOnline g (some k) then x.mode g k i else false
    flow := fun e k s q => if d.deviceOnline e k then x.flow e k s q else 0
    overload := fun e k => if d.deviceOnline e k then x.overload e k else 0
    overloadCost := fun e k => if d.deviceOnline e k then x.overloadCost e k else 0}
def documented (d : GInput p) (x : GPlan p) :=
  (∀ g, ¬d.generatorOnline g none = true → x.active g none = 0 ∧ x.reactive g none = 0) ∧
    ∀ k g,d.generatorOnline g (some k) = true →
      let i := d.generatorBus g
      let v := x.voltage i (some k)
      (WholeReference.bit (x.mode g k 1) = 1 → d.responseMinV i ≤ v) ∧
      (WholeReference.bit (x.mode g k 2) = 1 → v ≤ d.responseMaxV i)
theorem phase (b : Bool) (t v w : ℝ) :
    (if b then v/t else v)*w = v*w/(if b then t else 1) := by
  cases b <;> simp [div_eq_mul_inv] <;> ring
theorem coil (b : Bool) (t v g : ℝ) :
    g*((if b then v/t else v)*(if b then v/t else v)) = g*v^2/(if b then t else 1)^2 := by
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,div_eq_mul_inv,inv_one] <;> ring
theorem tri (f : Fin 3 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one,←add_assoc]
  rfl
theorem binary (f : Bool → ℝ) : (∑ i,f i) = f true + f false := by
  simp [Fintype.sum_bool,add_comm]
theorem either (f : Fin 3 → Bool)
    (h : WholeReference.bit (f 0) + WholeReference.bit (f 1) + WholeReference.bit (f 2) = 1) :
    WholeReference.bit (f 0) = 1 ∨ WholeReference.bit (f 1) = 1 ∨ WholeReference.bit (f 2) = 1 := by
  by_contra n
  push_neg at n
  have stop (b : Bool) (ne : WholeReference.bit b ≠ 1) : WholeReference.bit b = 0 := by
    cases b <;> norm_num [WholeReference.bit] at ne ⊢
  rw [stop _ n.1,stop _ n.2.1,stop _ n.2.2] at h
  norm_num at h
theorem block (v base q lo hi vl vu a b c mv mq : ℝ)
    (pick : a=1 ∨ b=1 ∨ c=1)
    (zero : |v-base| ≤ mv*(1-a)) (bh : |q-hi| ≤ mq*(1-b)) (vh : v ≤ base+mv*(1-b))
    (bl : |q-lo| ≤ mq*(1-c)) (lc : base-mv*(1-c) ≤ v)
    (hb : b=1 → q = hi ∧ vl ≤ v ∧ v ≤ base)
    (hc : c=1 → q = lo ∧ base ≤ v ∧ v ≤ vu) :
    ((v=base) ∨ (q=hi ∧ WholeReference.between vl v base) ∨ (q=lo ∧ WholeReference.between base v vu)) ∧
    WholeReference.between (-mv*(1-a)) (v-base) (mv*(1-a)) ∧
    WholeReference.between (hi-mq*(1-b)) q (hi+mq*(1-b)) ∧ v ≤ base+mv*(1-b) ∧
    WholeReference.between (lo-mq*(1-c)) q (lo+mq*(1-c)) ∧ base-mv*(1-c) ≤ v := by
  rw [abs_le] at zero bh bl
  refine ⟨?_,?_,?_,vh,?_,lc⟩
  · rcases pick with e|e|e
    · left
      simp [e] at zero
      linarith
    · exact .inr (.inl (hb e))
    · exact .inr (.inr (hc e))
  · rw [neg_mul]; exact zero
  · constructor <;> linarith
  · constructor <;> linarith

theorem normFlow (d : GInput p) (x : GPlan p) (i : I p) (k : State p) (q : Bool) :
    (∑ e, if d.deviceOnline e k then
       ((if d.fromBus e = i then x.flow e k false q else 0) +
       (if d.toBus e = i then x.flow e k true q else 0)) else 0) =
      (∑ e,if d.fromBus e = i then (mask d x).flow e k false q else 0) +
        ∑ e,if d.toBus e = i then (mask d x).flow e k true q else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases h : d.deviceOnline e k <;> simp [mask,h]

theorem normGen (d : GInput p) (x : GPlan p) (i : I p) (k : State p) (q : Bool) :
    (∑ g, if d.generatorOnline g k = true ∧ d.generatorBus g = i then
       (if q then x.reactive g k else x.active g k) else 0) =
      ∑ g,if d.generatorBus g = i ∧ d.generatorOnline g k = true then
       (if q then x.reactive g k else x.active g k) else 0 := by
  apply Finset.sum_congr rfl
  intro g _
  simp only [and_comm]

theorem exactGraph (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (submitted p).feasible d x ↔ (gold p).feasible d (mask d x) ∧ documented d (mask d x) := by
  dsimp only [gold,model,submitted,documented]
  have loV i k := max_eq_right (hd.2.2.2 i k).1
  simp only [coil]
  simp only [phase,loV,tri,binary,normFlow,normGen,ge_iff_le]
  constructor
  · rintro ⟨vol,angle,base,off,react,rsp,count,keep,hi,high,lo,low,realP,imagP,bus,cap,gen,dev,fee,pen⟩
    refine ⟨⟨?_,?_,?_⟩,fun g => off g none,?_⟩
    · intro e k
      split
      · next h =>
        have cap' (s : Bool) := cap e k s h
        have c := fee e k h
        have u := realP e k h
        have v := imagP e k h
        dsimp only [mask]
        simp only [h,if_true]
        refine ⟨u.1,by simpa only [pow_two] using u.2,v.1,by simpa only [pow_two] using v.2,(cap' true).1,c,?_⟩
        intro s
        cases s <;> simp only [pow_two,Bool.false_eq_true,if_false,if_true] <;>
          first | exact (cap' false).2 | exact (cap' true).2
      · next h => simp [mask,h]
    · intro k
      refine ⟨angle k,?_,?_⟩
      · have e := pen k
        simp only [binary] 
        exact e
      intro i
      refine ⟨vol k i,?_⟩
      intro q
      exact ⟨(bus i k q).1 true,(bus i k q).1 false,(bus i k q).2,dev i k q⟩
    · intro g
      obtain ⟨a,b,c,f⟩ := base g
      refine ⟨a,b,c,f,gen g,?_⟩
      intro k
      split
      · next e =>
        have h := count k g e
        dsimp only [mask]
        simp only [e,if_true]
        exact ⟨rsp k g e,react g (some k) e,h,block _ _ _ _ _ _ _ _ _ _ _ _
          (either (x.mode g k) h) (keep k g e) (high k g e).1 (high k g e).2
          (low k g e).1 (low k g e).2 (fun t => hi k g ⟨e,t⟩) (fun t => lo k g ⟨e,t⟩)⟩
      · next e =>
        exact ⟨(off g (some k) e).1,(off g (some k) e).2,fun i => by simp [mask,e]⟩
    · intro k g e
      simp only [mask,e,if_true]
      exact ⟨fun t => (hi k g ⟨e,t⟩).2.1,fun t => (lo k g ⟨e,t⟩).2.2⟩
  · rintro ⟨⟨elect,node,resp⟩,offline,docs⟩
    have buses k i q := ((node k).2.2 i).2 q
    have edges e k (h : d.deviceOnline e k = true) := (if_pos h).mp (elect e k)
    have live g k (h : d.generatorOnline g (some k) = true) := (if_pos h).mp ((resp g).2.2.2.2.2 k)
    have logic g k (h : d.generatorOnline g (some k) = true) := by
      have w := live g k h
      dsimp only [mask] at w
      simp only [h,if_true] at w
      exact w
    refine ⟨fun k i => ((node k).2.2 i).1,fun k => (node k).1,
      fun g => ⟨(resp g).1,(resp g).2.1,(resp g).2.2.1,(resp g).2.2.2.1⟩,?_,?_,
      fun k g h => (logic g k h).1,fun k g h => (logic g k h).2.2.1,?_,?_,?_,?_,?_,
      ?_,?_,?_,?_,fun g => (resp g).2.2.2.2.1,fun i k q => (buses k i q).2.2.2,?_,?_⟩
    · intro g k e
      cases k with
      | none => exact offline g e
      | some u =>
        have t := (if_neg e).mp ((resp g).2.2.2.2.2 u)
        exact ⟨t.1,t.2.1⟩
    · intro g k e
      cases k with
      | none =>
        have q := (resp g).2.1
        change x.reactive g none = x.setQ g at q
        rw [q]
        exact (resp g).2.2.2.1
      | some u => exact (logic g u e).2.1
    · intro k g e
      have z := (logic g k e).2.2.2.2.1
      rw [abs_le]
      simpa only [neg_mul,WholeReference.between,WholeReference.bit] using z
    · rintro k g ⟨e,b⟩
      have c := docs k g e
      simp only [mask,e,if_true] at c
      obtain ⟨q,v,_⟩ := (logic g k e).2.2.2.2.2
      simp only [WholeReference.bit,b,sub_self,mul_zero,sub_zero,add_zero,WholeReference.between] at q v
      exact ⟨le_antisymm q.2 q.1,c.1 b,v⟩
    · intro k g e
      obtain ⟨q,v,_⟩ := (logic g k e).2.2.2.2.2
      refine ⟨?_,v⟩
      rw [abs_le]
      unfold WholeReference.between at q
      unfold WholeReference.bit at q
      constructor <;> linarith only [q.1,q.2]
    · rintro k g ⟨e,b⟩
      have c := docs k g e
      simp only [mask,e,if_true] at c
      obtain ⟨q,v⟩ := (logic g k e).2.2.2.2.2.2.2
      simp only [WholeReference.bit,b,sub_self,mul_zero,sub_zero,add_zero,WholeReference.between] at q v
      exact ⟨le_antisymm q.2 q.1,v,c.2 b⟩
    · intro k g e
      obtain ⟨q,v⟩ := (logic g k e).2.2.2.2.2.2.2
      refine ⟨?_,v⟩
      rw [abs_le]
      unfold WholeReference.between at q
      unfold WholeReference.bit at q
      constructor <;> linarith only [q.1,q.2]
    · intro e k h
      have r := edges e k h
      simp only [mask,h,if_true] at r
      simpa only [pow_two] using And.intro r.1 r.2.1
    · intro e k h
      have r := edges e k h
      simp only [mask,h,if_true] at r
      simpa only [pow_two] using And.intro r.2.2.1 r.2.2.2.1
    · intro i k q
      exact ⟨fun b => by cases b;exact (buses k i q).2.1;exact (buses k i q).1,(buses k i q).2.2.1⟩
    · intro e k s h
      have r := edges e k h
      simp only [mask,h,if_true] at r
      refine ⟨r.2.2.2.2.1,?_⟩
      cases s <;> simpa only [pow_two,Bool.false_eq_true,if_false,if_true] using
        r.2.2.2.2.2.2 _
    · intro e k h
      have r := edges e k h
      simp only [mask,h,if_true] at r
      exact r.2.2.2.2.2.1
    · intro k
      have h := (node k).2.1
      simp only [binary] at h
      exact h

theorem legal (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) : mask d x = x := by
  have modeEq : (mask d x).mode = x.mode := by
    funext g k m
    simp only [mask]
    split
    · rfl
    · next e => exact (((if_neg e).mp ((h.2.2 g).2.2.2.2.2 k)).2.2 m).symm
  have edgeEq : (mask d x).flow = x.flow := by
    funext i k s q
    simp only [mask]
    split
    · rfl
    · next e => exact (((if_neg e).mp (h.1 i k)).1 s q).symm
  have oe : (mask d x).overload = x.overload := by
    funext i k
    simp only [mask]
    split
    · rfl
    · next e => exact (((if_neg e).mp (h.1 i k)).2.1).symm
  have ce : (mask d x).overloadCost = x.overloadCost := by
    funext i k
    simp only [mask]
    split
    · rfl
    · next e => exact (((if_neg e).mp (h.1 i k)).2.2).symm
  simp only [mask] at modeEq edgeEq oe ce ⊢
  rw [modeEq,edgeEq,oe,ce]

def statement (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with feasible := fun d x => (gold p).feasible d x ∧ documented d x}
def effective (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {submitted p with observe := mask}
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (statement p) (effective p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    refine ⟨x,(exactGraph d hd x).mpr ?_,legal d x h.1,rfl⟩
    rw [legal d x h.1]
    exact h
  · intro d hd x h
    exact ⟨mask d x,(exactGraph d hd x).mp h,rfl,rfl⟩
def nominal (d : GInput p) : Prop :=
  (∀ g,d.generatorOnline g none = true) ∧ ∀ i k,
    d.responseMinV i ≤ d.minV i (some k) ∧ d.maxV i (some k) ≤ d.responseMaxV i
def onGrid (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with accepts := fun d => (gold p).accepts d ∧ nominal d}
theorem rawGrid (p : GParam) : PlanGraph.Equivalent (onGrid p) (effective p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have doc : documented d x := by
      refine ⟨fun g n => (n (hd.2.1 g)).elim,?_⟩
      intro k g _
      have q := ((h.2.1 (some k)).2.2 (d.generatorBus g)).1
      have r := hd.2.2 (d.generatorBus g) k
      exact ⟨fun _ => r.1.trans q.1,fun _ => q.2.trans r.2⟩
    refine ⟨x,(exactGraph d hd.1 x).mpr ?_,legal d x h,rfl⟩
    rw [legal d x h]
    exact ⟨h,doc⟩
  · intro d hd x h
    exact ⟨mask d x,((exactGraph d hd.1 x).mp h).1,rfl,rfl⟩
end
#print axioms rawGrid
#print axioms exactGraph
#print axioms legal
#print axioms fullClaim



#check fullClaim

#check rawGrid
#check exactGraph
#check legal
#check fullClaim
