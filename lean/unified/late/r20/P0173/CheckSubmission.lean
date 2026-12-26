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
open scoped BigOperators
variable {p : GParam}
set_option maxHeartbeats 9000000

theorem bb (z : Bool) : (if z then (1:ℝ) else 0) = bit z := rfl
theorem nn (z : Bool) : 0 ≤ bit z := by cases z <;> norm_num [bit]
theorem groupIf {n : Nat} (C : Prop) [Decidable C] (f : Fin n → ℝ) :
    (∑ i, if C then f i else 0) = if C then ∑ i,f i else 0 := by
  by_cases g : C <;> simp [g]
theorem gate {n : Nat} (C : Prop) [Decidable C] (z : Fin n → Bool) (b : Bool) :
    (∑ i,bit (z i)) ≤ (if C then bit b else 0) ↔
    (∑ i,bit (z i)) ≤ bit b ∧ (∀ i,z i = true → C) := by
  by_cases g : C
  · simp [g]
  simp only [g,if_false]
  constructor
  · intro h
    refine ⟨h.trans (nn b),fun i e => ?_⟩
    have a := (Finset.single_le_sum (fun j _ => nn (z j)) (Finset.mem_univ i)).trans h
    norm_num [e,bit] at a
  · rintro ⟨_,h⟩
    have a i := Bool.eq_false_iff.mpr (h i)
    simp [a,bit]
theorem off {C : Prop} [Decidable C] {z : Bool} {a w : ℝ}
    (nnv : 0 ≤ a) (hi : a ≤ w*bit z) (h : z = true → C) :
    (if C then a else 0) = a := by
  by_cases e : C
  · simp [e]
  have g := Bool.eq_false_iff.mpr (mt h e)
  simp [bit,g] at hi
  exact (if_neg e).trans (le_antisymm nnv hi)
theorem plugs {n : Nat} (z : Fin n → Nat) {N : Nat} {b : Bool}
    (h : (∑ k,(z k:ℝ)) ≤ N*bit b) (k) : z k ≤ N := by
  have nnz j (_ : j ∈ (Finset.univ : Finset (Fin n))) : 0 ≤ (z j : ℝ) := Nat.cast_nonneg _
  have a := (Finset.single_le_sum nnz (Finset.mem_univ k)).trans h
  have g : bit b ≤ 1 := by cases b <;> norm_num [bit]
  exact Nat.cast_le.mp (a.trans ((mul_le_mul_of_nonneg_left g (Nat.cast_nonneg N)).trans_eq (mul_one _)))
theorem before (x : GPlan p) (s : Site p) (w : Fin 3) (t : Time p) :
    (if t.val = 0 then x.storage s / 2 else ∑ u : Time p,
      if u.val+1=t.val then (x.energy s w u).stored else 0) =
    (if t.val = 0 then x.storage s / 2 else
      (x.energy s w ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩).stored) := by
  by_cases h : t.val = 0
  · simp [h]
  simp only [h,if_false]
  let i : Time p := ⟨t.val-1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  have e (u : Time p) : u.val+1=t.val ↔ u=i := by
    rw [Fin.ext_iff]
    dsimp only [i]
    omega
  simp [e,i]
theorem update (a b c e : ℝ) : a + b/60 - c/(60*e) = a+(b-c/e)/60 := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
theorem active (a b c d : ℝ) : a+b-c-d = -d+a+b-c := by ring
theorem reactive (a b : ℝ) : a - 33/100*b = -(33/100)*b + a := by ring

theorem cost (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold,model,submitted]
  simp only [bb,Finset.sum_add_distrib,← Finset.mul_sum,add_assoc]
  rw [Finset.sum_comm (f := fun s w => ∑ t,d.tariff s t*(x.energy s w t).buy)]

theorem same (d : GInput p) (x : GPlan p) :
    (submitted p).feasible d x ↔ (gold p).feasible d x := by
  dsimp only [submitted]
  simp only [bb, groupIf, gate, min_comm _ d.busPower,le_min_iff,
    mul_comm d.battery, mul_comm (d.chargerPower _), before, update,active _ _ _ (d.background _ _),reactive,Nat.cast_le]
  constructor
  · rintro ⟨cov,bnd,first,last,build,⟨counts,lim⟩,arc,pow,uses,rate,ceil,trans,plug,
       cur,sim,finish,solar,react,gen,load,ends,bal,range,chg,dis,grid⟩
    have w i j t := off (pow i j t).1 (pow i j t).2 (fun e => (arc i j t e).2.2)
    have u i k t := off (cur i k t).1 (cur i k t).2 ((plug i t).2 k)
    have app (i : Trip p) (t : Time p) :
        (if d.endTrip i + d.depotTravel i ≤ t.val then ∑ k,x.depotPower i k t else 0) =
        ∑ k,x.depotPower i k t := by
      rw [← groupIf]
      exact Finset.sum_congr rfl (fun k _ => u i k t)
    refine ⟨⟨?_,?_,fun i t => ⟨(plug i t).1,fun k =>
      ⟨(cur i k t).1,(cur i k t).2,(plug i t).2 k⟩⟩⟩,
      ⟨fun k => ⟨counts k,sim k⟩,lim,fun n => ⟨plugs (x.plugs n) (build n).1,
        (build n).1,(build n).2,fun t => ⟨uses n t,rate n t⟩⟩⟩,
      fun s => ⟨(solar s).1.1,(solar s).1.2,(solar s).2.1,(solar s).2.2,react s⟩,?_⟩
    · intro i
      refine ⟨(cov i).1,(cov i).2.1,(bnd i).1.1,(bnd i).1.2,(bnd i).2.1,(bnd i).2.2,
         first i,fun e => ⟨last i e,?_⟩⟩
      rw [Finset.sum_comm]
      simpa only [app] using finish i e
    · intro i j
      refine ⟨fun e => ⟨((cov i).2.2 j e).1,((cov i).2.2 j e).2,?_⟩,fun a b => ?_,
        fun t => ⟨(pow i j t).1,(pow i j t).2,fun g => ⟨(arc i j t g).1,
          (arc i j t g).2.1,(arc i j t g).2.2.2⟩⟩⟩
      · simpa only [w] using trans i j e
      · simpa only [w] using ceil i j ⟨a,b⟩
    · intro s w t
      refine ⟨(load w s t).2.1,(load w s t).2.2,(gen w s t).1,(chg w s t).1,(dis w s t).1,
        (gen w s t).2.2,(load w s t).1,bal w s t,(range w s t).1,(range w s t).2,
        (chg w s t).2.1,(dis w s t).2.1,(chg w s t).2.2,(dis w s t).2.2,
        fun g => ends w s t (congrArg Fin.val g), fun g => ?_⟩
      obtain ⟨⟨a,b⟩,c,e⟩ := grid w s t g
      exact ⟨c,e,a,b⟩
  · rintro ⟨⟨cover,arc,plug⟩,⟨fac,lim,st⟩,cap,en⟩
    have arcOK i j t (g : x.connected i j t = true) :=
      let a := ((arc i j).2.2 t).2.2 g
      let b := (arc i j).1 a.1
      And.intro a.1 (And.intro a.2.1 (And.intro (And.intro b.1 b.2.1) a.2.2))
    have w i j t := off ((arc i j).2.2 t).1 ((arc i j).2.2 t).2.1 (fun g => (arcOK i j t g).2.2)
    have app (i : Trip p) (t : Time p) :
        (if d.endTrip i + d.depotTravel i ≤ t.val then ∑ k,x.depotPower i k t else 0) =
        ∑ k,x.depotPower i k t := by
      rw [← groupIf]
      exact Finset.sum_congr rfl (fun k _ => off ((plug i t).2 k).1
        ((plug i t).2 k).2.1 ((plug i t).2 k).2.2)
    refine ⟨fun i => ⟨(cover i).1,(cover i).2.1,fun j e =>
        ⟨((arc i j).1 e).1,((arc i j).1 e).2.1⟩⟩,?_,?_,?_,
      fun n => ⟨(st n).2.1,(st n).2.2.1⟩,⟨fun k => (fac k).1,lim⟩,arcOK,
      fun i j t => ⟨((arc i j).2.2 t).1,((arc i j).2.2 t).2.1⟩,
      fun n t => ((st n).2.2.2 t).1,fun n t => ((st n).2.2.2 t).2,?_,?_,
      fun i t => ⟨(plug i t).1,fun k => ((plug i t).2 k).2.2⟩,
      fun i k t => ⟨((plug i t).2 k).1,((plug i t).2 k).2.1⟩,fun k => (fac k).2,?_,
      fun s => ⟨⟨(cap s).1,(cap s).2.1⟩,⟨(cap s).2.2.1,(cap s).2.2.2.1⟩⟩,
      fun s => (cap s).2.2.2.2,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i
      obtain ⟨_,_,a,b,c,e,_⟩ := cover i
      exact ⟨⟨a,b⟩,⟨c,e⟩⟩
    · exact fun i => (cover i).2.2.2.2.2.2.1
    · exact fun i h => ((cover i).2.2.2.2.2.2.2 h).1
    · rintro i j ⟨e,h⟩
      simp only [w]
      exact (arc i j).2.1 e h
    · intro i j h
      simp only [w]
      exact ((arc i j).1 h).2.2
    · intro i h
      simp only [app]
      rw [Finset.sum_comm]
      exact ((cover i).2.2.2.2.2.2.2 h).2
    all_goals
      intro w s t
      obtain ⟨a,b,c,e,f,g,r,h,i,j,k,l,m,n,u,v⟩ := en s w t
    · exact ⟨c,add_nonneg c e,g⟩
    · exact ⟨r,a,b⟩
    · exact fun g => u (Fin.ext g)
    · exact h
    · exact ⟨i,j⟩
    · exact ⟨e,k,m⟩
    · exact ⟨f,l,n⟩
    · intro z
      obtain ⟨aa,bb,cc,dd⟩ := v z
      exact ⟨⟨cc,dd⟩,aa,bb⟩

theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨x,(same d x).mpr h,rfl,(cost d x).symm⟩
  · intro d hd x h
    exact ⟨x,(same d x).mp h,rfl,cost d x⟩
end
#print axioms gate
#print axioms off
#print axioms before
#print axioms cost
#print axioms same
#print axioms fullClaim


#check fullClaim

theorem R20Graph : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R20Graph
#check R20Graph
#check gate
#check off
#check before
#check cost
#check same
#check fullClaim
