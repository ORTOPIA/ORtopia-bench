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
set_option maxHeartbeats 8000000
namespace Multi
variable {p : GParam} (d : GInput p) (x : GPlan p)
def tr : GPlan p := {x with precedes := fun i j s => x.precedes j i s}
def actual (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  { submitted p with observe := fun _ x => tr x }
def last (p : GParam) : Pos p := Fin.last (p.middleStops+1)
def bef (p : GParam) : Pos p := (Fin.last p.middleStops).castSucc
def prev (s : Pos p) : Pos p := ⟨s.val-1,by omega⟩
theorem succ (a b : Pos p) (h : b.val=a.val+1) : ∃ s : Interval p,a=s.castSucc ∧ b=s.succ :=
  ⟨⟨a.val,by omega⟩,rfl,Fin.ext h⟩
theorem pos (s : Pos p) (h : 0<s.val) : ∃ t : Interval p,s=t.succ :=
  ⟨⟨s.val-1,by omega⟩,Fin.ext (by simp [Fin.val_succ];omega)⟩
theorem eq (i : Customer p) (s : Pos p) : (∑ t : Pos p,if t.val+1=s.val then jobs x i t else 0) =
    (if 0<s.val then jobs x i (prev s) else 0) := by
  by_cases h : 0<s.val
  · rw [Finset.sum_eq_single (prev s)]
    · simp [prev,Nat.sub_add_cancel h,h]
    · intro b _ ne
      exact if_neg (fun e => ne (Fin.ext (by simp [prev];omega)))
    · simp
  · have a : s.val=0 := by omega
    simp [a]
theorem psub (s : Interval p) : prev (p:=p) s.succ = s.castSucc := by apply Fin.ext;simp [prev]
theorem z (b : Bool) : bit b = 0 ↔ b = false := by cases b <;> norm_num [bit]
theorem skip (i : Customer p) (h : ∀ u, x.fly i u (last p) = false) :
    (∑ s : Pos p,if s.val=p.middleStops+1 then 0 else jobs x i s) = ∑ s,jobs x i s := by
  apply Finset.sum_congr rfl;intro s _
  split
  · next e =>
      have a : s=last p := Fin.ext e
      rw [a];simp [jobs,h,bit]
  · rfl
theorem only (i : Customer p) (h : ∀ u s,x.fly i u s=false) :
    (∑ s,jobs x i s) = 0 := by simp [jobs,h,bit]
theorem absb (s t : Pos p) :
    (atPlace x d.terminal s ≤ atPlace x d.terminal t) ↔
    (x.atNode s = d.terminal → x.atNode t = d.terminal) := by
  by_cases a : x.atNode s = d.terminal <;> by_cases b : x.atNode t = d.terminal <;>
    norm_num [atPlace,a,b]
theorem ord (s : Pos p) (i j : Customer p) (h : 0<s.val) (q : orderAt d x s i j) :
    (j < i → jobs x i s + jobs x j s + jobs x i (prev s) + jobs x j (prev s) +
      atPlace x (d.customerNode i) s + atPlace x (d.customerNode j) s - 1 ≤
      bit (x.precedes j i s) + bit (x.precedes i j s)) ∧
    x.droneArrival j + d.recover (x.atNode s) - d.bigM*(3-bit (x.precedes j i s)-jobs x i (prev s)-jobs x j (prev s)) ≤ x.droneArrival i ∧
    x.droneDeparture i - d.bigM*(2+bit (x.precedes j i s)-jobs x j (prev s)-jobs x i s) ≤ x.droneArrival j ∧
    x.droneArrival j + d.recover (x.atNode s) + d.launch (x.atNode s) - d.bigM*(3-bit (x.precedes j i s)-jobs x j (prev s)-jobs x i s) ≤ x.droneDeparture i ∧
    x.serviceEnd j - d.bigM*(3-bit (x.precedes j i s)-jobs x i (prev s)-atPlace x (d.customerNode j) s) ≤ x.droneArrival i ∧
    x.droneArrival j + d.recover (x.atNode s) - d.bigM*(3-bit (x.precedes j i s)-jobs x j (prev s)-atPlace x (d.customerNode i) s) ≤ x.serviceStart i := by
  have a := q.2.2.2
  rw [if_neg (Nat.ne_of_gt h)] at a
  exact a
theorem iffRows : feasible d x ↔ (submitted p).feasible d (tr x) := by
  have bj (i : Customer p) (s : Pos p) : (∑ u,if x.fly i u s = true then (1:ℝ) else 0) = jobs x i s := rfl
  have ap (i : Node p) (s : Pos p) : (if x.atNode s = i then (1:ℝ) else 0) = atPlace x i s := rfl
  have s3 (a b c : ℝ) : a-(b+c)=a-b-c := by ring
  dsimp only [submitted,tr,feasible]
  simp only [bj,ap,eq,s3]
  constructor
  · rintro ⟨a,b,c,v,y,t,m,n,g,l,w,o⟩
    have srv (i : Customer p) (u : Drone p) : x.fly i u (last p) = false := (m i).2.1 u
    have aux (s : Pos p) (i j : Customer p) (h : 0<s.val) := ord d x s i j h (o s i j)
    refine ⟨?_,v,?_,?_,?_,fun u s _ => n u s,?_,⟨?_,fun s => ⟨(l s).1,(l s).1.trans (l s).2⟩,
      fun i => ⟨(w i).2.1,(w i).1,(w i).2.2.1,(w i).2.2.2.1⟩,y⟩,fun s => (l s).2,
      ?_,?_,fun i s => ((w i).2.2.2.2.2.2.2 s).1,?_,fun i s => ((w i).2.2.2.2.2.2.2 s).2.1,
      ?_,?_,?_,?_,fun i s => ((w i).2.2.2.2.2.2.2 s).2.2,fun i => (w i).2.2.2.2.1,
      fun i => ⟨(w i).2.2.2.2.2.1,(w i).2.2.2.2.2.2.1⟩,?_,?_,?_,?_,?_,fun i j s => (o s i j).1,
      ?_,?_,?_,?_,fun i j s => (o s i j).2.1,fun i j s => (o s i j).2.2.1⟩
    · intro s;constructor
      · intro h;rw [show s=0 from Fin.ext h];exact a
      · intro h;rw [show s=last p from Fin.ext h];exact b
    · intro s t h;obtain ⟨r,rfl,rfl⟩ := succ s t h;exact (absb d x _ _).mpr (g r).1
    · intro i h
      have e := (m i).2.2.1 h
      have q := (m i).2.2.2
      rw [only x i e,zero_add] at q
      exact ⟨q,fun u s => (z _).mpr (e u s)⟩
    · intro i _
      rw [skip x i (srv i),add_comm];exact (m i).2.2.2
    · intro i s u h;rw [show s=last p from Fin.ext h];exact (z _).mpr (srv i u)
    · intro s h;rw [show s=0 from Fin.ext h];exact c
    · intro i j s t h;obtain ⟨r,rfl,rfl⟩ := succ s t h;exact (g r).2.1 i j
    · intro i s h;rw [if_pos h];obtain ⟨r,rfl⟩ := pos s h;rw [psub];exact ((g r).2.2.1 i).1
    · intro i s h;obtain ⟨r,rfl⟩ := pos s h;exact ((g r).2.2.1 i).2.1
    · intro i j u s t h;obtain ⟨r,rfl,rfl⟩ := succ s t h;exact (g r).2.2.2.1 i j u
    · intro i j u s t h;obtain ⟨r,rfl,rfl⟩ := succ s t h;exact ((g r).2.2.2.2 i j u).1
    · intro i s t h;obtain ⟨r,rfl,rfl⟩ := succ s t h;exact ((g r).2.2.1 i).2.2
    · intro i j u s t h;obtain ⟨r,rfl,rfl⟩ := succ s t h;exact ((g r).2.2.2.2 i j u).2
    · intro s h;rw [show s=last p from Fin.ext h];exact t
    · intro i s h;rw [show s=bef p from Fin.ext h];exact (m i).1
    · intro i j s h
      have e := (o s j i).2.2.2
      rw [if_pos h.1] at e
      have q := e h.2
      simp only [add_comm,add_left_comm,add_assoc] at q ⊢
      exact q
    · intro i j s h e
      rw [if_pos h,if_pos h]
      have q := (aux s j i h).1 e
      simp only [add_comm,add_left_comm,add_assoc] at q ⊢
      exact q
    · intro i j s h;rw [if_pos h,if_pos h];exact (aux s i j h).2.1
    · intro i j s h;rw [if_pos h];exact (aux s i j h).2.2.1
    · intro i j s h;rw [if_pos h];exact (aux s i j h).2.2.2.1
    · intro i j s h;rw [if_pos h];exact (aux s i j h).2.2.2.2.1
    · intro i j s h;rw [if_pos h];exact (aux s i j h).2.2.2.2.2


  · rintro ⟨a,v,ab,b,c,n,f,⟨z0,tn,cn,y⟩,tt,road,rec,dep,ss,launch,twin,air,ret,en,serv,ts,be,t,m,p0,p1,r1,r2,r3,r4,r5,r6,r7,r8⟩
    have srv (i : Customer p) (u : Drone p) : x.fly i u (last p)=false := (z _).mp (f i _ u rfl)
    refine ⟨(a 0).1 rfl,(a (last p)).2 rfl,z0 0 rfl,v,y,t (last p) rfl,?_,?_,?_,fun s => ⟨(tn s).1,tt s⟩,
      fun i => ⟨(cn i).2.1,(cn i).1,(cn i).2.2.1,(cn i).2.2.2,ts i,(be i).1,(be i).2,
        fun s => ⟨dep i s,launch i s,serv i s⟩⟩,?_⟩
    · intro i
      have e (h : d.truckOnly i=true) (u : Drone p) (s : Pos p) := (z _).mp ((b i h).2 u s)
      refine ⟨m i (bef p) rfl,srv i,e,?_⟩
      by_cases h : d.truckOnly i=true
      · rw [only x i (e h),zero_add];exact (b i h).1
      · have q := c i h;rw [skip x i (srv i),add_comm] at q;exact q
    · intro u s
      by_cases e : s.val=p.middleStops+1
      · have h : s=last p := Fin.ext e
        rw [h];simp [srv,bit]
      · exact n u s e
    · intro s
      have h : 0<s.succ.val := Nat.succ_pos _
      refine ⟨(absb d x _ _).mp (ab s.castSucc s.succ rfl),fun i j => road i j s.castSucc s.succ rfl,?_,
        fun i j u => twin i j u s.castSucc s.succ rfl,
        fun i j u => ⟨air i j u s.castSucc s.succ rfl,en i j u s.castSucc s.succ rfl⟩⟩
      intro i
      have q := rec i s.succ h
      rw [if_pos h,psub] at q
      exact ⟨q,ss i s.succ h,ret i s.castSucc s.succ rfl⟩
    · intro s i j
      refine ⟨r2 i j s,r7 i j s,r8 i j s,?_⟩
      by_cases e : s.val = 0
      · rw [if_pos e];intro h
        have q := p0 j i s ⟨e,h⟩
        simp only [add_comm,add_left_comm,add_assoc] at q ⊢
        exact q
      · rw [if_neg e]
        have h := Nat.pos_of_ne_zero e
        have u := r1 i j s h
        have w := r3 i j s h
        have l := r4 i j s h
        have g := r5 i j s h
        have k := r6 i j s h
        simp only [if_pos h] at u w l g k
        refine ⟨?_,u,w,l,g,k⟩
        intro lt
        have q := p1 j i s h lt
        simp only [prev,if_pos h,add_comm,add_left_comm,add_assoc] at q ⊢
        exact q
end Multi
open Multi
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (actual p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d _ x h => ⟨tr x,(iffRows d x).mp h,rfl,rfl⟩
  · exact fun d _ x h => ⟨tr x,(iffRows d (tr x)).mpr h,rfl,rfl⟩
end
#print axioms Multi.iffRows
#print axioms fullClaim

#check Multi.iffRows
#check fullClaim
