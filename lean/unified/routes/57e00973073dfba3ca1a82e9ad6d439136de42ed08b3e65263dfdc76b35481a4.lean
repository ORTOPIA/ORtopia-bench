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
open private WholeReference.bit WholeReference.drove WholeReference.rode WholeReference.routeFlows WholeReference.times WholeReference.transfers from WholeReference
open scoped BigOperators
variable {p : GParam}
def mask (d : GInput p) (x : GPlan p) : GPlan p :=
  {x with drives := fun i j k => if d.road i j then x.drives i j k else false
          carries := fun i j k r => if d.road i j then x.carries i j k r else false
          arcDwell := fun i j k => if d.road i j then x.arcDwell i j k else 0
          arcTime := fun i j k => if d.road i j then x.arcTime i j k else 0
          transfer := fun r i k l => if k=l then false else x.transfer r i k l}
abbrev b := WholeReference.bit
abbrev dr (d : GInput p) (x : GPlan p) := WholeReference.drove d (mask d x)
abbrev rd (d : GInput p) (x : GPlan p) := WholeReference.rode d (mask d x)
theorem drive (d : GInput p) (x : GPlan p) (i j : N p) (k : K p) :
    (if d.road i j then if x.drives i j k then (1:ℝ) else 0 else 0) = dr d x i j k := by
  cases h : d.road i j <;> simp [dr,WholeReference.drove,WholeReference.bit,mask,h]
theorem ride (d : GInput p) (x : GPlan p) (i j : N p) (k : K p) (r : R p) :
    (if d.road i j then if x.carries i j k r then (1:ℝ) else 0 else 0) = rd d x i j k r := by
  cases h : d.road i j <;> simp [rd,WholeReference.rode,WholeReference.bit,mask,h]
theorem transEq (d : GInput p) (x : GPlan p) (r : R p) (i : N p) (k l : K p) :
    (if l ≠ k then ((if x.transfer r i k l then (1:ℝ) else 0) +
      (if x.transfer r i l k then (1:ℝ) else 0)) else 0) =
    (if l = k then 0 else b ((mask d x).transfer r i k l) + b ((mask d x).transfer r i l k)) := by
  by_cases e : l=k <;> simp [e,Ne.symm,mask,b,WholeReference.bit]
  <;> simp [Ne.symm e]
theorem empty (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) (k : K p) :
    (∑ r,∑ i,rd d x i (d.terminal k) k r) = 0 ↔
      (∀ i,d.road (d.terminal k) i = true → ∀ r,(if x.carries i (d.terminal k) k r then (1:ℝ) else 0) = 0) := by
  have nn i r : 0 ≤ rd d x i (d.terminal k) k r := by
    rw [← ride]; split <;> norm_num
    split <;> norm_num
  have n r := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nn i r)
  constructor
  · intro h i a r
    have e := (hd.2.2.2.1 i (d.terminal k)).trans a
    have z := (Finset.single_le_sum (fun i _ => nn i r) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun r _ => n r) (Finset.mem_univ r))
    have w := le_antisymm (z.trans h.le) (nn i r)
    rw [← ride,if_pos e] at w
    exact w
  · intro h
    apply Finset.sum_eq_zero
    intro r _
    apply Finset.sum_eq_zero
    intro i _
    rw [← ride,hd.2.2.2.1 i (d.terminal k)]
    split
    · next a => exact h i a r
    · rfl

theorem same (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) :
    (submitted p).feasible d x ↔ (gold p).feasible d (mask d x) := by
  have rev := hd.2.2.2.1
  have dIn (i j : N p) (k : K p) :
      (if d.road i j then if x.drives j i k then (1:ℝ) else 0 else 0) = dr d x j i k := by
    rw [rev,drive]
  have rIn (i j : N p) (k : K p) (r : R p) :
      (if d.road i j then if x.carries j i k r then (1:ℝ) else 0 else 0) = rd d x j i k r := by
    rw [rev,ride]
  have both (i j : N p) (k : K p) :
      (if d.road i j then ((if x.drives j i k then (1:ℝ) else 0) +
        (if x.drives i j k then (1:ℝ) else 0)) else 0) = dr d x j i k + dr d x i j k := by
    rw [← dIn,← drive]
    split <;> simp_all only [if_true,if_false,zero_add]
  dsimp only [gold,model,submitted,WholeReference.routeFlows,WholeReference.times,WholeReference.transfers]
  simp only [dIn,rIn,both,drive,ride,transEq d x,Finset.sum_add_distrib,sub_sub,mul_comm d.bigM,ge_iff_le]
  constructor
  · rintro ⟨⟨dom,pass,arcs,pt⟩,dep,arr,flow,pick,drop,balance,cap,unique,last,transit,order,ready,
      bound,sym,lim,edge,arcD,collect,atPickup,link,transfer,dwell,sync⟩
    refine ⟨⟨fun k => ⟨dep k,arr k,fun i a c => flow k i ⟨a,c⟩,(empty d hd x k).mpr (last k)⟩,
      fun r => ⟨pick r,drop r,fun i a c => (balance r i ⟨a,c⟩).symm,order r⟩,?_⟩,
      ⟨pass,fun k => ⟨ready k,fun i => ⟨(dom i k).1,bound i k,(dom i k).2⟩⟩,?_,atPickup,
        fun k r => ⟨collect k r,pt k r,(link k r).1,(link k r).2.2,(link k r).2.1⟩⟩,
      ⟨?_,dwell⟩,?_,?_⟩
    · intro i j h
      simp only [WholeReference.drove,WholeReference.rode,mask,h,if_true]
      exact ⟨cap i j h,fun r => ⟨unique i j h r,transit i j h r⟩⟩
    · intro i j k h
      have e := (rev j i).trans h
      simp only [WholeReference.drove,mask,h,e,if_true]
      exact ⟨sym i j h k,(arcs i j h k).1,lim i j h k,(edge i j h k).2,(edge i j h k).1,
       (arcs i j h k).2.1,(arcs i j h k).2.2,(arcD i j h k).1,(arcD i j h k).2.2,(arcD i j h k).2.1⟩
    · intro r i k l n
      have q := transfer r i k l n
      have z := sync r i k l n
      have f : (mask d x).transfer r i k l = x.transfer r i k l := if_neg n
      rw [f]
      exact ⟨q.2.2,q.1,q.2.1,z⟩
    · intro i j k e
      simp [mask,e]
    · intro r i k
      simp [mask]
  · rintro ⟨⟨path,riders,road⟩,⟨pass,veh,edges,atPickup,pickup⟩,⟨move,dwell⟩,_⟩
    have arc i j k (h : d.road i j = true) := by
      have a := edges i j k h
      simp only [WholeReference.drove,mask,h,(rev j i).trans h,if_true] at a
      exact a
    have link i j (h : d.road i j = true) := by
      have a := road i j h
      simp only [WholeReference.drove,WholeReference.rode,mask,h,if_true] at a
      exact a
    have trans r i k l (n : k ≠ l) := by
      have f : (mask d x).transfer r i k l = x.transfer r i k l := if_neg n
      have q := move r i k l n
      rw [f] at q
      exact q
    refine ⟨⟨fun i k => ⟨((veh k).2 i).1,((veh k).2 i).2.2⟩,pass,?_,fun k r => (pickup k r).2.1⟩,
      fun k => (path k).1,fun k => (path k).2.1,fun k i q => (path k).2.2.1 i q.1 q.2,
      fun r => (riders r).1,fun r => (riders r).2.1,fun r i q => ((riders r).2.2.1 i q.1 q.2).symm,
      fun i j h => (link i j h).1,fun i j h r => ((link i j h).2 r).1,
      fun k => (empty d hd x k).mp (path k).2.2.2,fun i j h r => ((link i j h).2 r).2,
      fun r => (riders r).2.2.2,fun k => (veh k).1,fun i k => ((veh k).2 i).2.1,
      fun i j h k => (arc i j k h).1,fun i j h k => (arc i j k h).2.2.1,
      fun i j h k => ⟨(arc i j k h).2.2.2.2.1,(arc i j k h).2.2.2.1⟩,?_,
      fun k r => (pickup k r).1,atPickup,?_,?_,dwell,fun r i k l n => (trans r i k l n).2.2.2⟩
    · intro i j h k
      obtain ⟨_,a,_,_,_,b,c,_⟩ := arc i j k h
      exact ⟨a,b,c⟩
    · intro i j h k
      obtain ⟨_,_,_,_,_,_,_,a,b,c⟩ := arc i j k h
      exact ⟨a,c,b⟩
    · intro k r
      obtain ⟨_,_,a,b,c⟩ := pickup k r
      exact ⟨a,c,b⟩
    · intro r i k l n
      obtain ⟨a,b,c,_⟩ := trans r i k l n
      exact ⟨b,c,a⟩

theorem cost (d : GInput p) (x : GPlan p) :
    (gold p).value d (mask d x) = (submitted p).value d x := by
  dsimp only [gold,model,submitted]
  have switch {A B : Type} [Fintype A] [Fintype B] (f : A → N p → N p → B → ℝ) :
      (∑ a,∑ b,∑ i,∑ j,f a i j b) = ∑ i,∑ j,∑ a,∑ b,f a i j b := by
    calc
      _ = ∑ a,∑ i,∑ b,∑ j,f a i j b := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ i,∑ a,∑ b,∑ j,f a i j b := Finset.sum_comm
      _ = ∑ i,∑ a,∑ j,∑ b,f a i j b :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
      _ = _ := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  refine congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg (d.roadWeight * ·) ?_) rfl)
      (congrArg (d.passengerRoadWeight * ·) ?_)) (congrArg (d.dwellWeight * ·) Finset.sum_comm)
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    cases h : d.road i j <;> simp [h,WholeReference.drove,mask,WholeReference.bit]
  · rw [switch (fun k i j r => d.cost i j * d.demand r * rd d x i j k r)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    cases h : d.road i j <;> simp [h,rd,WholeReference.rode,mask,WholeReference.bit]

def effective (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {submitted p with observe := mask}
theorem fixed (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) : mask d x = x := by
  obtain ⟨_,_,_,a,m⟩ := h
  have q : (mask d x).drives = x.drives := by
    funext i j k
    unfold mask
    dsimp only
    split
    · rfl
    · next n => exact (a i j k (Bool.eq_false_iff.mpr n)).1.symm
  have r : (mask d x).carries = x.carries := by
    funext i j k l
    simp only [mask]
    split
    · rfl
    · next n => exact ((a i j k (Bool.eq_false_iff.mpr n)).2.1 l).symm
  have s : (mask d x).arcTime = x.arcTime := by
    funext i j k
    simp only [mask]
    split
    · rfl
    · next n => exact (a i j k (Bool.eq_false_iff.mpr n)).2.2.2.symm
  have t : (mask d x).arcDwell = x.arcDwell := by
    funext i j k
    simp only [mask]
    split
    · rfl
    · next n => exact (a i j k (Bool.eq_false_iff.mpr n)).2.2.1.symm
  have u : (mask d x).transfer = x.transfer := by
    funext a i k l
    by_cases h : k=l
    · subst l; simp [mask,m]
    · simp [mask,h]
  simp only [mask] at q r s t u ⊢
  rw [q,r,s,t,u]

theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (effective p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have m := fixed d x h
    refine ⟨x,(same d hd x).mpr ?_,m,?_⟩
    · rw [m];exact h
    · have e := cost d x
      rw [m] at e
      exact e.symm
  · intro d hd x h
    exact ⟨mask d x,(same d hd x).mp h,rfl,cost d x⟩
end
#print axioms empty
#print axioms same
#print axioms cost
#print axioms fixed
#print axioms fullClaim


#check fullClaim

#check empty
#check same
#check cost
#check fixed
#check fullClaim
