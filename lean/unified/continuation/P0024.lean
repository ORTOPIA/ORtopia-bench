import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

theorem binary (b : Bool) : (if b then 1 else 0 : Nat) = 0 ∨ (if b then 1 else 0 : Nat) = 1 := by
  cases b <;> simp
theorem cast1 (b : Bool) : ((if b then 1 else 0 : Nat) : ℝ) = (if b then 1 else 0) := by
  cases b <;> simp
theorem cast2 (b : Bool) :
    (((1 : Nat) - (if b then 1 else 0) : Nat) : ℝ) = 1 - (if b then 1 else 0) := by
  cases b <;> simp

theorem agree (p : Parameter) (d : Input p) (x : Plan p) (hd : (model p).accepts d) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [submitted,cast2,cast1,ite_mul,one_mul,zero_mul,Finset.mul_sum,div_one]
  constructor
  · rintro ⟨a,b,c,e,f,g,s,t,u,v,w,z,o⟩
    refine ⟨fun i => (u.1 i).1,fun i j k => (a i j k).1,
      fun i j h k => (a i j k).2 (by cases he : d.arc i j; rfl; exact (h he).elim),
      b,c,e,f,g,fun i he => he.symm ▸ s,fun i he => he.symm ▸ t,fun i => (u.1 i).2,u.2,w,
      fun l r => (z l r).1,fun l r => (z l r).2.2.1,fun l r => (z l r).2.1,
      fun l r => (z l r).2.2.2.1,fun l r => (z l r).2.2.2.2,fun l r => binary _,?_,o,v⟩
    have uw : x.activation 0 = x.food := funext w
    have bd := hd.2.2 x.activation (by rw [uw]; exact u)
    have relu : ∀ (l : H p) r, x.activation l.succ r = max (x.preactivation l r) 0 := by
      intro l r
      obtain ⟨_,ha,hb,hc,he⟩ := z l r
      apply le_antisymm _ (max_le ha hb)
      change x.activation l.succ r ≤ x.preactivation l r - d.low l r *
        (1 - if x.active l r then 1 else 0) at hc
      change x.activation l.succ r ≤ d.high l r * (if x.active l r then 1 else 0) at he
      cases heq : x.active l r
      · simp [heq] at he
        exact he.trans (le_max_right _ _)
      · simp [heq] at hc
        exact hc.trans (le_max_left _ _)
    intro l r
    rw [(z l r).1]
    exact bd (fun i j => by rw [relu,(z i j).1]) l r
  · rintro ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,o,q,r,s,t,_,_,w,v⟩
    exact ⟨fun j k l => ⟨b j k l,fun he => c j k (by simp [he]) l⟩,
      e,f,g,h,i,j _ rfl,k _ rfl,⟨fun u => ⟨a u,l u⟩,m⟩,v,n,
      fun l u => ⟨o l u,r l u,q l u,s l u,t l u⟩,w⟩

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d hd x h
    exact ⟨x,(agree p d x hd).mp h,rfl,rfl⟩
  · intro d hd x h
    exact ⟨x,(agree p d x hd).mpr h,rfl,rfl⟩

#print axioms verified
