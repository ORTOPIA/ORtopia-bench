import PlanGraph
import InterfaceTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
open WholeReference
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 5400
namespace Transfer
variable {p : Parameter}
theorem motion (d : Input p) (x : Plan p) (k : Train p) (s : Leg p k) :
    trajectory d x k s ↔ Manuscript.leg d x k s := by
  simp only [trajectory, Manuscript.leg]
  tauto
theorem leads (a b : Bool) : bit a ≤ bit b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> norm_num [bit]
theorem sequence (d : Input p) (x : Plan p)
    (move : ∀ k e, trajectory d x k e) :
    ordering d x ↔ Manuscript.sequenceOk d x := by
  have pass (i : Train p) (a : Leg p i) :
      (x.enter i a.succ : ℝ) = x.enter i a.castSucc + (d.duration i a : ℝ) := by
    have h := (move i a).2.2.2.2.2.2.2.2.2.1
    exact_mod_cast h
  simp only [ordering, Manuscript.sequenceOk, Finset.sum_add_distrib, Nat.cast_lt, pass, leads]
  constructor
  · rintro ⟨d1,r,b,d2,h,n,g,c,v,y⟩
    refine ⟨d1,?_,?_,?_,?_,fun i => ⟨(g i).1,(g i).2,c i⟩,y⟩
    · intro i j s ne l u
      linarith only [r i j s ne l u]
    · intro i j a e lt eq fixed
      obtain ⟨a1,a2⟩ := b i j a e lt eq fixed
      constructor <;> linarith only [a1,a2]
    · rintro i j (l|l)
      · exact d2 i j l
      · exact ⟨(n i j l).1,(n i j l).2.1⟩
    · intro i j ne eq
      obtain ⟨a,b1,b2⟩ := h i j ne eq
      obtain ⟨z,_,m,_⟩ := v i j ne eq
      refine ⟨?_,b1,?_,?_,fun u => (n i j u).2.2,b2⟩ <;> linarith only [a,z,m]
  · rintro ⟨d1,r,b,d2,h,g,y⟩
    refine ⟨d1,?_,?_,fun i j l => d2 i j (.inl l),?_,?_,
      fun i => ⟨(g i).1,(g i).2.1⟩,fun i => (g i).2.2,?_,y⟩
    · intro i j s ne l u
      linarith only [r i j s ne l u]
    · intro i j a e lt eq fixed
      obtain ⟨a1,a2⟩ := b i j a e lt eq fixed
      constructor <;> linarith only [a1,a2]
    · intro i j ne eq
      obtain ⟨a,b1,_,_,_,c⟩ := h i j ne eq
      exact ⟨by linarith only [a],b1,c⟩
    · intro i j z
      obtain ⟨ne,eq⟩ := d2 i j (.inr z)
      exact ⟨ne,eq,(h i j ne eq).2.2.2.2.1 z⟩
    · intro i j ne eq
      obtain ⟨e,_,a,b1,_,_⟩ := h i j ne eq
      obtain ⟨_,_,u,v,_,_⟩ := h j i ne.symm eq.symm
      rw [e] at u v
      exact ⟨by linarith only [a],by linarith only [u],by linarith only [b1],by linarith only [v]⟩

theorem both (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [model, submitted, ← motion, ← Tests.safetyComparison]
  constructor
  · rintro ⟨o,l,m,s⟩
    exact ⟨m,l,(sequence d x m).mp o,s⟩
  · rintro ⟨m,l,o,s⟩
    exact ⟨(sequence d x m).mpr o,l,m,s⟩
end Transfer

theorem wholeVerified : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨x,(Transfer.both p d x).mp h,rfl,rfl⟩
  · intro d _ x h
    exact ⟨x,(Transfer.both p d x).mpr h,rfl,Eq.symm (rfl)⟩
#print axioms wholeVerified
