import Predicates
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨1,1,0,1⟩
private def d : Input p := ⟨fun _ => .inl 0,fun _ => 0,fun _ => 1,1,fun _ _ => 0,1,1,2⟩
private def x : Plan p := ⟨fun _ => true,fun _ _ => true,fun _ _ _ => true⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := by
    change legal d
    refine ⟨?_,?_,?_,?_,?_,fun _ j => Fin.elim0 j,?_,fun _ _ _ => Subsingleton.elim _ _⟩ <;> norm_num [d]
  have hx : (model p).feasible d x := by
    change feasible d x
    refine ⟨?_,?_,?_,?_,fun n => Fin.elim0 n⟩
    · intro s i k
      cases k with
      | inl a => have e : a=s := Subsingleton.elim _ _; subst a; have z : s = 0 := Subsingleton.elim _ _; subst s; norm_num [outgoing,incoming,d,x,p,bit,Fin.sum_univ_one]
      | inr a => have e : a=i := Subsingleton.elim _ _; subst a; have z : i = 0 := Subsingleton.elim _ _; subst i; norm_num [outgoing,incoming,d,x,p,bit,Fin.sum_univ_one]
    · intro s i
      have z : s = 0 := Subsingleton.elim _ _
      subst s
      norm_num [outgoing,d,x,p,bit,Fin.sum_univ_one]
    · exact fun _ _ _ _ => ⟨rfl,rfl⟩
    · intro i
      norm_num [d,x,p,bit,Fin.sum_univ_one]
  obtain ⟨y,_,eq,hv⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change (y : Plan p) = x at eq
  subst y
  change sub14 p d x = objective d x at hv
  norm_num [sub14,objective,d,x,p,bit,Fin.sum_univ_one] at hv
#print axioms verified
end
