import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨1,1,1,fun _ => 1⟩
private def d : Input p := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
 fun _ _ => 0,fun _ => true,fun _ => 1,fun _ => 1,fun _ => 0,fun _ => 1,fun _ => 1,
 2,2,fun _ => 0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
private def plan : Plan p := ⟨fun _ => true,fun _ i => decide (i.val = 1),fun _ _ _ => true,
 fun _ i _ => decide (i.val = 1),fun _ i u v => decide (i.val = 1 ∧ u ≠ v),
 fun _ i _ => if i.val=1 then 2 else 0,fun _ _ => 0,fun _ _ => 2⟩
private def x : Decision p := ⟨plan,fun _ _ => true,fun _ _ => 1,fun _ _ => 1,
 fun _ => 1,fun _ _ _ _ => 0,fun _ => 0⟩
private lemma allNodes (f : Node p → Prop) : (∀ i, f i) ↔ f (.inl 0) ∧ f (.inr 0) := by
  refine ⟨fun h => ⟨h _,h _⟩,fun h i => ?_⟩
  rcases i with a|b
  · rw [show a = 0 from Subsingleton.elim _ _]; exact h.1
  · rw [show b = 0 from Subsingleton.elim _ _]; exact h.2
private lemma sumNodes (f : Node p → ℝ) : (∑ i,f i) = f (.inl 0) + f (.inr 0) := by
  have h : (Finset.univ : Finset (Node p)) = {.inl 0,.inr 0} := by decide
  rw [h,Finset.sum_insert (by decide),Finset.sum_singleton]
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := by
    refine ⟨?_,?_,fun _ _ _ => Subsingleton.elim _ _,?_,?_⟩ <;> norm_num [d]
  have hx : (model p).feasible d x := by
    have one (f : Fin 1 → Prop) : (∀ i,f i) ↔ f 0 :=
      ⟨fun g => g 0,fun g i => (Subsingleton.elim (0:Fin 1) i) ▸ g⟩
    refine ⟨?_,?_,?_,?_⟩ <;>
      norm_num [firstPlace,soc,chargeRule,route,electricity,consecutive,energy,duration,x,plan,d,bit,
        allNodes,sumNodes,p,Bus,Trip,Rider,Depot,Fin.sum_univ_one,one]
  obtain ⟨⟨y,z⟩,hy,eq,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change y = plan at eq
  subst y
  have bad := (hy.2.2.2.2.2.1 0).1 1 0
  norm_num [d,plan,p] at bad
#print axioms verified
end
