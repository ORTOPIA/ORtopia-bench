import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨0,1,0,1,1,0⟩
private def d : Input p := ⟨fun _ => ∅,fun _ => ∅,fun _ => false,fun _ => 0,fun _ => ∅,fun _ => ∅,
 fun _ _ => ∅,fun _ _ => ∅,fun _ _ _ => ∅,fun _ _ _ _ => ∅,fun _ _ _ _ => 0,
 fun _ => false,fun _ => false,fun _ => false,fun _ => ∅,fun _ => ∅,fun _ _ => 0,fun _ _ => 0,
 fun _ => 1,fun _ => 1,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ _ => 0,
 fun _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 1,
 fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
 fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0,0,0,0,fun _ _ => 0⟩
private def plan : Plan p := ⟨fun _ _ _ => 0,fun _ _ => 0,fun _ => false,fun _ _ => 0,
 fun _ _ => 0,fun _ => true,fun _ _ => true,fun _ => 0⟩
private def x : Decision p := ⟨plan,fun _ _ _ _ => false,fun _ _ _ _ _ => false,fun _ _ _ _ => false,
 fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0,fun _ _ _ => false,fun _ _ _ => false,fun _ _ _ _ => false⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := by
    norm_num [model,d,p,Charger,Site,Fin.sum_univ_one]
  have hx : (model p).feasible d x := by
    refine ⟨?_,?_,?_,fun j r => Fin.elim0 r,?_⟩ <;>
      norm_num [routeData,schemes,infrastructure,budgets,d,x,plan,p,bit,Charger,Site,Plant,Route,Bus,Fin.sum_univ_one]
  obtain ⟨⟨y,z⟩,hy,eq,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change y = plan at eq
  subst y
  have bad := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 0 (by simp [d])
  norm_num [d,plan,p] at bad
#print axioms verified
end
