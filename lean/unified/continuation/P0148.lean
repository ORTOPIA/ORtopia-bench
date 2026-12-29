import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨1,1,1,0⟩
private def d : Input p := ⟨fun _ _ => 1,fun _ => 1,fun _ => 0,fun _ => 0,
  fun _ _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => 0,fun _ _ => false,
  fun _ => 0,fun _ => 0,0,1,0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,0⟩
private def u : BandUse p := ⟨fun _ => 0,fun _ => false⟩
private def ops : Operations p := ⟨fun _ => true,fun _ => true,fun _ => false,fun _ => 0,
  fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
private def x : Decision p := fun _ _ => ⟨ops,fun _ => u,fun _ => u,fun _ => u,fun _ => u⟩
private lemma noLink (a : Link p) : False :=
  (ne_of_lt a.property) (Subsingleton.elim _ _)
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := ⟨zero_lt_one,fun _ => zero_lt_one⟩
  have hx : (model p).feasible d x := by
    change feasible d x
    have linkSum (f : Link p → ℝ) : (∑ a, f a) = 0 := Finset.sum_eq_zero (fun a _ => (noLink a).elim)
    refine ⟨?_,fun w k => ⟨?_,?_,?_,fun a => (noLink a).elim⟩⟩ <;>
      norm_num [d,p,x,ops,u,tripOk,incoming,outgoing,bit,linkSum,bandOk,Trip,Depot,TypeId,Fin.sum_univ_one]
  obtain ⟨⟨y,z⟩,hy,eq,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change y = (fun w k => (x w k).toOperations) at eq
  subst y
  have bad := ((hy.1 0 0).1 0 (by decide)).1
  cases bad
#print axioms verified
end
