import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨0,1,1,0,0⟩
private def d : Input p := ⟨fun _ => 0,fun _ _ => false,fun _ _ => 1,1,0,fun _ _ => 0,fun _ _ => 0,
 fun _ => false,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0,
 fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 1,fun _ _ => false,
 fun _ => 0,fun _ => 1⟩
private def x : Plan p := ⟨fun _ _ => none,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => none⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := by
    norm_num [model,d,Plane,p]
  have hx : (model p).feasible d x := by
    change feasible d x
    norm_num [feasible,x,d,p,Plane]
  obtain ⟨y,_,eq,hv⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change (y : Plan p) = x at eq
  subst y
  unfold submitted model at hv
  norm_num [x,d,p,Plane,WholeReference.Group,Fin.sum_univ_one] at hv
#print axioms verified
end
