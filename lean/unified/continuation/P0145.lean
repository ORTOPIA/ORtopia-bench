import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

private abbrev p : Parameter := ⟨1,1,0,0⟩
private def d : Input p := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => false,
  fun _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,0,0,0,0,0,0,0⟩
private def x : Plan p := ⟨fun _ _ => false,fun _ _ => false,fun _ _ => false,fun _ _ => 0,
  fun _ _ => 0,fun _ v => if v.val = 1 then 1 else 0,fun _ _ => 0⟩
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  have hd : (model p).accepts d := by
    change accepts d
    norm_num [accepts,d,p,A,F]
  have hx : (model p).feasible d x := by
    change feasible d x
    norm_num [feasible,flightFlow,flightsAt,stopRules,visited,delivered,dispatch,throughNode,d,x,p,A,F,source,node,sink,flag]
    all_goals intro v; split_ifs <;> norm_num
  obtain ⟨y,hy,eq,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change (y : Plan p) = x at eq
  subst y
  have bad := hy.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 0 (by decide)
  norm_num [d,x,p] at bad
#print axioms verified
end
