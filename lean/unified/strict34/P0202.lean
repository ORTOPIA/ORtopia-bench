import PlanGraph
import Submission
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 4800000
noncomputable section
open WholeReference
namespace Strict34
-- Reading the same crane profile without shifting its origin probes
-- the second value on the first work day.
abbrev p : Parameter := ⟨1,1,1,1,fun _ => 1⟩
def d : Input p := ⟨fun _ _ => 1,fun _ _ t => t+1,fun _ _ _ => 0,fun _ => 1,
   fun _ => 1,fun _ => 1,fun _ => 1,fun _ _ => 1,1,1,fun _ => 1,0,fun _ => 0,
   1,1,fun _ _ => 0,fun _ _ => 0,fun _ => 1,fun _ => 1,fun _ => 1,1,1,1,1,1⟩
def x : Plan p := ⟨fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,
   fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => false⟩
theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hd : (model p).accepts d := by
    norm_num [model,p,d,Ship,Pattern,Scenario,Fin.forall_fin_succ,Fin.sum_univ_succ]
  have hx : feasible d x := by
    simp only [feasible,start,finish,cranes,present,yardRows,x,d,p,Ship,Pattern,Stage,Berth,Scenario,Period]
    norm_num [x,d,p,Ship,Pattern,Stage,Berth,Scenario,Period,Fin.forall_fin_succ,Fin.sum_univ_succ]
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change y = x at he
  subst y
  have bad := (hy.2.2.1.1 0).1
  norm_num [x,d,p,Ship,Pattern,Stage,Berth,Scenario,Period,Fin.forall_fin_succ,Fin.sum_univ_succ] at bad

end Strict34
end
#print axioms Strict34.separate
