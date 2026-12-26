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
-- A destination transfer has no contribution to arrivals or costs.
-- The standard plan nevertheless exposes it as a public field.
abbrev p : Parameter := ⟨2,0,1,1,0⟩
def d : Input p :=
  ⟨fun _ => 0,fun _ => 1,fun _ => 0,fun _ => true,fun _ => 0,fun _ => 1,
   fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,
   fun _ => 1,fun _ _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
   fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,0,0,1,1,1,1,1⟩
def x : Plan p :=
  ⟨fun _ => 0,fun _ => false,fun _ =>
    ⟨fun _ _ => 0,fun _ => 1,fun _ => 0,fun _ => 0,fun _ _ => false,
     fun _ => false,fun _ => 0,fun _ _ => 0,fun _ j => if j = 1 then 1 else 0,fun _ => 0⟩⟩
theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hd : legal d := by
    norm_num [d,legal,p,Arc,Order,Scenario,Fin.forall_fin_succ,Fin.sum_univ_succ]
  have hx : (model p).feasible d x := by
    change ∀ s, responseOk d x s
    norm_num [p,Arc,Order,Node,Scenario,d,x,responseOk,arrivalBound,transferCount,
      Fin.forall_fin_succ,Fin.sum_univ_succ]
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change y = x at he
  subst y
  have bad := hy.2.2.2.2.2.2.2.1 0 0
  norm_num [x,d,p] at bad

end Strict34
end
#print axioms Strict34.separate
