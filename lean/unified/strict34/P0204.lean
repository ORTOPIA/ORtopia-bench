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
-- An unavailable crane configuration can still have a stored indicator
-- in the original rows. It contributes neither hours nor service.
abbrev p : Parameter := ⟨1,1,1,1,1,fun _ => 0⟩
def d : Input p :=
  ⟨fun _ => 0,fun _ => 0,fun _ => 1,fun _ => 2,1,fun _ _ => false,
   fun _ => 0,fun _ => 1,fun _ => 0,fun _ => false,fun _ => false,fun _ => false,
   fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,
   fun _ _ => 1,fun _ _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,
   fun _ => 1,1,1⟩
def x : Plan p :=
  ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ _ => true,fun _ _ _ => true⟩,
   fun _ => ⟨fun _ => 1,fun _ => false⟩⟩
theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hd : legal d := by
    norm_num [d,legal,p,Ship,Fin.forall_fin_succ]
  have hx : feasible d x := by
    simp only [feasible,portOk,responseOk,ownerBill,companyCost,arrival,shoreHour,cranes,craneHours,x,d,Ship,Berth,Hour,Count,p]
    norm_num [p,d,x,feasible,Ship,Berth,Hour,Count,portOk,craneHours,cranes,responseOk,
      arrival,shoreHour,ownerBill,companyCost,bit,Fin.forall_fin_succ,Fin.sum_univ_succ]
  intro h
  obtain ⟨y,hy,he,_⟩ := ((h p).2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
  change y = x at he
  subst y
  have bad := (hy.2.2.2.2.2.1 0 0).2 0 rfl
  exact Bool.false_ne_true bad

end Strict34
end
#print axioms Strict34.separate
