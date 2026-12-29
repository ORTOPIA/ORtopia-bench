import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
namespace IdleTrain
abbrev p : Parameter := ⟨1,fun _ => 1,1,1,fun _ => 1⟩
def d : Input p := ⟨fun _ => 1,fun _ _ => 0,fun _ _ => 0,fun _ => 0,fun _ => 1,
  fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ _ _ _ => 0,
  fun _ _ _ => 1,fun _ _ _ _ => none,fun _ _ _ _ => 0,1,1,1⟩
def x : Plan p := ⟨fun _ => 0,fun _ _ => 0,fun _ _ _ _ => 0,
  fun _ _ _ _ => 0,fun _ _ _ _ => 0⟩
theorem diff : ¬ PlanGraph.Equivalent (model p) (submitted p) := by
  refine PlanGraph.refOnly d x ?_ ?_ ?_
  · change valid d
    norm_num [valid,d,p,Fin.sum_univ_one]
  · change timetable d x ∧ passengerFlow d x
    norm_num [timetable,passengerFlow,queue,d,x,p,Fin.sum_univ_one]
  · rintro ⟨⟨y,z⟩,hy,hp,_⟩
    change y = x at hp
    subst y
    have bad : (0:Nat) = 2 := (hy.1 0 0).2 (by exact (by decide : ¬ (1:Nat) ≤ 0))
    contradiction
end IdleTrain
end
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := fun h => IdleTrain.diff (h _)
#print axioms verified
