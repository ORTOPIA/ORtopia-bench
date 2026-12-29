import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 4500
namespace AuxiliaryCounter
abbrev p : Parameter := ⟨1,1,1,0,0⟩
def d : Input p := ⟨fun _ => 0,fun _ => false,1,1,fun _ => 0,0,fun _ _ => 0,fun _ _ => 0,
  fun _ _ => 1,fun _ _ => 1,fun _ => 1,1,fun _ => 1,fun _ _ => 0,0,fun _ => 0,fun _ => 1,
  1,fun _ => 1,fun _ => 0,1,1,0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 1,0⟩
def z : Plan p := ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => false,fun _ _ _ => 0,
  fun _ => true,fun _ => 1,fun _ _ => 1,fun _ _ => false,fun _ _ _ => 0,fun _ _ => 0,
  fun _ => 1,fun _ => 0,fun _ => true⟩
def x : (submitted p).Raw d := (z,fun _ _ => 0,fun _ _ => 0)
theorem diff : ¬ PlanGraph.Equivalent (model p) (submitted p) := by
  refine PlanGraph.candOnly d x ?_ ?_ ?_
  · dsimp only [model]
    norm_num [d,p,K,M,Q,T,Fin.sum_univ_one,Function.Injective,Fin.forall_fin_succ]
  · unfold submitted
    dsimp only [x]
    norm_num [d,z,p,T,K,D,Q,M,Level,Fin.sum_univ_one,Fin.sum_univ_two,Fin.forall_fin_succ]
  · rintro ⟨y,hy,hp,_⟩
    change y = z at hp
    subst y
    have h : (1:Nat) = 0 := (show _ ∧ _ ∧ _ from hy.2.2.2.1 0).2.1
    contradiction
end AuxiliaryCounter
end
theorem verified : ¬ (∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := fun h => AuxiliaryCounter.diff (h _)
#print axioms verified
