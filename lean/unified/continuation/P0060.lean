import Candidate
import Reference
import PlanGraph
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
namespace NonArithmetic31
open Contract Pilot
abbrev p : Parameter := ⟨{integers with sub := ⟨fun (_ _ : Int) => (0:Int)⟩},1,1,1⟩
def d : Data p := ⟨fun _ => 0,fun _ => 1,fun _ _ => 0,1,0,fun _ _ => true,
  fun _ _ => 0,fun _ _ _ => 1,fun _ _ _ => 0,fun _ _ _ => 0⟩
def x : Decision p := ⟨fun _ => 1,0,fun _ => 0⟩
theorem operatorGap : ¬ PlanGraph.Equivalent (asModel p (Reference.model p))
    (asModel p (Candidate.model p)) := by
  refine PlanGraph.refOnly d x ?_ ?_ ?_
  · exact ⟨⟨0,trivial⟩,⟨0,trivial⟩,fun _ => ⟨0,rfl⟩⟩
  · exact ⟨rfl,fun _ _ _ => Int.le_refl 0,fun _ => (by decide : (0:Int) ≤ 1),Int.le_refl 0,trivial⟩
  · rintro ⟨y,hy,hp,hv⟩
    have he : y.allocated = x.allocated := congrArg Prod.fst hp
    have ha : y.allowance = x.allowance := congrArg Prod.snd hp
    simp only [asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, and_true, true_and, and_self,he,ha] at hv hy
    change (0:Int) + (0 + y.rho 0) = 0 at hv
    rw [Int.zero_add,Int.zero_add] at hv
    have h : (1:Int) ≤ y.rho 0 := hy.2.1 0 0 rfl
    rw [hv] at h
    exact (by decide : ¬ (1:Int) ≤ 0) h
end NonArithmetic31

open Contract
theorem verified : ¬ (∀ p : Contract.Parameter, PlanGraph.Equivalent (asModel p (Reference.model p)) (asModel p (Candidate.model p))) := fun h => NonArithmetic31.operatorGap (h _)
#print axioms verified
