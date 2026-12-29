import Candidate
import Reference
import PlanGraph
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
namespace NonArithmetic31
open Contract Pilot
abbrev p : Parameter := ⟨{integers with mul := ⟨fun (a b : Int) => (1 : Int)⟩}, 1,2,1,1⟩

def d : Data p := ⟨fun _ i => decide (i.val = 0), fun _ _ => 1⟩
def x : Decision p := ⟨fun _ _ => 1, fun _ _ _ => 1, fun _ _ => 1, 1⟩

theorem operatorGap : ¬ PlanGraph.Equivalent (asModel p (Reference.model p))
    (asModel p (Candidate.model p)) := by
  refine PlanGraph.refOnly d x ?_ ?_ ?_
  · exact ⟨⟨0,trivial⟩,fun _ => ⟨0,rfl⟩⟩
  · simp only [asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, d, x, p, Pilot.binary] <;> decide
  · rintro ⟨y,hy,hp,hv⟩
    have cost : y.loss = (1:Int) := hv
    simp only [asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, and_true, true_and, and_self] at hy
    have other : y.loss = (2:Int) := (hy.2.2.2.2.2.2).symm
    exact (by decide : (1:Int) ≠ 2) (cost.symm.trans other)
end NonArithmetic31

open Contract
theorem verified : ¬ (∀ p : Contract.Parameter, PlanGraph.Equivalent (asModel p (Reference.model p)) (asModel p (Candidate.model p))) := fun h => NonArithmetic31.operatorGap (h _)
#print axioms verified
