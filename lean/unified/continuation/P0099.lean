import Candidate
import Reference
import PlanGraph
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
namespace NonArithmetic31
open Contract Pilot
abbrev p : Parameter := ⟨{integers with mul := ⟨fun (a b : Int) => (a + b : Int)⟩}, 1,1,1, (show ∀ a b : Int, a-b ≤ 0 ↔ a ≤ b from by intros; constructor <;> intro <;> omega), (show ∀ a b : Int, 0 ≤ a-b ↔ b ≤ a from by intros; constructor <;> intro <;> omega)⟩

def d : Data p := ⟨fun _ => 1, fun _ => true, fun _ _ => 1, 1⟩
def x : Decision p := ⟨fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩

theorem operatorGap : ¬ PlanGraph.Equivalent (asModel p (Reference.model p))
    (asModel p (Candidate.model p)) := by
  refine PlanGraph.refOnly d x ?_ ?_ ?_
  · simp only [asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, d, x, p, Pilot.binary] <;> decide
  · simp only [asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, d, x, p, Pilot.binary] <;> decide
  · rintro ⟨y,hy,hp,hv⟩
    have e : y.label = x.label := congrArg Prod.snd hp
    simp only [asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, e] at hv
    exact (by decide : (4:Int) ≠ 1) hv
end NonArithmetic31

open Contract
theorem verified : ¬ (∀ p : Contract.Parameter, PlanGraph.Equivalent (asModel p (Reference.model p)) (asModel p (Candidate.model p))) := fun h => NonArithmetic31.operatorGap (h _)
#print axioms verified
