import Candidate
import Reference
import PlanGraph
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
namespace NonArithmetic31
open Contract Pilot
abbrev p : Parameter := ⟨⟨Int, inferInstance, inferInstance, inferInstance, ⟨fun (a b : Int) => (2 : Int)⟩, inferInstance, inferInstance⟩, 1,1,1⟩

def d : Data p := ⟨fun _ => 1, fun _ => 1, fun _ _ => 1,
  fun _ => 1, fun _ => 1, fun _ _ => true⟩
def x : Decision p := ⟨fun _ _ => 1, fun _ => 0⟩

theorem operatorGap : ¬ PlanGraph.Equivalent (asModel p (Reference.model p))
    (asModel p (Candidate.model p)) := by
  refine PlanGraph.refOnly d x ?_ ?_ ?_
  · trivial
  · exact ⟨fun _ => rfl, fun _ => (by decide : (1:Int) ≤ 1), fun _ _ => ⟨1,rfl⟩, fun _ => ⟨0,rfl⟩, trivial⟩
  · rintro ⟨y,hy,hp,hv⟩
    have e : y = x := congrArg (fun u : Plan p => Decision.mk (p:=p) u.1 u.2) hp
    subst y
    simp only [asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, and_true, true_and, and_self] at hy
    have h : (2:Int) ≤ 1 := hy.2.1 0
    exact (by decide : ¬(2:Int) ≤ 1) h
end NonArithmetic31

open Contract
theorem verified : ¬ (∀ p : Contract.Parameter, PlanGraph.Equivalent (asModel p (Reference.model p)) (asModel p (Candidate.model p))) := fun h => NonArithmetic31.operatorGap (h _)
#print axioms verified
