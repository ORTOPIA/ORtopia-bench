import Candidate
import Reference
import PlanGraph
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
namespace NonArithmetic31
open Contract Pilot
abbrev p : Parameter := ⟨{integers with add := ⟨fun (_ _ : Int) => (-1:Int)⟩},0,1,1,0,0,0⟩
def d : Data p := ⟨fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
  fun _ _ => false,fun _ _ => 0,fun _ => 0⟩
def x : Decision p := ⟨fun _ _ => (-1:Int),fun _ => 0⟩
theorem operatorGap : ¬ PlanGraph.Equivalent (asModel p (Reference.model p))
    (asModel p (Candidate.model p)) := by
  refine PlanGraph.candOnly d x ?_ ?_ ?_
  · exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  · simp only [asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, and_true, true_and, and_self]
    exact ⟨fun i => Fin.elim0 i,fun _ => (by decide : (-1:Int) ≤ 1),
      fun i => Fin.elim0 i,fun _ j => Fin.elim0 j,fun i => Fin.elim0 i,
      fun _ _ => ⟨1,rfl⟩,fun i => Fin.elim0 i⟩
  · rintro ⟨y,hy,hp,_⟩
    have e : y.assign = x.assign := congrArg Prod.fst hp
    have bin := hy.2.2.2.2.2.1 0 0
    change Pilot.binary (y.assign 0 0) at bin
    rw [e] at bin
    exact (by decide : ¬ ((-1:Int)=0 ∨ (-1:Int)=1)) bin
end NonArithmetic31

open Contract
theorem verified : ¬ (∀ p : Contract.Parameter, PlanGraph.Equivalent (asModel p (Reference.model p)) (asModel p (Candidate.model p))) := fun h => NonArithmetic31.operatorGap (h _)
#print axioms verified
