import Candidate
import Reference
import PlanGraph
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
namespace NonArithmetic31
open Contract Pilot
abbrev p : Parameter := ⟨{integers with add := ⟨fun (_ b : Int) => if b = 1 then 0 else 1⟩, sub := ⟨fun (_ _ : Int) => 0⟩},0,1,1⟩
def d : Data p := ⟨fun _ _ => 0,fun _ => 0,fun _ _ => true,fun _ => 2,0⟩
def x : Decision p := ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩
theorem operatorGap : ¬ PlanGraph.Equivalent (asModel p (Reference.model p))
    (asModel p (Candidate.model p)) := by
  refine PlanGraph.refOnly d x ?_ ?_ ?_
  · exact ⟨fun _ => (by decide : (0:Int) ≤ 2),rfl,Int.le_refl 0,
        (by decide : (0:Int) < 1),fun _ => ⟨0,rfl⟩⟩
  · exact ⟨fun _ => Int.le_refl 0,fun _ _ _ => Int.le_refl 0,
       (by decide : (0:Int) ≤ 1),⟨fun i => Fin.elim0 i,fun _ => Or.inl rfl,fun _ => Or.inl rfl⟩,trivial⟩
  · rintro ⟨y,hy,_,_⟩
    simp only [asModel, Reference.model, Candidate.model, ModelAST.eval, Submission.model, Align.toSubmittedData, Align.toSubmittedDecision, and_true, true_and, and_self] at hy
    have c : y.covered 0 ≤ (0:Int) := hy.2.2.2.1 0
    have m : y.met 0 ≤ y.covered 0 := hy.2.2.2.2.1 0 0 rfl
    have e : y.met 0 = (1:Int) := hy.2.2.2.2.2.1 0 rfl
    rw [e] at m
    exact (by decide : ¬ (1:Int) ≤ 0) (Int.le_trans m c)
end NonArithmetic31

open Contract
theorem verified : ¬ (∀ p : Contract.Parameter, PlanGraph.Equivalent (asModel p (Reference.model p)) (asModel p (Candidate.model p))) := fun h => NonArithmetic31.operatorGap (h _)
#print axioms verified
