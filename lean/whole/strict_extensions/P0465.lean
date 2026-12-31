import Parameterized
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
noncomputable section
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
namespace Domain
open UniformStock MeasureTheory
def D : Input := ⟨.finite,1,0,2,1,1/2,0,1,0,0⟩
def issue : Rule := fun _ _ => ⟨0,0⟩
theorem accepted : model.accepts D := by norm_num [model,D]
theorem canIssue : model.feasible D (.adaptive issue) := by
  change implementable D issue 1 [] 0
  simp [implementable,D,profit,expected,issue,realCost]
theorem noBinding : ¬ ∃ (freeArg0 : (Nat)) (freeArg1 : ((ℝ) → ((Fin freeArg0) → (ℝ)))) (freeArg2 : (ℝ)) (freeArg3 : (ℝ)) (freeArg4 : ((ℝ) → (ℝ))) (freeArg5 : (ℝ)) (freeArg6 : (ℝ)) (freeArg7 : (ℝ)) (freeArg8 : ((Fin freeArg0) → (ℝ))) (freeArg9 : ((ℝ) → (ℝ))),
 externalInputs () D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 := by
  rintro ⟨freeArg0,freeArg1,freeArg2,freeArg3,freeArg4,freeArg5,freeArg6,freeArg7,freeArg8,freeArg9,h⟩
  exact lt_irrefl (0:ℝ) h.2.1.1
theorem pairCounterexample :
 (WholeReference.model ()).accepts D ∧
 (∃ v, PlanGraph.Reachable (WholeReference.model ()) D (.adaptive issue) v) ∧
 ¬ ∃ (freeArg0 : (Nat)) (freeArg1 : ((ℝ) → ((Fin freeArg0) → (ℝ)))) (freeArg2 : (ℝ)) (freeArg3 : (ℝ)) (freeArg4 : ((ℝ) → (ℝ))) (freeArg5 : (ℝ)) (freeArg6 : (ℝ)) (freeArg7 : (ℝ)) (freeArg8 : ((Fin freeArg0) → (ℝ))) (freeArg9 : ((ℝ) → (ℝ))),
 externalInputs () D freeArg0 freeArg1 freeArg2 freeArg3 freeArg4 freeArg5 freeArg6 freeArg7 freeArg8 freeArg9 :=
 ⟨accepted,⟨_,_,canIssue,rfl,rfl⟩,noBinding⟩
end Domain
#print axioms Domain.accepted
#print axioms Domain.canIssue
#print axioms Domain.noBinding
#print axioms Domain.pairCounterexample

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ (∃ x, (WholeReference.model p).feasible d x) ∧ ¬ (∃ aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) :=
  ⟨(),Domain.D,Domain.accepted,⟨_,Domain.canIssue⟩,Domain.noBinding⟩
#print axioms extensionWitness
