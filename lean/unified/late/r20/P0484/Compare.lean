import PlanGraph
import CheckSubmission
import InterfaceTest
namespace Replay
open WholeReference
def publicCriterion (p : WholeReference.Parameter) : Prop :=
  PlanGraph.Equivalent (WholeReference.model p) (submitted p)
def strictCriterion (p : WholeReference.Parameter) : Prop :=
  ModelJudge.Equivalent (WholeReference.model p) (submitted p)
theorem checked : ∀ p, strictCriterion p := compiledEquivalence
#check checked
#print axioms checked
end Replay
