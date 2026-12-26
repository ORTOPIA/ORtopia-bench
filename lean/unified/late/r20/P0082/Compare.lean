import InputContract
import PlanGraph
import CheckSubmission
import InterfaceTest
namespace Replay
open WholeReference
def publicCriterion (p : WholeReference.Parameter) : Prop :=
  PlanGraph.Equivalent (WholeReference.model p) (submitted p)
def strictCriterion (p : WholeReference.Parameter) : Prop :=
  ModelJudge.Equivalent (WholeReference.model p) (submitted p)
theorem checked : ∀ p, publicCriterion p := resourceGraph
#check checked
#print axioms checked
end Replay
