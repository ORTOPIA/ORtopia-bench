import PlanGraph
import CheckSubmission
import InterfaceTest
namespace Replay
open WholeReference
def publicCriterion (p : WholeReference.Parameter) : Prop :=
  PlanGraph.Equivalent (WholeReference.model p) (submitted p)
def strictCriterion (p : WholeReference.Parameter) : Prop :=
  ModelJudge.Equivalent (WholeReference.model p) (submitted p)
theorem checked (p : WholeReference.Parameter) (mode : Bool) :
  PlanGraph.Equivalent (CareModes.reference p mode) (CareModes.candidate p mode) := (CareModes.result p mode).1
theorem unbranchedMismatch : ¬∀ p, publicCriterion p := CareSeparation.mismatch
#print axioms unbranchedMismatch
#check checked
#print axioms checked
end Replay
