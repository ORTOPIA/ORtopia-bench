import PlanGraph
import CheckSubmission
import InterfaceTest
namespace Replay
open WholeReference
def publicCriterion (p : WholeReference.Parameter) : Prop :=
  PlanGraph.Equivalent (WholeReference.model p) (submitted p)
def strictCriterion (p : WholeReference.Parameter) : Prop :=
  ModelJudge.Equivalent (WholeReference.model p) (submitted p)
def generalCriterion (q : General.Spec) := PlanGraph.Equivalent (General.model q) (General.submitted q)
-- Only the named subclaims in CheckSubmission are established here.
#check publicCriterion
#check strictCriterion
end Replay
