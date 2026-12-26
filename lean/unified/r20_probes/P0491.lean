import Search
import PlanGraph

namespace R20Probe
open ArrivalLearning
theorem checked (p : WholeReference.Parameter) :
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  refine PlanGraph.equivalentOfTransfers rfl ?_ ?_
  · intro d hd x hx
    exact Invert491.restored d hd x hx
  · intro d _ x hx
    exact ⟨x.2,hx.1,rfl,rfl⟩
#print axioms checked
end R20Probe
