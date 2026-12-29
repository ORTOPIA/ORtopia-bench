import Boundary
import Repair
set_option autoImplicit false
namespace Business0412
-- The next alighting occurs strictly after this boarding.
theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (R15.reference p) (submitted p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (R15.compared32 p)
end Business0412
#print axioms Business0412.allPairs
#print axioms Domain36.graph

#print axioms Domain37.timing
#print axioms Domain37.separation
