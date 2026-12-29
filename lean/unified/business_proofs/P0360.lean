import Boundary
import Repair
set_option autoImplicit false
namespace Business0360
-- The first runtime breakpoint is nonnegative. A weaker time hypothesis is below.
theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (R15.reference p) (submitted p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (R15.compared32 p)
end Business0360
#print axioms Business0360.allPairs
#print axioms Domain36.graph
#print axioms Domain36.sufficient

#print axioms Domain37.physicalGraph
#print axioms Domain37.exactGraph
#print axioms Domain37.coverage
#print axioms Domain37.separation
