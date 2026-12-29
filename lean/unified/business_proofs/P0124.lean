import Repair
set_option autoImplicit false
namespace Business0124
-- Depot energy rows apply on the permitted departure arcs only.
theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (permitted p) (effective p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (R15.compared32 p)
end Business0124
#print axioms Business0124.allPairs
#print axioms R15.result

