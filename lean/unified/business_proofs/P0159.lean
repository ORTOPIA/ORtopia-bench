import Repair
set_option autoImplicit false
namespace Business0159
-- Use the exact maximum for plug requirements, including the previous period.
theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (Statement.exactTime p) (submitted p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (R15.compared32 p)
end Business0159
#print axioms Business0159.allPairs
#print axioms Statement.extrema

