import Repair
set_option autoImplicit false
namespace Business0027
-- A single source and a distinct sink. Keep this premise explicit.
theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (R15.corrected p) (submitted p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (R15.compared32 p)
end Business0027
#print axioms Business0027.allPairs
#print axioms Domain36.graph
#print axioms Domain36.defined_iff

#print axioms R14separation
