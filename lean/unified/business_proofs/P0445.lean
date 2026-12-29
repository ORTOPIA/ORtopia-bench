import Repair
set_option autoImplicit false
namespace Business0445
-- The control is the full time and observed sales history price rule.
theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (R15.reference p) (R15.entry p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (R15.compared32 p)
end Business0445
#print axioms Business0445.allPairs
#print axioms R15.result

