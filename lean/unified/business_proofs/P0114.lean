import Repair
set_option autoImplicit false
namespace Business0114
-- The statement imposes the 100 percent limit for every bus, even with no lines.
theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (electric p) (submitted p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (R15.compared32 p)
end Business0114
#print axioms Business0114.allPairs
#print axioms R15.result

