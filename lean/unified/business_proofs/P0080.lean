import Repair
set_option autoImplicit false
namespace Business0080
-- The symbolic airport is outside every flight origin and destination.
theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (WholeReference.model p) (FlightBridge.converted p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (R15.compared32 p)
end Business0080
#print axioms Business0080.allPairs
#print axioms R15.recovered35
#print axioms FlightBridge.recov

