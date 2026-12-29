import Repair
set_option autoImplicit false
namespace Business0501
-- Use ordinary limits of expected finite horizon costs on the actual discrete streams.
theorem allPairs (p : GParam) [MeasurableSpace p.Omega] :
    PlanGraph.Strict.AllFeasible (R15.ref p) (R15.sub p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (R15.compared32 p)
end Business0501
#print axioms Business0501.allPairs
#print axioms R15.result

