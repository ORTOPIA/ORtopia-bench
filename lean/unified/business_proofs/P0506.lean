import Repair
set_option autoImplicit false
-- The separate finite-system optimization is not part of this theorem.
namespace Business0506
open WholeReference RegularVersion
theorem diffusionGraph (p : GParam) [MeasurableSpace p.Omega] :
    PlanGraph.Strict.AllFeasible (interpret p (gold (enlarged p)))
      (interpret p (output (enlarged p) (completeSpace p))) :=
  PlanGraph.Strict.allFeasible_iff.mpr (R15.compared32 p)
end Business0506
#print axioms Business0506.diffusionGraph
#print axioms R15.standard36

