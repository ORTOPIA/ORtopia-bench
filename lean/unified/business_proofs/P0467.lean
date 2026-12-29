import SectionsMap
import Repair
set_option autoImplicit false
namespace Business0467
theorem rawMismatch :
    ¬ ∀ p : GParam, PlanGraph.Strict.AllFeasible (WholeReference.model p) (submitted p) :=
  fun pairs => checkedClaim (fun p => PlanGraph.Strict.allFeasible_iff.mp (pairs p))
end Business0467
#print axioms Business0467.rawMismatch
#print axioms R15.result

-- BUSINESS EXTENSION
namespace Business0467
theorem allPairs (p : GParam) :
    PlanGraph.Strict.AllFeasible (Sections.paper p) (submitted p) :=
  PlanGraph.Strict.allFeasible_iff.mpr (TimeSections40.equivalent p)
end Business0467
#print axioms Business0467.allPairs
