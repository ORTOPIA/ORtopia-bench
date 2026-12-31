
import Admission
import Vertices
open scoped BigOperators Classical
open LearningQueues
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
namespace Exact468

theorem accepted : (WholeReference.model q468_network).accepts d :=
  full listAll

theorem price {x : F} {v : ℝ}
  (h : PlanGraph.Reachable (WholeReference.model q468_network) d x v) :
  x = q468_opposite ∧ v = 10/8 := by
  obtain ⟨z,hz,rfl,rfl⟩ := h
  have he := unique z hz.1 hz.2.2.2
  subst z
  exact ⟨rfl,q468_opposite_value⟩

theorem objectiveExcludes {v : ℝ} (h : v ≠ 10/8) :
    ∀ x : F, ¬ PlanGraph.Reachable (WholeReference.model q468_network) d x v :=
  fun _ hh => h (price hh).2

end Exact468
#print axioms Exact468.accepted
#print axioms Exact468.price
#print axioms Exact468.objectiveExcludes
