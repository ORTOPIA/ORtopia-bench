import Submission
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600
open WholeReference
set_option maxHeartbeats 900000
private theorem sameBusiness (p : Parameter) :
    PlanGraph.Equivalent (model p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    refine ⟨x, ⟨hx.2.1, ?_, hx.1, hx.2.2.1⟩, rfl, rfl⟩
    intro i j k l
    exact sub_eq_zero.mpr (hx.2.2.2 i k j l)
  · intro d _ x hx
    refine ⟨x, ⟨hx.2.2.1, hx.1, hx.2.2.2, ?_⟩, rfl, rfl⟩
    intro i j k l
    exact sub_eq_zero.mp (hx.2.1 i k j l)

theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := sameBusiness
#print axioms verified
