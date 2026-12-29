import Predicates
import PlanGraph
set_option linter.unusedVariables false
set_option maxRecDepth 3600
open WholeReference
open scoped BigOperators
set_option maxHeartbeats 750000
private theorem boolRange (b : Bool) : bit b = 0 ∨ bit b = 1 := by
  cases b <;> simp [bit]
private theorem sameCost (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  change d.penalty * (∑ c, ∑ v, d.cost v c * bit (x v c)) - _ = _
  rw [Finset.sum_comm]
  rfl
private theorem sameBusiness (p : Parameter) :
    PlanGraph.Equivalent (model p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    exact ⟨x, ⟨fun i j => boolRange (x i j), hx⟩, rfl, (sameCost p d x).symm⟩
  · intro d _ x hx
    exact ⟨x, hx.2, rfl, sameCost p d x⟩

theorem verified : ∀ p : WholeReference.Parameter, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := sameBusiness
#print axioms verified
