import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
namespace UnitSquare
variable {p : GParam}
/-- Unpack the square and its unit mass as an explicit pair.
    All marginal and tail events live on the stated product domain. -/
theorem feas (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨law, mass, marg⟩
    exact ⟨⟨law, mass⟩, marg⟩
  · rintro ⟨⟨law, mass⟩, marg⟩
    exact ⟨law, mass, marg⟩
end UnitSquare

theorem effective (p : GParam) : PlanGraph.Equivalent
    (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x, (UnitSquare.feas d x).mp hx, rfl, rfl⟩
  · exact fun d h x hx => ⟨x, (UnitSquare.feas d x).mpr hx, rfl, rfl⟩
end
#print axioms effective

theorem reviewedBoth (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := effective p
#print axioms reviewedBoth

#check reviewedBoth

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := reviewedBoth
#print axioms R13exact
#check R13exact
#check effective
#check reviewedBoth
