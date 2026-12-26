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
namespace EffortRates
variable {p : GParam}
/-- The arrival law uses intensities, while work is charged on the indicator
    of full effort. No normalization of either intensity is needed. -/
theorem feas (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [gold, WholeReference.model, submitted]
  constructor
  · rintro ⟨ad, dec, stop, pos, ic⟩
    exact ⟨stop, ⟨dec, ad, fun i => ⟨(pos i).2, (pos i).1⟩⟩, ic⟩
  · rintro ⟨stop, ⟨dec, ad, pos⟩, ic⟩
    exact ⟨ad, dec, stop, fun i => ⟨(pos i).2, (pos i).1⟩, ic⟩
end EffortRates

theorem effective (p : GParam) : PlanGraph.Equivalent
    (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d h x hx => ⟨x, (EffortRates.feas d x).mp hx, rfl, rfl⟩
  · exact fun d h x hx => ⟨x, (EffortRates.feas d x).mpr hx, rfl, rfl⟩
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
