import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem posteriorToExposure (p : Parameter) : ModelJudge.Transfers (submitted p) (model p) := by
  intro d _ x hx
  exact ⟨x.2,hx.1,rfl,rfl⟩
#print axioms posteriorToExposure
end
