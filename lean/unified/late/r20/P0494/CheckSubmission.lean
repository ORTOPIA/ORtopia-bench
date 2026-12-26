import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem candidateToReference (p : Parameter) : ModelJudge.Transfers (submitted p) (model p) := by
  intro d _ x hx
  exact ⟨x,hx.2,rfl,rfl⟩
theorem referenceToCandidate {p : Parameter} (d : Input p) (x : Plan p)
    (hx : (model p).feasible d x) (h : allRadii d) : (submitted p).feasible d x :=
  ⟨h,hx⟩
#print axioms candidateToReference
end
