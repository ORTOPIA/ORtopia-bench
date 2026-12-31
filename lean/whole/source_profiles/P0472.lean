namespace MenuOutcomes
open WholeReference PlanGraph
noncomputable section
inductive Resolve | allResponses | pessimistic
def outcomes (rule : Resolve) (data : ContractData) (a : Menu) : Set ℝ :=
  match rule with
  | .allResponses => sourceReturns data a
  | .pessimistic => {sInf (sourceReturns data a)}

theorem tieInvariant (data : ContractData) (a : Menu) (r : ℝ)
    (unique : sourceReturns data a = {r}) :
    outcomes .allResponses data a = outcomes .pessimistic data a := by
  simp [outcomes,unique]

theorem exhibit : profit 1 ∈ outcomes .allResponses d m ∧
    profit 1 ∉ outcomes .pessimistic d m ∧
    profit (3/4) ∈ outcomes .pessimistic d m := by
  change profit 1 ∈ results ∧ profit 1 ≠ sInf results ∧ profit (3/4) = sInf results
  exact ⟨⟨1,(ties _).mpr (.inr rfl),rfl⟩,sourceDifference.2.2.2.ne',worst.csInf_eq.symm⟩

theorem bothIntegrabilityRules (k : Bool) :
    (sourceGraph k).feasible d m ∧ ¬ Equivalent (model ()) (sourceGraph k) :=
  ⟨sourceAdmits k,graphDifference k⟩
end
end MenuOutcomes
#print axioms MenuOutcomes.tieInvariant
#print axioms MenuOutcomes.exhibit
#print axioms MenuOutcomes.bothIntegrabilityRules
