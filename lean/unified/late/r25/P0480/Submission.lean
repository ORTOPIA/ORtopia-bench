import WholeReference
open WholeReference
noncomputable section
open scoped BigOperators
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := domain
  feasible := fun d x => ∀ t, -d.commandLimit ≤ x.command t ∧ x.command t ≤ d.commandLimit ∧
    ∀ i, ∃ a ∈ projected d x t, ∃ b ∈ projected d x t,
      (∀ y ∈ projected d x t, a i ≤ y i ∧ y i ≤ b i) ∧ checkBox d x t i (a i) (b i)
  observe := fun _ x => x
  value := objective
  sense := .min
end
