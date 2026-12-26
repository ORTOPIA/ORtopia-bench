import WholeReference
open WholeReference
noncomputable section
open scoped BigOperators
def allRadii {p : Parameter} (d : Input p) := ∀ j k, d.radius (d.owner j) ≤ d.serviceRadius k
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := domain
  feasible := fun d x => allRadii d ∧ selected d x.locations ∧ runs d x
  observe := fun _ x => x
  value := expense
  sense := .min
end
