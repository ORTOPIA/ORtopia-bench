import WholeReference
open WholeReference
noncomputable section
open scoped BigOperators
def deterministic {p : Parameter} (d : Input p) (f : Flow p) :=
  -(∑ w, ∑ c, d.demand w c * cheapest d f w (fun _ => 0))
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Decision p
  accepts := domain
  feasible := fun d x => design d x.toPlan ∧ routes d x.toPlan x.flow ∧
    (∀ f, routes d x.toPlan f → deterministic d x.flow ≤ deterministic d f) ∧
    backward d x ∧ stable d x
  observe := fun _ x => x.toPlan
  value := expense
  sense := .min
end
