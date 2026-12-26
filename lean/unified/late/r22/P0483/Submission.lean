import WholeReference
open WholeReference
noncomputable section
open scoped BigOperators
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := domain
  feasible := fun d a => admissible d.initial d.observed a.current ∧
    ∀ h, admissible (nextFleet true d a.current) (d.forecast h) (a.next h)
  observe := fun _ a => a
  value := fun d a =>
    (∑ h, ((d.count h:ℝ)/(∑ j, (d.count j:ℝ))) *
      fullCost d (nextFleet true d a.current) (d.forecast h) (a.next h) (d.clock+d.forecastInterval)) -
    ∑ v, d.oldCost v
  sense := .min
end
