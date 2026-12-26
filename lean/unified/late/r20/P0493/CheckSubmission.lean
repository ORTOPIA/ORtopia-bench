import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem samePlannerCost (p : Parameter) (d : Input p) (x : Decision p) :
    (submitted p).value d x = (model p).value d x := rfl
theorem lowerAtZeroError (p : Parameter) (d : Input p) (f : Flow p)
    (h : d.errors = MeasureTheory.Measure.dirac (fun _ => 0)) :
    lower d f = deterministic d f := by
  simp [lower,deterministic,h]
#print axioms lowerAtZeroError
end
