import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem firstObservation {p : Parameter} (d : Input p) (x : Plan p) (i : Node p) :
    fromLast d x i 0 = overflow d x i 0 := by simp [fromLast,overflow]
theorem sameRouting (p : Parameter) (d : Input p) (x : Plan p) :
    (submitted p).feasible d x ↔ (model p).feasible d x := Iff.rfl
#print axioms firstObservation
end
