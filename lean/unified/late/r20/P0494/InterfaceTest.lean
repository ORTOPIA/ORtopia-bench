import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem distinctTasks {p : Parameter} (c : Point p) :
    ((c,0) : WholeReference.Task p) ≠ ((c,1) : WholeReference.Task p) := by simp [WholeReference.Task]
theorem hasTwoVisits {p : Parameter} (d : Input p) (a : Allocation p) (c : Point p)
    (hc : c ∈ sites a) (h : 2 ≤ (windows d a c).length) :
    (c,0) ∈ tasks d a ∧ (c,1) ∈ tasks d a := by
  constructor
  · exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr (by omega),rfl⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_image.mpr
      ⟨1, Finset.mem_range.mpr (by omega),rfl⟩⟩
#print axioms hasTwoVisits
theorem otherLockerMatters {p : Parameter} (d : Input p) (j : Record p) (k : Locker p)
    (h : d.serviceRadius k < d.radius (d.owner j)) : ¬ allRadii d :=
  fun hAll => (not_le.mpr h) (hAll j k)
#print axioms otherLockerMatters
end
