import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem rejectedVisitRetained :
    let h := visit 1 (fun _ _ => 1) 1 0 []
    purchases h = purchases [] ∧ h ≠ ([] : List Event) := by
  simp [visit, purchases]
theorem feedbackCanDistinguish :
    let x : Policy := fun _ h => if h.isEmpty then 0 else 1
    x 2 (visit 1 x 1 (-1) []) ≠ x 2 [] := by
  simp [visit]
#print axioms rejectedVisitRetained
end
