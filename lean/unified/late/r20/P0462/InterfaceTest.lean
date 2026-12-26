import WholeReference
import Submission
import Mathlib.Tactic.NormNum
noncomputable section
open AllocationVariants
theorem nonconvexOffers {n} (d : Input n) (r : Route n) :
    let e := {d with offers := fun _ _ _ _ => ({0,1} : Set ℝ), states := fun _ _ => Set.univ}
    boundsOK e r 1 1 1 ∧ (1/2:ℝ) ∉ e.offers r 1 1 1 ∧ allowed .divisible 1 1 (1/2) := by
  dsimp [boundsOK]
  norm_num [allowed, Set.Nonempty]
#print axioms nonconvexOffers
end
