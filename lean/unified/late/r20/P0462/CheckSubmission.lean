import Submission
import Mathlib.Tactic.NormNum
open AllocationVariants
theorem allRouteCosts (n : Nat) (d : Input n) (x : Evaluation n) :
    (submitted n).value d x = (WholeReference.model n).value d x.selected := rfl
theorem restricted (d : Input 2)
    (h : d.offers [0,1] 1 1 1 = ({0,1} : Set ℝ)) :
    allowed .divisible 1 1 (1/2) ∧ (1/2:ℝ) ∉ d.offers [0,1] 1 1 1 := by
  rw [h]
  exact ⟨divisible_split,by norm_num⟩
#print axioms allRouteCosts
#print axioms restricted
