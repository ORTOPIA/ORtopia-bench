import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem threeAllowed : installs 3 true 3 ∧ ¬ installs 2 true 3 := by simp [installs]
theorem thirdCoefficient (mu q : ℝ) : coeff mu q 2 = 1 + mu/q*2*(1+mu/q) := by
  simp [coeff]
#print axioms thirdCoefficient
end
