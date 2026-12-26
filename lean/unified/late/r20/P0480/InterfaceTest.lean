import Submission
open WholeReference
noncomputable section
open scoped BigOperators
theorem positiveEndpoint (u : ℝ) (h : 0 ≤ u) : allowed u u :=
  ⟨le_trans (neg_nonpos.mpr h) h, le_rfl⟩
theorem sharedNoise (x n : ℝ) :
    applyModel (fun (_ : Fin 1) (_ : Fin 1) => x) (fun _ _ => n)
      (fun _ (_ : Fin 1) => (1:ℝ)) (fun _ => 1) 0 = x - n := by simp [applyModel]
#print axioms sharedNoise
end
