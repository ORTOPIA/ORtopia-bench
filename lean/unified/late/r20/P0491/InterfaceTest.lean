import Submission
open WholeReference
noncomputable section
open scoped BigOperators
open ArrivalLearning
theorem heterogeneous {p : WholeReference.Parameter} (d : ArrivalLearning.Input p)
    (i j : Fin p.components) (h : d.shape i ≠ d.shape j) (n : Nat) (b : ℝ) :
    (posterior d n b i).1 ≠ (posterior d n b j).1 := by
  simpa [posterior] using h
theorem quoteLaw {p : WholeReference.Parameter} (d : ArrivalLearning.Input p)
    (x : ℝ) (h : d.cdf x = 1) : demand d x = 0 := by simp [demand,h]
#print axioms heterogeneous
end
