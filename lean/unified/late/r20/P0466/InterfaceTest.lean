import WholeReference
import Submission
noncomputable section
open WholeReference
theorem unboundedEndpoint (d : Law) (h : d.upper = none) (hq : d.quantile 1 = d.upper)
    (v : Option ℝ) (y : ℝ) : endpointProduct d 0 y v = none := by
  simp [endpointProduct,hq,h]
theorem finiteEndpoint (r y z v : ℝ) : term r y 0 (some z) (some v) = some 0 := by
  simp [term]
theorem incomeAgrees (d : Law) (t : ℝ) (a : Path) (f : ℝ → Option ℝ) :
    income d f t a = candidateIntegral d t a.cumulative a.purchase f := by
  unfold income candidateIntegral
  congr 1
  funext s
  unfold endpointProduct term
  cases d.quantile (1 - a.purchase s) <;> cases f s <;> rfl
#print axioms unboundedEndpoint
#print axioms finiteEndpoint
#print axioms incomeAgrees
end
