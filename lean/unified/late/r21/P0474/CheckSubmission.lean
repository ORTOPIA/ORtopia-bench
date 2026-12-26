import Submission
import Mathlib.Tactic.Ring
open WholeReference
theorem densityIdentity (d : Data) (x : Menu) :
    earningsDensity d x = candidateG d x.commission := by
  funext y
  unfold earningsDensity candidateG
  ring
theorem sameProfit (p : Parameter) (d : Input p) (x : Menu) (z : ℝ)
    (h : z / Real.sqrt (totalPrecision d) = orderQuantile d) :
    (model p).value d x = (submitted p).value d (x,z) := by
  simp only [model,submitted,densityIdentity,h]
  have he : -x.constant + (d.wholesale-d.cost)*(orderQuantile d+d.marketMean) =
      (d.wholesale-d.cost)*(orderQuantile d+d.marketMean) - x.constant := by ring
  rw [he]
#print axioms densityIdentity
#print axioms sameProfit
