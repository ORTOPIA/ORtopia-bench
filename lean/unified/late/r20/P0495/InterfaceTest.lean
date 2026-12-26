import Submission
open WholeReference
noncomputable section
open scoped BigOperators
open TransitReplay
theorem negativeLookahead : routeCost 0 (-1) 1 0 = -1 := by simp [routeCost]
theorem finalLegRequired {p : WholeReference.Parameter} (d : TransitReplay.Input p)
    (w : World p) (h : ends d w) (q : Request) (hq : q ∈ d.requests) :
    ∃ t, (q.root,t) ∈ w.completions := h.2.2.1 q hq
#print axioms finalLegRequired
end
