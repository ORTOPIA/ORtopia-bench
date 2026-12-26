import Submission
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
def sameGraph (p : Parameter) := ModelJudge.Equivalent (model p) (submitted p)

example {p : Parameter} (d : Input p) (u v : Passage p) (h : u.track = v.track)
  (e : u.direction ≠ v.direction) :
  orderSafe d u v 0 1 (1/2) (3/2) ↔
    (1+d.opposingGap ≤ 1/2 ∨ 3/2+d.opposingGap ≤ 0) := by
  simp only [orderSafe,h,e,if_false,true_implies]
example {p : Parameter} (d : Input p) (x : Plan p) (h : ¬ passengerSafe d) :
    ¬ (model p).feasible d x := fun hf => h hf.1

end
