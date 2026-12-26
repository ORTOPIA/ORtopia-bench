import Submission
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
def sameGraph (p : Parameter) := ModelJudge.Equivalent (model p) (submitted p)

example {p : Parameter} (d : Input p) (x : Plan p) :
    let dd : Input p := {d with
      minGreen := fun i => if i.val = 0 then 3 else 5
      maxGreen := fun i => if i.val = 0 then 8 else 12}
    signal dd x → 3 ≤ x.duration 0 ∧ x.duration 1 ≤ 12 :=
  fun h => ⟨(h.2.2.2 0).2.1,(h.2.2.2 1).2.2.1⟩

end
