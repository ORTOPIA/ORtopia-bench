import Submission
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
def sameGraph (p : Parameter) := ModelJudge.Equivalent (model p) (submitted p)

example (d : Input 1) (x : Plan 1) (i : Direction) :
    let dd : Input 1 := { d with target := fun _ _ => 1 / 2, headwaySeconds := fun _ => 121 / 2 }
    let n : ℝ := count x 0 (fun a t => a.val = 4+i.val ∧ d.first 0 ≤ t.val ∧ t.val < d.pastLast 0)
    deviation dd x 0 i 0 ↔
      (0 ≤ x.errorAmount 0 i 0 ∧ 1/2 - n ≤ x.errorAmount 0 i 0 ∧ n - 1/2 ≤ x.errorAmount 0 i 0) := Iff.rfl

end
