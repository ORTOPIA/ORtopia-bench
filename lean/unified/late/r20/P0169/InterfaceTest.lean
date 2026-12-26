import Submission
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
def sameGraph (p : Parameter) := ModelJudge.Equivalent (model p) (submitted p)

abbrev horizon : Parameter := ⟨0,fun _ => 1,1,0⟩
example (d : Input horizon) :
    let dd : Input horizon := { d with
      coal := {0}
      gas := {0}
      intercept := fun f _ _ j => if f = .gas then 1 else if j.val = 0 then 2 else 3 }
    dd.intercept .gas 0 0 0 = 1 ∧ dd.intercept .coal 0 0 0 = 2 ∧ dd.intercept .coal 0 0 1 = 3 :=
  ⟨rfl,rfl,rfl⟩
example {p : Parameter} (d : Input p) (x : Plan p) (t : Period p) (j : Segment p t) :
  fuelUse d x .coal t j =
    ∑ i ∈ d.coal, (d.intercept .coal i t j + d.slope .coal i t j * x.power i t j) := rfl

end
