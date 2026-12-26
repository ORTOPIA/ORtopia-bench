import Submission
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
def sameGraph (p : Parameter) := ModelJudge.Equivalent (model p) (submitted p)

abbrev grid : Parameter := ⟨2,fun g => g.val+1,1,0,0,0,0,1⟩
example (d : Input grid) :
    let ds : Input grid := {d with duration := fun t => if t.val = 0 then 1 else 2}
    ds.duration 0 = 1 ∧ ds.duration 1 = 2 := ⟨rfl,rfl⟩
example : grid.vertices 0 = 1 ∧ grid.vertices 1 = 2 := ⟨rfl,rfl⟩
example (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).value d x = ∑ t, d.duration t * ((∑ g, ∑ i, d.costVertex g i * x.weight g i t) +
      ∑ b, (d.lostLoadCost * x.shed b t + d.excessCost * x.excess b t)) := rfl

end
