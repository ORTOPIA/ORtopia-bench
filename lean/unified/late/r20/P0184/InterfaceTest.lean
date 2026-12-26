import Submission
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
def sameGraph (p : Parameter) := ModelJudge.Equivalent (model p) (submitted p)

abbrev chain : Parameter := ⟨1,1,2,1,1,1,1,1,1⟩
example (d : Input chain) :
    let dd : Input chain := { d with
      tariff := fun c _ _ _ _ => if c.val = 0 then 2 else 5
      frequency := fun _ _ _ _ s => if s.val = 0 then 6 else 3
      optionCapacity := fun _ _ _ y => if y.val = 0 then 8 else 10 }
    dd.tariff 0 0 0 0 0 = 2 ∧ dd.tariff 1 0 0 0 0 = 5 ∧
    dd.frequency (plant 0) 0 0 0 0 = 6 ∧ dd.frequency (plant 0) 0 0 0 1 = 3 ∧
    dd.optionCapacity 0 0 0 0 = 8 ∧ dd.optionCapacity 0 0 0 1 = 10 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
example {p : Parameter} (d : Input p) (x : Plan p) (i : Plant p) (o : Tech p) (t : Year p) :
    installed d x i o t = ∑ u, if u ≤ t then ∑ e, d.optionCapacity i o e u *
      bit (x.install i e o u) else 0 := rfl

end
