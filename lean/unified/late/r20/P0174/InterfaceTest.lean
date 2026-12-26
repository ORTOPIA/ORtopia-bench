import Submission
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
def sameGraph (p : Parameter) := ModelJudge.Equivalent (model p) (submitted p)

abbrev aisle : Parameter := ⟨2,2,1,0,0⟩
example (d : Input aisle) :
    let dd : Input aisle := {d with
      serviceM := fun _ r _ => if r.val = 0 then 1 else 2
      pickerWalkM := fun a _ _ => if a.val = 0 then 3 else 5 }
    dd.serviceM 0 0 1 = 1 ∧ dd.serviceM 0 1 0 = 2 ∧
      dd.pickerWalkM 0 0 2 = 3 ∧ dd.pickerWalkM 1 0 2 = 5 := ⟨rfl,rfl,rfl,rfl⟩
example {p : Parameter} (d : Input p) (x : Plan p) (h : timing d x)
    (r q : Robot p) (s : Shelf p) (hne : r ≠ q) :
    x.pickStart r s + duration d x r s -
      d.serviceM s r q*(1-bit ((x.queue s).arc (actual r) (actual q))) ≤ x.pickStart q s :=
  h.2.2.2.2.2.2 r q s hne

end
