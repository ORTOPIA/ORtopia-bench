import Submission
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
def sameGraph (p : Parameter) := ModelJudge.Equivalent (model p) (submitted p)

abbrev two : Parameter := ⟨0,0,0,2,0⟩
example (d : Input two) :
    let dd : Input two := { d with
      buyMax := fun _ => 9
      gridLimit := fun _ => 2
      tariff := fun s _ => if s.val = 0 then 3 else -1
      weather := fun _ s _ => if s.val = 0 then 1 else 0 }
    dd.buyMax 1 = 9 ∧ dd.gridLimit 1 = 2 ∧ dd.tariff 0 0 = 3 ∧ dd.tariff 1 0 = -1 ∧
      dd.weather 0 0 0 = 1 ∧ dd.weather 0 1 0 = 0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
example {p : Parameter} (d : Input p) (x : Plan p) (s : Site p) (w : Fin 3) (t : Time p)
    (h : energyOk d x s w t) : (x.energy s w t).buy ≤ d.buyMax s := h.2.1

end
