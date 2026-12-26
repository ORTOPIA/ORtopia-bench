import Submission
set_option autoImplicit false
noncomputable section
open WholeReference
open scoped BigOperators
namespace Tests
abbrev exP : Parameter := ⟨2,4,2,3,200⟩
def varied (d : Input exP) : Input exP :=
  { d with seats := fun n => n.val+2
           maxBattery := fun n => if n.val = 0 then 11 else 30
           minBattery := fun n => if n.val = 0 then 1 else 3
           chargeRate := fun n => if n.val = 0 then 4 else 5
           allowTransfer := fun g j => decide (j.val = g.val+1)
           maxWait := fun g => 10+g.val
           allowedArc := fun i j => decide (i.val = 1 ∧ j.val = 0) }
example (d : Input exP) : (varied d).seats 0 = 2 ∧ (varied d).seats 1 = 3 ∧
    (varied d).maxWait 1 = 11 ∧ (varied d).allowTransfer 0 1 = true ∧
    (varied d).allowTransfer 0 2 = false := ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem oneReturn (d : Input exP) : Returns (varied d) 0 1 (d.flightTime 1 0 + 0) :=
  Returns.step (d := varied d) (base := (0 : Node exP)) (i := (1 : Node exP)) (j := (0 : Node exP)) (t := 0) rfl Returns.here
end Tests
end
